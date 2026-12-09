module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 18..18`, `Q = 256`, `ρmin = 2`, `M = 2048`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 256 2 n j s a 2048 W_hi` shifts across `n = 18..18` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQD` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW18

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 18`) -/

def certRowsW_18_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1188), (18, 3, 1, 1188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c0_pass :
    ∀ e ∈ certRowsW_18_13_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1234), (18, 4, 1, 1234), (18, 4, 2, 1234), (18, 4, 3, 932)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c1_pass :
    ∀ e ∈ certRowsW_18_13_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1238), (18, 5, 1, 1238), (18, 5, 2, 1238), (18, 5, 3, 1238), (18, 5, 4, 978)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c2_pass :
    ∀ e ∈ certRowsW_18_13_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1210), (18, 6, 1, 1210), (18, 6, 2, 1210), (18, 6, 3, 1210), (18, 6, 4, 1210),
   (18, 6, 5, 982)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c3_pass :
    ∀ e ∈ certRowsW_18_13_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1156), (18, 7, 1, 1156), (18, 7, 2, 1156), (18, 7, 3, 1156), (18, 7, 4, 1156),
   (18, 7, 5, 1156), (18, 7, 6, 954)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c4_pass :
    ∀ e ∈ certRowsW_18_13_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1080), (18, 8, 1, 1080), (18, 8, 2, 1080), (18, 8, 3, 1080), (18, 8, 4, 1080),
   (18, 8, 5, 1080), (18, 8, 6, 1080), (18, 8, 7, 900)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c5_pass :
    ∀ e ∈ certRowsW_18_13_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 988), (18, 9, 1, 988), (18, 9, 2, 988), (18, 9, 3, 988), (18, 9, 4, 988),
   (18, 9, 5, 988), (18, 9, 6, 988), (18, 9, 7, 988), (18, 9, 8, 824)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c6_pass :
    ∀ e ∈ certRowsW_18_13_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 882), (18, 10, 1, 882), (18, 10, 2, 882), (18, 10, 3, 882), (18, 10, 4, 882),
   (18, 10, 5, 882), (18, 10, 6, 882), (18, 10, 7, 882), (18, 10, 8, 882), (18, 10, 9, 732)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c7_pass :
    ∀ e ∈ certRowsW_18_13_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 765), (18, 11, 1, 765), (18, 11, 2, 765), (18, 11, 3, 765), (18, 11, 4, 765),
   (18, 11, 5, 765), (18, 11, 6, 765), (18, 11, 7, 765), (18, 11, 8, 765), (18, 11, 9, 765),
   (18, 11, 10, 626)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c8_pass :
    ∀ e ∈ certRowsW_18_13_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 641), (18, 12, 1, 641), (18, 12, 2, 641), (18, 12, 3, 641), (18, 12, 4, 641),
   (18, 12, 5, 641), (18, 12, 6, 641), (18, 12, 7, 641), (18, 12, 8, 641), (18, 12, 9, 641),
   (18, 12, 10, 641), (18, 12, 11, 509)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c9_pass :
    ∀ e ∈ certRowsW_18_13_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 511), (18, 13, 1, 511), (18, 13, 2, 511), (18, 13, 3, 511), (18, 13, 4, 511),
   (18, 13, 5, 511), (18, 13, 6, 511), (18, 13, 7, 511), (18, 13, 8, 511), (18, 13, 9, 511),
   (18, 13, 10, 511), (18, 13, 11, 511)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c10_pass :
    ∀ e ∈ certRowsW_18_13_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 385)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c11_pass :
    ∀ e ∈ certRowsW_18_13_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 380), (18, 14, 1, 380), (18, 14, 2, 380), (18, 14, 3, 380), (18, 14, 4, 380),
   (18, 14, 5, 380), (18, 14, 6, 380), (18, 14, 7, 380), (18, 14, 8, 380), (18, 14, 9, 380),
   (18, 14, 10, 380), (18, 14, 11, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c12_pass :
    ∀ e ∈ certRowsW_18_13_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 380), (18, 14, 13, 255)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c13_pass :
    ∀ e ∈ certRowsW_18_13_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c13 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 251), (18, 15, 1, 251), (18, 15, 2, 251), (18, 15, 3, 251), (18, 15, 4, 251),
   (18, 15, 5, 251), (18, 15, 6, 251), (18, 15, 7, 251), (18, 15, 8, 251), (18, 15, 9, 251),
   (18, 15, 10, 251), (18, 15, 11, 251)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c14_pass :
    ∀ e ∈ certRowsW_18_13_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c14 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 251), (18, 15, 13, 208), (18, 15, 14, 124)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c15_pass :
    ∀ e ∈ certRowsW_18_13_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c15 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 74), (18, 16, 13, 62), (18, 16, 14, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c16_pass :
    ∀ e ∈ certRowsW_18_13_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c16 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1182), (18, 3, 1, 1182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c0_pass :
    ∀ e ∈ certRowsW_18_7_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1228), (18, 4, 1, 1228), (18, 4, 2, 1228), (18, 4, 3, 926)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c1_pass :
    ∀ e ∈ certRowsW_18_7_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1232), (18, 5, 1, 1232), (18, 5, 2, 1232), (18, 5, 3, 1232), (18, 5, 4, 972)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c2_pass :
    ∀ e ∈ certRowsW_18_7_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1204), (18, 6, 1, 1204), (18, 6, 2, 1204), (18, 6, 3, 1204), (18, 6, 4, 1204),
   (18, 6, 5, 976)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c3_pass :
    ∀ e ∈ certRowsW_18_7_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1149), (18, 7, 1, 1149), (18, 7, 2, 1149), (18, 7, 3, 1149), (18, 7, 4, 1149),
   (18, 7, 5, 1149), (18, 7, 6, 948)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c4_pass :
    ∀ e ∈ certRowsW_18_7_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1074), (18, 8, 1, 1074), (18, 8, 2, 1074), (18, 8, 3, 1074), (18, 8, 4, 1074),
   (18, 8, 5, 1074), (18, 8, 6, 1074), (18, 8, 7, 893)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c5_pass :
    ∀ e ∈ certRowsW_18_7_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 982), (18, 9, 1, 982), (18, 9, 2, 982), (18, 9, 3, 982), (18, 9, 4, 982),
   (18, 9, 5, 982), (18, 9, 6, 982), (18, 9, 7, 982), (18, 9, 8, 818)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c6_pass :
    ∀ e ∈ certRowsW_18_7_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 876), (18, 10, 1, 876), (18, 10, 2, 876), (18, 10, 3, 876), (18, 10, 4, 876),
   (18, 10, 5, 876), (18, 10, 6, 876), (18, 10, 7, 876), (18, 10, 8, 876), (18, 10, 9, 726)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c7_pass :
    ∀ e ∈ certRowsW_18_7_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 760), (18, 11, 1, 760), (18, 11, 2, 760), (18, 11, 3, 760), (18, 11, 4, 760),
   (18, 11, 5, 760), (18, 11, 6, 760), (18, 11, 7, 760), (18, 11, 8, 760), (18, 11, 9, 760),
   (18, 11, 10, 620)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c8_pass :
    ∀ e ∈ certRowsW_18_7_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 635), (18, 12, 1, 635), (18, 12, 2, 635), (18, 12, 3, 635), (18, 12, 4, 635),
   (18, 12, 5, 635), (18, 12, 6, 635), (18, 12, 7, 635), (18, 12, 8, 635), (18, 12, 9, 635),
   (18, 12, 10, 635), (18, 12, 11, 504)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c9_pass :
    ∀ e ∈ certRowsW_18_7_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 506), (18, 13, 1, 506), (18, 13, 2, 506), (18, 13, 3, 506), (18, 13, 4, 506),
   (18, 13, 5, 506), (18, 13, 6, 506), (18, 13, 7, 506), (18, 13, 8, 506), (18, 13, 9, 506),
   (18, 13, 10, 506), (18, 13, 11, 506)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c10_pass :
    ∀ e ∈ certRowsW_18_7_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 379)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c11_pass :
    ∀ e ∈ certRowsW_18_7_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 375), (18, 14, 1, 375), (18, 14, 2, 375), (18, 14, 3, 375), (18, 14, 4, 375),
   (18, 14, 5, 375), (18, 14, 6, 375), (18, 14, 7, 375), (18, 14, 8, 375), (18, 14, 9, 375),
   (18, 14, 10, 375), (18, 14, 11, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c12_pass :
    ∀ e ∈ certRowsW_18_7_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 375), (18, 14, 13, 250)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c13_pass :
    ∀ e ∈ certRowsW_18_7_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 247), (18, 15, 1, 247), (18, 15, 2, 247), (18, 15, 3, 247), (18, 15, 4, 247),
   (18, 15, 5, 247), (18, 15, 6, 247), (18, 15, 7, 247), (18, 15, 8, 247), (18, 15, 9, 247),
   (18, 15, 10, 247), (18, 15, 11, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c14_pass :
    ∀ e ∈ certRowsW_18_7_4_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 247), (18, 15, 13, 204), (18, 15, 14, 119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c15_pass :
    ∀ e ∈ certRowsW_18_7_4_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_4_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 73), (18, 16, 13, 59), (18, 16, 14, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_4_c16_pass :
    ∀ e ∈ certRowsW_18_7_4_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_4_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1177), (18, 3, 1, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c0_pass :
    ∀ e ∈ certRowsW_18_15_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1222), (18, 4, 1, 1222), (18, 4, 2, 1222), (18, 4, 3, 921)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c1_pass :
    ∀ e ∈ certRowsW_18_15_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1226), (18, 5, 1, 1226), (18, 5, 2, 1226), (18, 5, 3, 1226), (18, 5, 4, 966)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c2_pass :
    ∀ e ∈ certRowsW_18_15_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1198), (18, 6, 1, 1198), (18, 6, 2, 1198), (18, 6, 3, 1198), (18, 6, 4, 1198),
   (18, 6, 5, 970)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c3_pass :
    ∀ e ∈ certRowsW_18_15_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1143), (18, 7, 1, 1143), (18, 7, 2, 1143), (18, 7, 3, 1143), (18, 7, 4, 1143),
   (18, 7, 5, 1143), (18, 7, 6, 942)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c4_pass :
    ∀ e ∈ certRowsW_18_15_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1068), (18, 8, 1, 1068), (18, 8, 2, 1068), (18, 8, 3, 1068), (18, 8, 4, 1068),
   (18, 8, 5, 1068), (18, 8, 6, 1068), (18, 8, 7, 887)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c5_pass :
    ∀ e ∈ certRowsW_18_15_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 976), (18, 9, 1, 976), (18, 9, 2, 976), (18, 9, 3, 976), (18, 9, 4, 976),
   (18, 9, 5, 976), (18, 9, 6, 976), (18, 9, 7, 976), (18, 9, 8, 812)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c6_pass :
    ∀ e ∈ certRowsW_18_15_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 870), (18, 10, 1, 870), (18, 10, 2, 870), (18, 10, 3, 870), (18, 10, 4, 870),
   (18, 10, 5, 870), (18, 10, 6, 870), (18, 10, 7, 870), (18, 10, 8, 870), (18, 10, 9, 720)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c7_pass :
    ∀ e ∈ certRowsW_18_15_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 754), (18, 11, 1, 754), (18, 11, 2, 754), (18, 11, 3, 754), (18, 11, 4, 754),
   (18, 11, 5, 754), (18, 11, 6, 754), (18, 11, 7, 754), (18, 11, 8, 754), (18, 11, 9, 754),
   (18, 11, 10, 614)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c8_pass :
    ∀ e ∈ certRowsW_18_15_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 630), (18, 12, 1, 630), (18, 12, 2, 630), (18, 12, 3, 630), (18, 12, 4, 630),
   (18, 12, 5, 630), (18, 12, 6, 630), (18, 12, 7, 630), (18, 12, 8, 630), (18, 12, 9, 630),
   (18, 12, 10, 630), (18, 12, 11, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c9_pass :
    ∀ e ∈ certRowsW_18_15_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 501), (18, 13, 1, 501), (18, 13, 2, 501), (18, 13, 3, 501), (18, 13, 4, 501),
   (18, 13, 5, 501), (18, 13, 6, 501), (18, 13, 7, 501), (18, 13, 8, 501), (18, 13, 9, 501),
   (18, 13, 10, 501), (18, 13, 11, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c10_pass :
    ∀ e ∈ certRowsW_18_15_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c11_pass :
    ∀ e ∈ certRowsW_18_15_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 371), (18, 14, 1, 371), (18, 14, 2, 371), (18, 14, 3, 371), (18, 14, 4, 371),
   (18, 14, 5, 371), (18, 14, 6, 371), (18, 14, 7, 371), (18, 14, 8, 371), (18, 14, 9, 371),
   (18, 14, 10, 371), (18, 14, 11, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c12_pass :
    ∀ e ∈ certRowsW_18_15_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 371), (18, 14, 13, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c13_pass :
    ∀ e ∈ certRowsW_18_15_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c13 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 244), (18, 15, 1, 244), (18, 15, 2, 244), (18, 15, 3, 244), (18, 15, 4, 244),
   (18, 15, 5, 244), (18, 15, 6, 244), (18, 15, 7, 244), (18, 15, 8, 244), (18, 15, 9, 244),
   (18, 15, 10, 244), (18, 15, 11, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c14_pass :
    ∀ e ∈ certRowsW_18_15_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c14 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 244), (18, 15, 13, 200), (18, 15, 14, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c15_pass :
    ∀ e ∈ certRowsW_18_15_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c15 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 70), (18, 16, 13, 56), (18, 16, 14, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c16_pass :
    ∀ e ∈ certRowsW_18_15_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c16 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1172), (18, 3, 1, 1172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c0_pass :
    ∀ e ∈ certRowsW_18_2_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1217), (18, 4, 1, 1217), (18, 4, 2, 1217), (18, 4, 3, 916)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c1_pass :
    ∀ e ∈ certRowsW_18_2_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1221), (18, 5, 1, 1221), (18, 5, 2, 1221), (18, 5, 3, 1221), (18, 5, 4, 961)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c2_pass :
    ∀ e ∈ certRowsW_18_2_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1192), (18, 6, 1, 1192), (18, 6, 2, 1192), (18, 6, 3, 1192), (18, 6, 4, 1192),
   (18, 6, 5, 965)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c3_pass :
    ∀ e ∈ certRowsW_18_2_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c3 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1138), (18, 7, 1, 1138), (18, 7, 2, 1138), (18, 7, 3, 1138), (18, 7, 4, 1138),
   (18, 7, 5, 1138), (18, 7, 6, 936)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c4_pass :
    ∀ e ∈ certRowsW_18_2_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c4 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1062), (18, 8, 1, 1062), (18, 8, 2, 1062), (18, 8, 3, 1062), (18, 8, 4, 1062),
   (18, 8, 5, 1062), (18, 8, 6, 1062), (18, 8, 7, 882)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c5_pass :
    ∀ e ∈ certRowsW_18_2_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c5 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 970), (18, 9, 1, 970), (18, 9, 2, 970), (18, 9, 3, 970), (18, 9, 4, 970),
   (18, 9, 5, 970), (18, 9, 6, 970), (18, 9, 7, 970), (18, 9, 8, 806)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c6_pass :
    ∀ e ∈ certRowsW_18_2_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c6 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 865), (18, 10, 1, 865), (18, 10, 2, 865), (18, 10, 3, 865), (18, 10, 4, 865),
   (18, 10, 5, 865), (18, 10, 6, 865), (18, 10, 7, 865), (18, 10, 8, 865), (18, 10, 9, 714)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c7_pass :
    ∀ e ∈ certRowsW_18_2_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c7 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 749), (18, 11, 1, 749), (18, 11, 2, 749), (18, 11, 3, 749), (18, 11, 4, 749),
   (18, 11, 5, 749), (18, 11, 6, 749), (18, 11, 7, 749), (18, 11, 8, 749), (18, 11, 9, 749),
   (18, 11, 10, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c8_pass :
    ∀ e ∈ certRowsW_18_2_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c8 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 625), (18, 12, 1, 625), (18, 12, 2, 625), (18, 12, 3, 625), (18, 12, 4, 625),
   (18, 12, 5, 625), (18, 12, 6, 625), (18, 12, 7, 625), (18, 12, 8, 625), (18, 12, 9, 625),
   (18, 12, 10, 625), (18, 12, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c9_pass :
    ∀ e ∈ certRowsW_18_2_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c9 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 497), (18, 13, 1, 497), (18, 13, 2, 497), (18, 13, 3, 497), (18, 13, 4, 497),
   (18, 13, 5, 497), (18, 13, 6, 497), (18, 13, 7, 497), (18, 13, 8, 497), (18, 13, 9, 497),
   (18, 13, 10, 497), (18, 13, 11, 497)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c10_pass :
    ∀ e ∈ certRowsW_18_2_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c10 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c11_pass :
    ∀ e ∈ certRowsW_18_2_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c11 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 367), (18, 14, 1, 367), (18, 14, 2, 367), (18, 14, 3, 367), (18, 14, 4, 367),
   (18, 14, 5, 367), (18, 14, 6, 367), (18, 14, 7, 367), (18, 14, 8, 367), (18, 14, 9, 367),
   (18, 14, 10, 367), (18, 14, 11, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c12_pass :
    ∀ e ∈ certRowsW_18_2_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c12 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 367), (18, 14, 13, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c13_pass :
    ∀ e ∈ certRowsW_18_2_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c13 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 240), (18, 15, 1, 240), (18, 15, 2, 240), (18, 15, 3, 240), (18, 15, 4, 240),
   (18, 15, 5, 240), (18, 15, 6, 240), (18, 15, 7, 240), (18, 15, 8, 240), (18, 15, 9, 240),
   (18, 15, 10, 240), (18, 15, 11, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c14_pass :
    ∀ e ∈ certRowsW_18_2_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c14 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 240), (18, 15, 13, 196), (18, 15, 14, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c15_pass :
    ∀ e ∈ certRowsW_18_2_1_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c15 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 67), (18, 16, 13, 53), (18, 16, 14, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_2_1_c16_pass :
    ∀ e ∈ certRowsW_18_2_1_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c16 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_33_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1170), (18, 3, 1, 1170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c0_pass :
    ∀ e ∈ certRowsW_18_33_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1214), (18, 4, 1, 1214), (18, 4, 2, 1214), (18, 4, 3, 914)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c1_pass :
    ∀ e ∈ certRowsW_18_33_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1218), (18, 5, 1, 1218), (18, 5, 2, 1218), (18, 5, 3, 1218), (18, 5, 4, 958)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c2_pass :
    ∀ e ∈ certRowsW_18_33_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1189), (18, 6, 1, 1189), (18, 6, 2, 1189), (18, 6, 3, 1189), (18, 6, 4, 1189),
   (18, 6, 5, 962)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c3_pass :
    ∀ e ∈ certRowsW_18_33_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1135), (18, 7, 1, 1135), (18, 7, 2, 1135), (18, 7, 3, 1135), (18, 7, 4, 1135),
   (18, 7, 5, 1135), (18, 7, 6, 933)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c4_pass :
    ∀ e ∈ certRowsW_18_33_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1060), (18, 8, 1, 1060), (18, 8, 2, 1060), (18, 8, 3, 1060), (18, 8, 4, 1060),
   (18, 8, 5, 1060), (18, 8, 6, 1060), (18, 8, 7, 879)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c5_pass :
    ∀ e ∈ certRowsW_18_33_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 968), (18, 9, 1, 968), (18, 9, 2, 968), (18, 9, 3, 968), (18, 9, 4, 968),
   (18, 9, 5, 968), (18, 9, 6, 968), (18, 9, 7, 968), (18, 9, 8, 804)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c6_pass :
    ∀ e ∈ certRowsW_18_33_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 862), (18, 10, 1, 862), (18, 10, 2, 862), (18, 10, 3, 862), (18, 10, 4, 862),
   (18, 10, 5, 862), (18, 10, 6, 862), (18, 10, 7, 862), (18, 10, 8, 862), (18, 10, 9, 712)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c7_pass :
    ∀ e ∈ certRowsW_18_33_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 747), (18, 11, 1, 747), (18, 11, 2, 747), (18, 11, 3, 747), (18, 11, 4, 747),
   (18, 11, 5, 747), (18, 11, 6, 747), (18, 11, 7, 747), (18, 11, 8, 747), (18, 11, 9, 747),
   (18, 11, 10, 606)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c8_pass :
    ∀ e ∈ certRowsW_18_33_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 623), (18, 12, 1, 623), (18, 12, 2, 623), (18, 12, 3, 623), (18, 12, 4, 623),
   (18, 12, 5, 623), (18, 12, 6, 623), (18, 12, 7, 623), (18, 12, 8, 623), (18, 12, 9, 623),
   (18, 12, 10, 623), (18, 12, 11, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c9_pass :
    ∀ e ∈ certRowsW_18_33_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 495), (18, 13, 1, 495), (18, 13, 2, 495), (18, 13, 3, 495), (18, 13, 4, 495),
   (18, 13, 5, 495), (18, 13, 6, 495), (18, 13, 7, 495), (18, 13, 8, 495), (18, 13, 9, 495),
   (18, 13, 10, 495), (18, 13, 11, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c10_pass :
    ∀ e ∈ certRowsW_18_33_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c11_pass :
    ∀ e ∈ certRowsW_18_33_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 365), (18, 14, 1, 365), (18, 14, 2, 365), (18, 14, 3, 365), (18, 14, 4, 365),
   (18, 14, 5, 365), (18, 14, 6, 365), (18, 14, 7, 365), (18, 14, 8, 365), (18, 14, 9, 365),
   (18, 14, 10, 365), (18, 14, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c12_pass :
    ∀ e ∈ certRowsW_18_33_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 365), (18, 14, 13, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c13_pass :
    ∀ e ∈ certRowsW_18_33_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 239), (18, 15, 1, 239), (18, 15, 2, 239), (18, 15, 3, 239), (18, 15, 4, 239),
   (18, 15, 5, 239), (18, 15, 6, 239), (18, 15, 7, 239), (18, 15, 8, 239), (18, 15, 9, 239),
   (18, 15, 10, 239), (18, 15, 11, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c14_pass :
    ∀ e ∈ certRowsW_18_33_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 239), (18, 15, 13, 195), (18, 15, 14, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c15_pass :
    ∀ e ∈ certRowsW_18_33_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c15 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 66), (18, 16, 13, 51), (18, 16, 14, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c16_pass :
    ∀ e ∈ certRowsW_18_33_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c16 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1168), (18, 3, 1, 1168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c0_pass :
    ∀ e ∈ certRowsW_18_17_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1211), (18, 4, 1, 1211), (18, 4, 2, 1211), (18, 4, 3, 912)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c1_pass :
    ∀ e ∈ certRowsW_18_17_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1215), (18, 5, 1, 1215), (18, 5, 2, 1215), (18, 5, 3, 1215), (18, 5, 4, 955)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c2_pass :
    ∀ e ∈ certRowsW_18_17_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1187), (18, 6, 1, 1187), (18, 6, 2, 1187), (18, 6, 3, 1187), (18, 6, 4, 1187),
   (18, 6, 5, 959)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c3_pass :
    ∀ e ∈ certRowsW_18_17_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1132), (18, 7, 1, 1132), (18, 7, 2, 1132), (18, 7, 3, 1132), (18, 7, 4, 1132),
   (18, 7, 5, 1132), (18, 7, 6, 931)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c4_pass :
    ∀ e ∈ certRowsW_18_17_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1057), (18, 8, 1, 1057), (18, 8, 2, 1057), (18, 8, 3, 1057), (18, 8, 4, 1057),
   (18, 8, 5, 1057), (18, 8, 6, 1057), (18, 8, 7, 876)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c5_pass :
    ∀ e ∈ certRowsW_18_17_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 965), (18, 9, 1, 965), (18, 9, 2, 965), (18, 9, 3, 965), (18, 9, 4, 965),
   (18, 9, 5, 965), (18, 9, 6, 965), (18, 9, 7, 965), (18, 9, 8, 801)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c6_pass :
    ∀ e ∈ certRowsW_18_17_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 860), (18, 10, 1, 860), (18, 10, 2, 860), (18, 10, 3, 860), (18, 10, 4, 860),
   (18, 10, 5, 860), (18, 10, 6, 860), (18, 10, 7, 860), (18, 10, 8, 860), (18, 10, 9, 709)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c7_pass :
    ∀ e ∈ certRowsW_18_17_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 744), (18, 11, 1, 744), (18, 11, 2, 744), (18, 11, 3, 744), (18, 11, 4, 744),
   (18, 11, 5, 744), (18, 11, 6, 744), (18, 11, 7, 744), (18, 11, 8, 744), (18, 11, 9, 744),
   (18, 11, 10, 604)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c8_pass :
    ∀ e ∈ certRowsW_18_17_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 621), (18, 12, 1, 621), (18, 12, 2, 621), (18, 12, 3, 621), (18, 12, 4, 621),
   (18, 12, 5, 621), (18, 12, 6, 621), (18, 12, 7, 621), (18, 12, 8, 621), (18, 12, 9, 621),
   (18, 12, 10, 621), (18, 12, 11, 488)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c9_pass :
    ∀ e ∈ certRowsW_18_17_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 493), (18, 13, 1, 493), (18, 13, 2, 493), (18, 13, 3, 493), (18, 13, 4, 493),
   (18, 13, 5, 493), (18, 13, 6, 493), (18, 13, 7, 493), (18, 13, 8, 493), (18, 13, 9, 493),
   (18, 13, 10, 493), (18, 13, 11, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c10_pass :
    ∀ e ∈ certRowsW_18_17_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c11_pass :
    ∀ e ∈ certRowsW_18_17_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 363), (18, 14, 1, 363), (18, 14, 2, 363), (18, 14, 3, 363), (18, 14, 4, 363),
   (18, 14, 5, 363), (18, 14, 6, 363), (18, 14, 7, 363), (18, 14, 8, 363), (18, 14, 9, 363),
   (18, 14, 10, 363), (18, 14, 11, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c12_pass :
    ∀ e ∈ certRowsW_18_17_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 363), (18, 14, 13, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c13_pass :
    ∀ e ∈ certRowsW_18_17_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 237), (18, 15, 1, 237), (18, 15, 2, 237), (18, 15, 3, 237), (18, 15, 4, 237),
   (18, 15, 5, 237), (18, 15, 6, 237), (18, 15, 7, 237), (18, 15, 8, 237), (18, 15, 9, 237),
   (18, 15, 10, 237), (18, 15, 11, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c14_pass :
    ∀ e ∈ certRowsW_18_17_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 237), (18, 15, 13, 193), (18, 15, 14, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c15_pass :
    ∀ e ∈ certRowsW_18_17_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c15 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 74), (18, 16, 12, 64), (18, 16, 13, 50), (18, 16, 14, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c16_pass :
    ∀ e ∈ certRowsW_18_17_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c16 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_35_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1167), (18, 3, 1, 1167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c0_pass :
    ∀ e ∈ certRowsW_18_35_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c0 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1209), (18, 4, 1, 1209), (18, 4, 2, 1209), (18, 4, 3, 911)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c1_pass :
    ∀ e ∈ certRowsW_18_35_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c1 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1212), (18, 5, 1, 1212), (18, 5, 2, 1212), (18, 5, 3, 1212), (18, 5, 4, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c2_pass :
    ∀ e ∈ certRowsW_18_35_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c2 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1184), (18, 6, 1, 1184), (18, 6, 2, 1184), (18, 6, 3, 1184), (18, 6, 4, 1184),
   (18, 6, 5, 956)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c3_pass :
    ∀ e ∈ certRowsW_18_35_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c3 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1129), (18, 7, 1, 1129), (18, 7, 2, 1129), (18, 7, 3, 1129), (18, 7, 4, 1129),
   (18, 7, 5, 1129), (18, 7, 6, 928)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c4_pass :
    ∀ e ∈ certRowsW_18_35_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c4 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1054), (18, 8, 1, 1054), (18, 8, 2, 1054), (18, 8, 3, 1054), (18, 8, 4, 1054),
   (18, 8, 5, 1054), (18, 8, 6, 1054), (18, 8, 7, 873)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c5_pass :
    ∀ e ∈ certRowsW_18_35_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c5 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 962), (18, 9, 1, 962), (18, 9, 2, 962), (18, 9, 3, 962), (18, 9, 4, 962),
   (18, 9, 5, 962), (18, 9, 6, 962), (18, 9, 7, 962), (18, 9, 8, 798)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c6_pass :
    ∀ e ∈ certRowsW_18_35_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c6 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 857), (18, 10, 1, 857), (18, 10, 2, 857), (18, 10, 3, 857), (18, 10, 4, 857),
   (18, 10, 5, 857), (18, 10, 6, 857), (18, 10, 7, 857), (18, 10, 8, 857), (18, 10, 9, 706)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c7_pass :
    ∀ e ∈ certRowsW_18_35_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c7 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 742), (18, 11, 1, 742), (18, 11, 2, 742), (18, 11, 3, 742), (18, 11, 4, 742),
   (18, 11, 5, 742), (18, 11, 6, 742), (18, 11, 7, 742), (18, 11, 8, 742), (18, 11, 9, 742),
   (18, 11, 10, 601)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c8_pass :
    ∀ e ∈ certRowsW_18_35_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c8 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 619), (18, 12, 1, 619), (18, 12, 2, 619), (18, 12, 3, 619), (18, 12, 4, 619),
   (18, 12, 5, 619), (18, 12, 6, 619), (18, 12, 7, 619), (18, 12, 8, 619), (18, 12, 9, 619),
   (18, 12, 10, 619), (18, 12, 11, 486)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c9_pass :
    ∀ e ∈ certRowsW_18_35_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c9 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 491), (18, 13, 1, 491), (18, 13, 2, 491), (18, 13, 3, 491), (18, 13, 4, 491),
   (18, 13, 5, 491), (18, 13, 6, 491), (18, 13, 7, 491), (18, 13, 8, 491), (18, 13, 9, 491),
   (18, 13, 10, 491), (18, 13, 11, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c10_pass :
    ∀ e ∈ certRowsW_18_35_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c10 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c11_pass :
    ∀ e ∈ certRowsW_18_35_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c11 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 361), (18, 14, 1, 361), (18, 14, 2, 361), (18, 14, 3, 361), (18, 14, 4, 361),
   (18, 14, 5, 361), (18, 14, 6, 361), (18, 14, 7, 361), (18, 14, 8, 361), (18, 14, 9, 361),
   (18, 14, 10, 361), (18, 14, 11, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c12_pass :
    ∀ e ∈ certRowsW_18_35_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c12 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 361), (18, 14, 13, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c13_pass :
    ∀ e ∈ certRowsW_18_35_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c13 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 236), (18, 15, 1, 236), (18, 15, 2, 236), (18, 15, 3, 236), (18, 15, 4, 236),
   (18, 15, 5, 236), (18, 15, 6, 236), (18, 15, 7, 236), (18, 15, 8, 236), (18, 15, 9, 236),
   (18, 15, 10, 236), (18, 15, 11, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c14_pass :
    ∀ e ∈ certRowsW_18_35_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c14 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 236), (18, 15, 13, 191), (18, 15, 14, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c15_pass :
    ∀ e ∈ certRowsW_18_35_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c15 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 73), (18, 16, 12, 63), (18, 16, 13, 49), (18, 16, 14, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c16_pass :
    ∀ e ∈ certRowsW_18_35_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c16 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1165), (18, 3, 1, 1165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c0_pass :
    ∀ e ∈ certRowsW_18_9_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1206), (18, 4, 1, 1206), (18, 4, 2, 1206), (18, 4, 3, 909)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c1_pass :
    ∀ e ∈ certRowsW_18_9_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1210), (18, 5, 1, 1210), (18, 5, 2, 1210), (18, 5, 3, 1210), (18, 5, 4, 950)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c2_pass :
    ∀ e ∈ certRowsW_18_9_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1181), (18, 6, 1, 1181), (18, 6, 2, 1181), (18, 6, 3, 1181), (18, 6, 4, 1181),
   (18, 6, 5, 954)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c3_pass :
    ∀ e ∈ certRowsW_18_9_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1127), (18, 7, 1, 1127), (18, 7, 2, 1127), (18, 7, 3, 1127), (18, 7, 4, 1127),
   (18, 7, 5, 1127), (18, 7, 6, 925)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c4_pass :
    ∀ e ∈ certRowsW_18_9_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1052), (18, 8, 1, 1052), (18, 8, 2, 1052), (18, 8, 3, 1052), (18, 8, 4, 1052),
   (18, 8, 5, 1052), (18, 8, 6, 1052), (18, 8, 7, 871)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c5_pass :
    ∀ e ∈ certRowsW_18_9_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 960), (18, 9, 1, 960), (18, 9, 2, 960), (18, 9, 3, 960), (18, 9, 4, 960),
   (18, 9, 5, 960), (18, 9, 6, 960), (18, 9, 7, 960), (18, 9, 8, 796)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c6_pass :
    ∀ e ∈ certRowsW_18_9_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 855), (18, 10, 1, 855), (18, 10, 2, 855), (18, 10, 3, 855), (18, 10, 4, 855),
   (18, 10, 5, 855), (18, 10, 6, 855), (18, 10, 7, 855), (18, 10, 8, 855), (18, 10, 9, 704)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c7_pass :
    ∀ e ∈ certRowsW_18_9_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 739), (18, 11, 1, 739), (18, 11, 2, 739), (18, 11, 3, 739), (18, 11, 4, 739),
   (18, 11, 5, 739), (18, 11, 6, 739), (18, 11, 7, 739), (18, 11, 8, 739), (18, 11, 9, 739),
   (18, 11, 10, 599)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c8_pass :
    ∀ e ∈ certRowsW_18_9_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 616), (18, 12, 1, 616), (18, 12, 2, 616), (18, 12, 3, 616), (18, 12, 4, 616),
   (18, 12, 5, 616), (18, 12, 6, 616), (18, 12, 7, 616), (18, 12, 8, 616), (18, 12, 9, 616),
   (18, 12, 10, 616), (18, 12, 11, 483)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c9_pass :
    ∀ e ∈ certRowsW_18_9_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 489), (18, 13, 1, 489), (18, 13, 2, 489), (18, 13, 3, 489), (18, 13, 4, 489),
   (18, 13, 5, 489), (18, 13, 6, 489), (18, 13, 7, 489), (18, 13, 8, 489), (18, 13, 9, 489),
   (18, 13, 10, 489), (18, 13, 11, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c10_pass :
    ∀ e ∈ certRowsW_18_9_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c11_pass :
    ∀ e ∈ certRowsW_18_9_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 360), (18, 14, 1, 360), (18, 14, 2, 360), (18, 14, 3, 360), (18, 14, 4, 360),
   (18, 14, 5, 360), (18, 14, 6, 360), (18, 14, 7, 360), (18, 14, 8, 360), (18, 14, 9, 360),
   (18, 14, 10, 360), (18, 14, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c12_pass :
    ∀ e ∈ certRowsW_18_9_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 360), (18, 14, 13, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c13_pass :
    ∀ e ∈ certRowsW_18_9_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 234), (18, 15, 1, 234), (18, 15, 2, 234), (18, 15, 3, 234), (18, 15, 4, 234),
   (18, 15, 5, 234), (18, 15, 6, 234), (18, 15, 7, 234), (18, 15, 8, 234), (18, 15, 9, 234),
   (18, 15, 10, 234), (18, 15, 11, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c14_pass :
    ∀ e ∈ certRowsW_18_9_4_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 234), (18, 15, 13, 190), (18, 15, 14, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c15_pass :
    ∀ e ∈ certRowsW_18_9_4_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 72), (18, 16, 12, 62), (18, 16, 13, 48), (18, 16, 14, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_4_c16_pass :
    ∀ e ∈ certRowsW_18_9_4_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1204), (18, 4, 1, 1204), (18, 4, 2, 1204)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c0_pass :
    ∀ e ∈ certRowsW_18_37_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1207), (18, 5, 1, 1207), (18, 5, 2, 1207), (18, 5, 3, 1207), (18, 5, 4, 948)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c1_pass :
    ∀ e ∈ certRowsW_18_37_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1179), (18, 6, 1, 1179), (18, 6, 2, 1179), (18, 6, 3, 1179), (18, 6, 4, 1179),
   (18, 6, 5, 951)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c2_pass :
    ∀ e ∈ certRowsW_18_37_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1124), (18, 7, 1, 1124), (18, 7, 2, 1124), (18, 7, 3, 1124), (18, 7, 4, 1124),
   (18, 7, 5, 1124), (18, 7, 6, 923)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c3_pass :
    ∀ e ∈ certRowsW_18_37_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1049), (18, 8, 1, 1049), (18, 8, 2, 1049), (18, 8, 3, 1049), (18, 8, 4, 1049),
   (18, 8, 5, 1049), (18, 8, 6, 1049), (18, 8, 7, 868)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c4_pass :
    ∀ e ∈ certRowsW_18_37_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 957), (18, 9, 1, 957), (18, 9, 2, 957), (18, 9, 3, 957), (18, 9, 4, 957),
   (18, 9, 5, 957), (18, 9, 6, 957), (18, 9, 7, 957), (18, 9, 8, 793)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c5_pass :
    ∀ e ∈ certRowsW_18_37_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 853), (18, 10, 1, 853), (18, 10, 2, 853), (18, 10, 3, 853), (18, 10, 4, 853),
   (18, 10, 5, 853), (18, 10, 6, 853), (18, 10, 7, 853), (18, 10, 8, 853), (18, 10, 9, 701)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c6_pass :
    ∀ e ∈ certRowsW_18_37_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 737), (18, 11, 1, 737), (18, 11, 2, 737), (18, 11, 3, 737), (18, 11, 4, 737),
   (18, 11, 5, 737), (18, 11, 6, 737), (18, 11, 7, 737), (18, 11, 8, 737), (18, 11, 9, 737),
   (18, 11, 10, 597)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c7_pass :
    ∀ e ∈ certRowsW_18_37_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 614), (18, 12, 1, 614), (18, 12, 2, 614), (18, 12, 3, 614), (18, 12, 4, 614),
   (18, 12, 5, 614), (18, 12, 6, 614), (18, 12, 7, 614), (18, 12, 8, 614), (18, 12, 9, 614),
   (18, 12, 10, 614), (18, 12, 11, 481)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c8_pass :
    ∀ e ∈ certRowsW_18_37_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 487), (18, 13, 1, 487), (18, 13, 2, 487), (18, 13, 3, 487), (18, 13, 4, 487),
   (18, 13, 5, 487), (18, 13, 6, 487), (18, 13, 7, 487), (18, 13, 8, 487), (18, 13, 9, 487),
   (18, 13, 10, 487), (18, 13, 11, 487)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c9_pass :
    ∀ e ∈ certRowsW_18_37_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c10_pass :
    ∀ e ∈ certRowsW_18_37_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 358), (18, 14, 1, 358), (18, 14, 2, 358), (18, 14, 3, 358), (18, 14, 4, 358),
   (18, 14, 5, 358), (18, 14, 6, 358), (18, 14, 7, 358), (18, 14, 8, 358), (18, 14, 9, 358),
   (18, 14, 10, 358), (18, 14, 11, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c11_pass :
    ∀ e ∈ certRowsW_18_37_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 358), (18, 14, 13, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c12_pass :
    ∀ e ∈ certRowsW_18_37_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 233), (18, 15, 1, 233), (18, 15, 2, 233), (18, 15, 3, 233), (18, 15, 4, 233),
   (18, 15, 5, 233), (18, 15, 6, 233), (18, 15, 7, 233), (18, 15, 8, 233), (18, 15, 9, 233),
   (18, 15, 10, 233), (18, 15, 11, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c13_pass :
    ∀ e ∈ certRowsW_18_37_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 233), (18, 15, 13, 188), (18, 15, 14, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c14_pass :
    ∀ e ∈ certRowsW_18_37_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 71), (18, 16, 12, 61), (18, 16, 13, 46), (18, 16, 14, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c15_pass :
    ∀ e ∈ certRowsW_18_37_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c15 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1164), (18, 3, 1, 1164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c0_pass :
    ∀ e ∈ certRowsW_18_19_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1201), (18, 4, 1, 1201), (18, 4, 2, 1201), (18, 4, 3, 908)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c1_pass :
    ∀ e ∈ certRowsW_18_19_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1205), (18, 5, 1, 1205), (18, 5, 2, 1205), (18, 5, 3, 1205), (18, 5, 4, 945)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c2_pass :
    ∀ e ∈ certRowsW_18_19_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1176), (18, 6, 1, 1176), (18, 6, 2, 1176), (18, 6, 3, 1176), (18, 6, 4, 1176),
   (18, 6, 5, 949)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c3_pass :
    ∀ e ∈ certRowsW_18_19_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1122), (18, 7, 1, 1122), (18, 7, 2, 1122), (18, 7, 3, 1122), (18, 7, 4, 1122),
   (18, 7, 5, 1122), (18, 7, 6, 920)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c4_pass :
    ∀ e ∈ certRowsW_18_19_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1047), (18, 8, 1, 1047), (18, 8, 2, 1047), (18, 8, 3, 1047), (18, 8, 4, 1047),
   (18, 8, 5, 1047), (18, 8, 6, 1047), (18, 8, 7, 866)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c5_pass :
    ∀ e ∈ certRowsW_18_19_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 955), (18, 9, 1, 955), (18, 9, 2, 955), (18, 9, 3, 955), (18, 9, 4, 955),
   (18, 9, 5, 955), (18, 9, 6, 955), (18, 9, 7, 955), (18, 9, 8, 791)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c6_pass :
    ∀ e ∈ certRowsW_18_19_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 850), (18, 10, 1, 850), (18, 10, 2, 850), (18, 10, 3, 850), (18, 10, 4, 850),
   (18, 10, 5, 850), (18, 10, 6, 850), (18, 10, 7, 850), (18, 10, 8, 850), (18, 10, 9, 699)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c7_pass :
    ∀ e ∈ certRowsW_18_19_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 735), (18, 11, 1, 735), (18, 11, 2, 735), (18, 11, 3, 735), (18, 11, 4, 735),
   (18, 11, 5, 735), (18, 11, 6, 735), (18, 11, 7, 735), (18, 11, 8, 735), (18, 11, 9, 735),
   (18, 11, 10, 594)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c8_pass :
    ∀ e ∈ certRowsW_18_19_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 612), (18, 12, 1, 612), (18, 12, 2, 612), (18, 12, 3, 612), (18, 12, 4, 612),
   (18, 12, 5, 612), (18, 12, 6, 612), (18, 12, 7, 612), (18, 12, 8, 612), (18, 12, 9, 612),
   (18, 12, 10, 612), (18, 12, 11, 479)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c9_pass :
    ∀ e ∈ certRowsW_18_19_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 485), (18, 13, 1, 485), (18, 13, 2, 485), (18, 13, 3, 485), (18, 13, 4, 485),
   (18, 13, 5, 485), (18, 13, 6, 485), (18, 13, 7, 485), (18, 13, 8, 485), (18, 13, 9, 485),
   (18, 13, 10, 485), (18, 13, 11, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c10_pass :
    ∀ e ∈ certRowsW_18_19_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 356)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c11_pass :
    ∀ e ∈ certRowsW_18_19_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 356), (18, 14, 1, 356), (18, 14, 2, 356), (18, 14, 3, 356), (18, 14, 4, 356),
   (18, 14, 5, 356), (18, 14, 6, 356), (18, 14, 7, 356), (18, 14, 8, 356), (18, 14, 9, 356),
   (18, 14, 10, 356), (18, 14, 11, 356)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c12_pass :
    ∀ e ∈ certRowsW_18_19_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 356), (18, 14, 13, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c13_pass :
    ∀ e ∈ certRowsW_18_19_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 232), (18, 15, 1, 232), (18, 15, 2, 232), (18, 15, 3, 232), (18, 15, 4, 232),
   (18, 15, 5, 232), (18, 15, 6, 232), (18, 15, 7, 232), (18, 15, 8, 232), (18, 15, 9, 232),
   (18, 15, 10, 232), (18, 15, 11, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c14_pass :
    ∀ e ∈ certRowsW_18_19_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c14 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 232), (18, 15, 13, 187), (18, 15, 14, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c15_pass :
    ∀ e ∈ certRowsW_18_19_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c15 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 70), (18, 16, 12, 60), (18, 16, 13, 45), (18, 16, 14, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c16_pass :
    ∀ e ∈ certRowsW_18_19_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c16 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_39_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1163), (18, 3, 1, 1163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c0_pass :
    ∀ e ∈ certRowsW_18_39_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1199), (18, 4, 1, 1199), (18, 4, 2, 1199), (18, 4, 3, 907)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c1_pass :
    ∀ e ∈ certRowsW_18_39_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1202), (18, 5, 1, 1202), (18, 5, 2, 1202), (18, 5, 3, 1202), (18, 5, 4, 943)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c2_pass :
    ∀ e ∈ certRowsW_18_39_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1174), (18, 6, 1, 1174), (18, 6, 2, 1174), (18, 6, 3, 1174), (18, 6, 4, 1174),
   (18, 6, 5, 946)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c3_pass :
    ∀ e ∈ certRowsW_18_39_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1119), (18, 7, 1, 1119), (18, 7, 2, 1119), (18, 7, 3, 1119), (18, 7, 4, 1119),
   (18, 7, 5, 1119), (18, 7, 6, 918)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c4_pass :
    ∀ e ∈ certRowsW_18_39_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1044), (18, 8, 1, 1044), (18, 8, 2, 1044), (18, 8, 3, 1044), (18, 8, 4, 1044),
   (18, 8, 5, 1044), (18, 8, 6, 1044), (18, 8, 7, 863)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c5_pass :
    ∀ e ∈ certRowsW_18_39_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 953), (18, 9, 1, 953), (18, 9, 2, 953), (18, 9, 3, 953), (18, 9, 4, 953),
   (18, 9, 5, 953), (18, 9, 6, 953), (18, 9, 7, 953), (18, 9, 8, 788)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c6_pass :
    ∀ e ∈ certRowsW_18_39_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 848), (18, 10, 1, 848), (18, 10, 2, 848), (18, 10, 3, 848), (18, 10, 4, 848),
   (18, 10, 5, 848), (18, 10, 6, 848), (18, 10, 7, 848), (18, 10, 8, 848), (18, 10, 9, 697)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c7_pass :
    ∀ e ∈ certRowsW_18_39_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 733), (18, 11, 1, 733), (18, 11, 2, 733), (18, 11, 3, 733), (18, 11, 4, 733),
   (18, 11, 5, 733), (18, 11, 6, 733), (18, 11, 7, 733), (18, 11, 8, 733), (18, 11, 9, 733),
   (18, 11, 10, 592)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c8_pass :
    ∀ e ∈ certRowsW_18_39_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 610), (18, 12, 1, 610), (18, 12, 2, 610), (18, 12, 3, 610), (18, 12, 4, 610),
   (18, 12, 5, 610), (18, 12, 6, 610), (18, 12, 7, 610), (18, 12, 8, 610), (18, 12, 9, 610),
   (18, 12, 10, 610), (18, 12, 11, 477)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c9_pass :
    ∀ e ∈ certRowsW_18_39_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 483), (18, 13, 1, 483), (18, 13, 2, 483), (18, 13, 3, 483), (18, 13, 4, 483),
   (18, 13, 5, 483), (18, 13, 6, 483), (18, 13, 7, 483), (18, 13, 8, 483), (18, 13, 9, 483),
   (18, 13, 10, 483), (18, 13, 11, 483)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c10_pass :
    ∀ e ∈ certRowsW_18_39_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c11_pass :
    ∀ e ∈ certRowsW_18_39_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c11 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 355), (18, 14, 1, 355), (18, 14, 2, 355), (18, 14, 3, 355), (18, 14, 4, 355),
   (18, 14, 5, 355), (18, 14, 6, 355), (18, 14, 7, 355), (18, 14, 8, 355), (18, 14, 9, 355),
   (18, 14, 10, 355), (18, 14, 11, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c12_pass :
    ∀ e ∈ certRowsW_18_39_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c12 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 355), (18, 14, 13, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c13_pass :
    ∀ e ∈ certRowsW_18_39_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c13 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 230), (18, 15, 1, 230), (18, 15, 2, 230), (18, 15, 3, 230), (18, 15, 4, 230),
   (18, 15, 5, 230), (18, 15, 6, 230), (18, 15, 7, 230), (18, 15, 8, 230), (18, 15, 9, 230),
   (18, 15, 10, 230), (18, 15, 11, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c14_pass :
    ∀ e ∈ certRowsW_18_39_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c14 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 230), (18, 15, 13, 186), (18, 15, 14, 99)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c15_pass :
    ∀ e ∈ certRowsW_18_39_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c15 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_39_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 59), (18, 16, 13, 44), (18, 16, 14, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_39_16_c16_pass :
    ∀ e ∈ certRowsW_18_39_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_39_16_c16 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_18_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1197), (18, 4, 1, 1197), (18, 4, 2, 1197)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c0_pass :
    ∀ e ∈ certRowsW_18_5_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1200), (18, 5, 1, 1200), (18, 5, 2, 1200), (18, 5, 3, 1200), (18, 5, 4, 941)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c1_pass :
    ∀ e ∈ certRowsW_18_5_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1171), (18, 6, 1, 1171), (18, 6, 2, 1171), (18, 6, 3, 1171), (18, 6, 4, 1171),
   (18, 6, 5, 944)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c2_pass :
    ∀ e ∈ certRowsW_18_5_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1117), (18, 7, 1, 1117), (18, 7, 2, 1117), (18, 7, 3, 1117), (18, 7, 4, 1117),
   (18, 7, 5, 1117), (18, 7, 6, 915)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c3_pass :
    ∀ e ∈ certRowsW_18_5_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1042), (18, 8, 1, 1042), (18, 8, 2, 1042), (18, 8, 3, 1042), (18, 8, 4, 1042),
   (18, 8, 5, 1042), (18, 8, 6, 1042), (18, 8, 7, 861)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c4_pass :
    ∀ e ∈ certRowsW_18_5_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 950), (18, 9, 1, 950), (18, 9, 2, 950), (18, 9, 3, 950), (18, 9, 4, 950),
   (18, 9, 5, 950), (18, 9, 6, 950), (18, 9, 7, 950), (18, 9, 8, 786)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c5_pass :
    ∀ e ∈ certRowsW_18_5_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 846), (18, 10, 1, 846), (18, 10, 2, 846), (18, 10, 3, 846), (18, 10, 4, 846),
   (18, 10, 5, 846), (18, 10, 6, 846), (18, 10, 7, 846), (18, 10, 8, 846), (18, 10, 9, 694)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c6_pass :
    ∀ e ∈ certRowsW_18_5_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 731), (18, 11, 1, 731), (18, 11, 2, 731), (18, 11, 3, 731), (18, 11, 4, 731),
   (18, 11, 5, 731), (18, 11, 6, 731), (18, 11, 7, 731), (18, 11, 8, 731), (18, 11, 9, 731),
   (18, 11, 10, 590)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c7_pass :
    ∀ e ∈ certRowsW_18_5_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 608), (18, 12, 1, 608), (18, 12, 2, 608), (18, 12, 3, 608), (18, 12, 4, 608),
   (18, 12, 5, 608), (18, 12, 6, 608), (18, 12, 7, 608), (18, 12, 8, 608), (18, 12, 9, 608),
   (18, 12, 10, 608), (18, 12, 11, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c8_pass :
    ∀ e ∈ certRowsW_18_5_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 481), (18, 13, 1, 481), (18, 13, 2, 481), (18, 13, 3, 481), (18, 13, 4, 481),
   (18, 13, 5, 481), (18, 13, 6, 481), (18, 13, 7, 481), (18, 13, 8, 481), (18, 13, 9, 481),
   (18, 13, 10, 481), (18, 13, 11, 481)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c9_pass :
    ∀ e ∈ certRowsW_18_5_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 352)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c10_pass :
    ∀ e ∈ certRowsW_18_5_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 353), (18, 14, 1, 353), (18, 14, 2, 353), (18, 14, 3, 353), (18, 14, 4, 353),
   (18, 14, 5, 353), (18, 14, 6, 353), (18, 14, 7, 353), (18, 14, 8, 353), (18, 14, 9, 353),
   (18, 14, 10, 353), (18, 14, 11, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c11_pass :
    ∀ e ∈ certRowsW_18_5_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 353), (18, 14, 13, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c12_pass :
    ∀ e ∈ certRowsW_18_5_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 229), (18, 15, 1, 229), (18, 15, 2, 229), (18, 15, 3, 229), (18, 15, 4, 229),
   (18, 15, 5, 229), (18, 15, 6, 229), (18, 15, 7, 229), (18, 15, 8, 229), (18, 15, 9, 229),
   (18, 15, 10, 229), (18, 15, 11, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c13_pass :
    ∀ e ∈ certRowsW_18_5_2_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 229), (18, 15, 13, 184), (18, 15, 14, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c14_pass :
    ∀ e ∈ certRowsW_18_5_2_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 68), (18, 16, 12, 58), (18, 16, 13, 43), (18, 16, 14, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c15_pass :
    ∀ e ∈ certRowsW_18_5_2_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c15 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_41_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1162), (18, 3, 1, 1162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c0_pass :
    ∀ e ∈ certRowsW_18_41_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c0 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1194), (18, 4, 1, 1194), (18, 4, 2, 1194), (18, 4, 3, 906)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c1_pass :
    ∀ e ∈ certRowsW_18_41_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c1 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1198), (18, 5, 1, 1198), (18, 5, 2, 1198), (18, 5, 3, 1198), (18, 5, 4, 938)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c2_pass :
    ∀ e ∈ certRowsW_18_41_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c2 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1169), (18, 6, 1, 1169), (18, 6, 2, 1169), (18, 6, 3, 1169), (18, 6, 4, 1169),
   (18, 6, 5, 942)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c3_pass :
    ∀ e ∈ certRowsW_18_41_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c3 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1115), (18, 7, 1, 1115), (18, 7, 2, 1115), (18, 7, 3, 1115), (18, 7, 4, 1115),
   (18, 7, 5, 1115), (18, 7, 6, 913)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c4_pass :
    ∀ e ∈ certRowsW_18_41_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c4 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1040), (18, 8, 1, 1040), (18, 8, 2, 1040), (18, 8, 3, 1040), (18, 8, 4, 1040),
   (18, 8, 5, 1040), (18, 8, 6, 1040), (18, 8, 7, 859)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c5_pass :
    ∀ e ∈ certRowsW_18_41_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c5 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 948), (18, 9, 1, 948), (18, 9, 2, 948), (18, 9, 3, 948), (18, 9, 4, 948),
   (18, 9, 5, 948), (18, 9, 6, 948), (18, 9, 7, 948), (18, 9, 8, 784)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c6_pass :
    ∀ e ∈ certRowsW_18_41_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c6 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 844), (18, 10, 1, 844), (18, 10, 2, 844), (18, 10, 3, 844), (18, 10, 4, 844),
   (18, 10, 5, 844), (18, 10, 6, 844), (18, 10, 7, 844), (18, 10, 8, 844), (18, 10, 9, 692)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c7_pass :
    ∀ e ∈ certRowsW_18_41_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c7 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 729), (18, 11, 1, 729), (18, 11, 2, 729), (18, 11, 3, 729), (18, 11, 4, 729),
   (18, 11, 5, 729), (18, 11, 6, 729), (18, 11, 7, 729), (18, 11, 8, 729), (18, 11, 9, 729),
   (18, 11, 10, 588)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c8_pass :
    ∀ e ∈ certRowsW_18_41_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c8 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 606), (18, 12, 1, 606), (18, 12, 2, 606), (18, 12, 3, 606), (18, 12, 4, 606),
   (18, 12, 5, 606), (18, 12, 6, 606), (18, 12, 7, 606), (18, 12, 8, 606), (18, 12, 9, 606),
   (18, 12, 10, 606), (18, 12, 11, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c9_pass :
    ∀ e ∈ certRowsW_18_41_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c9 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 480), (18, 13, 1, 480), (18, 13, 2, 480), (18, 13, 3, 480), (18, 13, 4, 480),
   (18, 13, 5, 480), (18, 13, 6, 480), (18, 13, 7, 480), (18, 13, 8, 480), (18, 13, 9, 480),
   (18, 13, 10, 480), (18, 13, 11, 480)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c10_pass :
    ∀ e ∈ certRowsW_18_41_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c10 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 350)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c11_pass :
    ∀ e ∈ certRowsW_18_41_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c11 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 352), (18, 14, 1, 352), (18, 14, 2, 352), (18, 14, 3, 352), (18, 14, 4, 352),
   (18, 14, 5, 352), (18, 14, 6, 352), (18, 14, 7, 352), (18, 14, 8, 352), (18, 14, 9, 352),
   (18, 14, 10, 352), (18, 14, 11, 352)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c12_pass :
    ∀ e ∈ certRowsW_18_41_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c12 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 352), (18, 14, 13, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c13_pass :
    ∀ e ∈ certRowsW_18_41_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c13 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 228), (18, 15, 1, 228), (18, 15, 2, 228), (18, 15, 3, 228), (18, 15, 4, 228),
   (18, 15, 5, 228), (18, 15, 6, 228), (18, 15, 7, 228), (18, 15, 8, 228), (18, 15, 9, 228),
   (18, 15, 10, 228), (18, 15, 11, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c14_pass :
    ∀ e ∈ certRowsW_18_41_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c14 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 228), (18, 15, 13, 183), (18, 15, 14, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c15_pass :
    ∀ e ∈ certRowsW_18_41_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c15 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 74), (18, 16, 11, 67), (18, 16, 12, 57), (18, 16, 13, 42), (18, 16, 14, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c16_pass :
    ∀ e ∈ certRowsW_18_41_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c16 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1190), (18, 4, 1, 1190), (18, 4, 2, 1190)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c0_pass :
    ∀ e ∈ certRowsW_18_43_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1193), (18, 5, 1, 1193), (18, 5, 2, 1193), (18, 5, 3, 1193), (18, 5, 4, 934)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c1_pass :
    ∀ e ∈ certRowsW_18_43_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1164), (18, 6, 1, 1164), (18, 6, 2, 1164), (18, 6, 3, 1164), (18, 6, 4, 1164),
   (18, 6, 5, 937)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c2_pass :
    ∀ e ∈ certRowsW_18_43_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1110), (18, 7, 1, 1110), (18, 7, 2, 1110), (18, 7, 3, 1110), (18, 7, 4, 1110),
   (18, 7, 5, 1110), (18, 7, 6, 908)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c3_pass :
    ∀ e ∈ certRowsW_18_43_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1035), (18, 8, 1, 1035), (18, 8, 2, 1035), (18, 8, 3, 1035), (18, 8, 4, 1035),
   (18, 8, 5, 1035), (18, 8, 6, 1035), (18, 8, 7, 854)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c4_pass :
    ∀ e ∈ certRowsW_18_43_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 944), (18, 9, 1, 944), (18, 9, 2, 944), (18, 9, 3, 944), (18, 9, 4, 944),
   (18, 9, 5, 944), (18, 9, 6, 944), (18, 9, 7, 944), (18, 9, 8, 779)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c5_pass :
    ∀ e ∈ certRowsW_18_43_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 839), (18, 10, 1, 839), (18, 10, 2, 839), (18, 10, 3, 839), (18, 10, 4, 839),
   (18, 10, 5, 839), (18, 10, 6, 839), (18, 10, 7, 839), (18, 10, 8, 839), (18, 10, 9, 688)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c6_pass :
    ∀ e ∈ certRowsW_18_43_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 725), (18, 11, 1, 725), (18, 11, 2, 725), (18, 11, 3, 725), (18, 11, 4, 725),
   (18, 11, 5, 725), (18, 11, 6, 725), (18, 11, 7, 725), (18, 11, 8, 725), (18, 11, 9, 725),
   (18, 11, 10, 583)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c7_pass :
    ∀ e ∈ certRowsW_18_43_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 603), (18, 12, 1, 603), (18, 12, 2, 603), (18, 12, 3, 603), (18, 12, 4, 603),
   (18, 12, 5, 603), (18, 12, 6, 603), (18, 12, 7, 603), (18, 12, 8, 603), (18, 12, 9, 603),
   (18, 12, 10, 603), (18, 12, 11, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c8_pass :
    ∀ e ∈ certRowsW_18_43_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c8 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 476), (18, 13, 1, 476), (18, 13, 2, 476), (18, 13, 3, 476), (18, 13, 4, 476),
   (18, 13, 5, 476), (18, 13, 6, 476), (18, 13, 7, 476), (18, 13, 8, 476), (18, 13, 9, 476),
   (18, 13, 10, 476), (18, 13, 11, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c9_pass :
    ∀ e ∈ certRowsW_18_43_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c9 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c10_pass :
    ∀ e ∈ certRowsW_18_43_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c10 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 349), (18, 14, 1, 349), (18, 14, 2, 349), (18, 14, 3, 349), (18, 14, 4, 349),
   (18, 14, 5, 349), (18, 14, 6, 349), (18, 14, 7, 349), (18, 14, 8, 349), (18, 14, 9, 349),
   (18, 14, 10, 349), (18, 14, 11, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c11_pass :
    ∀ e ∈ certRowsW_18_43_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c11 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 349), (18, 14, 13, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c12_pass :
    ∀ e ∈ certRowsW_18_43_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c12 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 226), (18, 15, 1, 226), (18, 15, 2, 226), (18, 15, 3, 226), (18, 15, 4, 226),
   (18, 15, 5, 226), (18, 15, 6, 226), (18, 15, 7, 226), (18, 15, 8, 226), (18, 15, 9, 226),
   (18, 15, 10, 226), (18, 15, 11, 226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c13_pass :
    ∀ e ∈ certRowsW_18_43_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c13 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 226), (18, 15, 13, 181), (18, 15, 14, 93)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c14_pass :
    ∀ e ∈ certRowsW_18_43_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c14 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 72), (18, 16, 11, 65), (18, 16, 12, 55), (18, 16, 13, 40), (18, 16, 14, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c15_pass :
    ∀ e ∈ certRowsW_18_43_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c15 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1188), (18, 4, 1, 1188), (18, 4, 2, 1188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c0_pass :
    ∀ e ∈ certRowsW_18_11_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1191), (18, 5, 1, 1191), (18, 5, 2, 1191), (18, 5, 3, 1191), (18, 5, 4, 932)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c1_pass :
    ∀ e ∈ certRowsW_18_11_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1162), (18, 6, 1, 1162), (18, 6, 2, 1162), (18, 6, 3, 1162), (18, 6, 4, 1162),
   (18, 6, 5, 935)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c2_pass :
    ∀ e ∈ certRowsW_18_11_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1108), (18, 7, 1, 1108), (18, 7, 2, 1108), (18, 7, 3, 1108), (18, 7, 4, 1108),
   (18, 7, 5, 1108), (18, 7, 6, 906)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c3_pass :
    ∀ e ∈ certRowsW_18_11_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1033), (18, 8, 1, 1033), (18, 8, 2, 1033), (18, 8, 3, 1033), (18, 8, 4, 1033),
   (18, 8, 5, 1033), (18, 8, 6, 1033), (18, 8, 7, 852)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c4_pass :
    ∀ e ∈ certRowsW_18_11_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 942), (18, 9, 1, 942), (18, 9, 2, 942), (18, 9, 3, 942), (18, 9, 4, 942),
   (18, 9, 5, 942), (18, 9, 6, 942), (18, 9, 7, 942), (18, 9, 8, 777)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c5_pass :
    ∀ e ∈ certRowsW_18_11_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 837), (18, 10, 1, 837), (18, 10, 2, 837), (18, 10, 3, 837), (18, 10, 4, 837),
   (18, 10, 5, 837), (18, 10, 6, 837), (18, 10, 7, 837), (18, 10, 8, 837), (18, 10, 9, 686)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c6_pass :
    ∀ e ∈ certRowsW_18_11_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 723), (18, 11, 1, 723), (18, 11, 2, 723), (18, 11, 3, 723), (18, 11, 4, 723),
   (18, 11, 5, 723), (18, 11, 6, 723), (18, 11, 7, 723), (18, 11, 8, 723), (18, 11, 9, 723),
   (18, 11, 10, 581)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c7_pass :
    ∀ e ∈ certRowsW_18_11_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 601), (18, 12, 1, 601), (18, 12, 2, 601), (18, 12, 3, 601), (18, 12, 4, 601),
   (18, 12, 5, 601), (18, 12, 6, 601), (18, 12, 7, 601), (18, 12, 8, 601), (18, 12, 9, 601),
   (18, 12, 10, 601), (18, 12, 11, 467)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c8_pass :
    ∀ e ∈ certRowsW_18_11_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 475), (18, 13, 1, 475), (18, 13, 2, 475), (18, 13, 3, 475), (18, 13, 4, 475),
   (18, 13, 5, 475), (18, 13, 6, 475), (18, 13, 7, 475), (18, 13, 8, 475), (18, 13, 9, 475),
   (18, 13, 10, 475), (18, 13, 11, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c9_pass :
    ∀ e ∈ certRowsW_18_11_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c10_pass :
    ∀ e ∈ certRowsW_18_11_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 348), (18, 14, 1, 348), (18, 14, 2, 348), (18, 14, 3, 348), (18, 14, 4, 348),
   (18, 14, 5, 348), (18, 14, 6, 348), (18, 14, 7, 348), (18, 14, 8, 348), (18, 14, 9, 348),
   (18, 14, 10, 348), (18, 14, 11, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c11_pass :
    ∀ e ∈ certRowsW_18_11_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 348), (18, 14, 13, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c12_pass :
    ∀ e ∈ certRowsW_18_11_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 225), (18, 15, 1, 225), (18, 15, 2, 225), (18, 15, 3, 225), (18, 15, 4, 225),
   (18, 15, 5, 225), (18, 15, 6, 225), (18, 15, 7, 225), (18, 15, 8, 225), (18, 15, 9, 225),
   (18, 15, 10, 225), (18, 15, 11, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c13_pass :
    ∀ e ∈ certRowsW_18_11_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 225), (18, 15, 13, 179), (18, 15, 14, 92)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c14_pass :
    ∀ e ∈ certRowsW_18_11_4_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 71), (18, 16, 11, 64), (18, 16, 12, 54), (18, 16, 13, 39), (18, 16, 14, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c15_pass :
    ∀ e ∈ certRowsW_18_11_4_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1161), (18, 3, 1, 1161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c0_pass :
    ∀ e ∈ certRowsW_18_45_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1186), (18, 4, 1, 1186), (18, 4, 2, 1186), (18, 4, 3, 905)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c1_pass :
    ∀ e ∈ certRowsW_18_45_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1189), (18, 5, 1, 1189), (18, 5, 2, 1189), (18, 5, 3, 1189), (18, 5, 4, 930)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c2_pass :
    ∀ e ∈ certRowsW_18_45_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1160), (18, 6, 1, 1160), (18, 6, 2, 1160), (18, 6, 3, 1160), (18, 6, 4, 1160),
   (18, 6, 5, 933)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c3_pass :
    ∀ e ∈ certRowsW_18_45_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1105), (18, 7, 1, 1105), (18, 7, 2, 1105), (18, 7, 3, 1105), (18, 7, 4, 1105),
   (18, 7, 5, 1105), (18, 7, 6, 904)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c4_pass :
    ∀ e ∈ certRowsW_18_45_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1031), (18, 8, 1, 1031), (18, 8, 2, 1031), (18, 8, 3, 1031), (18, 8, 4, 1031),
   (18, 8, 5, 1031), (18, 8, 6, 1031), (18, 8, 7, 849)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c5_pass :
    ∀ e ∈ certRowsW_18_45_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 940), (18, 9, 1, 940), (18, 9, 2, 940), (18, 9, 3, 940), (18, 9, 4, 940),
   (18, 9, 5, 940), (18, 9, 6, 940), (18, 9, 7, 940), (18, 9, 8, 775)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c6_pass :
    ∀ e ∈ certRowsW_18_45_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 835), (18, 10, 1, 835), (18, 10, 2, 835), (18, 10, 3, 835), (18, 10, 4, 835),
   (18, 10, 5, 835), (18, 10, 6, 835), (18, 10, 7, 835), (18, 10, 8, 835), (18, 10, 9, 684)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c7_pass :
    ∀ e ∈ certRowsW_18_45_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 721), (18, 11, 1, 721), (18, 11, 2, 721), (18, 11, 3, 721), (18, 11, 4, 721),
   (18, 11, 5, 721), (18, 11, 6, 721), (18, 11, 7, 721), (18, 11, 8, 721), (18, 11, 9, 721),
   (18, 11, 10, 579)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c8_pass :
    ∀ e ∈ certRowsW_18_45_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 599), (18, 12, 1, 599), (18, 12, 2, 599), (18, 12, 3, 599), (18, 12, 4, 599),
   (18, 12, 5, 599), (18, 12, 6, 599), (18, 12, 7, 599), (18, 12, 8, 599), (18, 12, 9, 599),
   (18, 12, 10, 599), (18, 12, 11, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c9_pass :
    ∀ e ∈ certRowsW_18_45_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 473), (18, 13, 1, 473), (18, 13, 2, 473), (18, 13, 3, 473), (18, 13, 4, 473),
   (18, 13, 5, 473), (18, 13, 6, 473), (18, 13, 7, 473), (18, 13, 8, 473), (18, 13, 9, 473),
   (18, 13, 10, 473), (18, 13, 11, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c10_pass :
    ∀ e ∈ certRowsW_18_45_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c10 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c11_pass :
    ∀ e ∈ certRowsW_18_45_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c11 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 346), (18, 14, 1, 346), (18, 14, 2, 346), (18, 14, 3, 346), (18, 14, 4, 346),
   (18, 14, 5, 346), (18, 14, 6, 346), (18, 14, 7, 346), (18, 14, 8, 346), (18, 14, 9, 346),
   (18, 14, 10, 346), (18, 14, 11, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c12_pass :
    ∀ e ∈ certRowsW_18_45_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c12 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 346), (18, 14, 13, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c13_pass :
    ∀ e ∈ certRowsW_18_45_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c13 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 224), (18, 15, 1, 224), (18, 15, 2, 224), (18, 15, 3, 224), (18, 15, 4, 224),
   (18, 15, 5, 224), (18, 15, 6, 224), (18, 15, 7, 224), (18, 15, 8, 224), (18, 15, 9, 224),
   (18, 15, 10, 224), (18, 15, 11, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c14_pass :
    ∀ e ∈ certRowsW_18_45_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c14 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 224), (18, 15, 13, 178), (18, 15, 14, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c15_pass :
    ∀ e ∈ certRowsW_18_45_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c15 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 70), (18, 16, 11, 63), (18, 16, 12, 53), (18, 16, 13, 38), (18, 16, 14, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c16_pass :
    ∀ e ∈ certRowsW_18_45_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c16 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1183), (18, 4, 1, 1183), (18, 4, 2, 1183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c0_pass :
    ∀ e ∈ certRowsW_18_47_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1184), (18, 5, 1, 1184), (18, 5, 2, 1184), (18, 5, 3, 1184), (18, 5, 4, 927)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c1_pass :
    ∀ e ∈ certRowsW_18_47_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1155), (18, 6, 1, 1155), (18, 6, 2, 1155), (18, 6, 3, 1155), (18, 6, 4, 1155),
   (18, 6, 5, 928)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c2_pass :
    ∀ e ∈ certRowsW_18_47_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1101), (18, 7, 1, 1101), (18, 7, 2, 1101), (18, 7, 3, 1101), (18, 7, 4, 1101),
   (18, 7, 5, 1101), (18, 7, 6, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c3_pass :
    ∀ e ∈ certRowsW_18_47_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1027), (18, 8, 1, 1027), (18, 8, 2, 1027), (18, 8, 3, 1027), (18, 8, 4, 1027),
   (18, 8, 5, 1027), (18, 8, 6, 1027), (18, 8, 7, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c4_pass :
    ∀ e ∈ certRowsW_18_47_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 936), (18, 9, 1, 936), (18, 9, 2, 936), (18, 9, 3, 936), (18, 9, 4, 936),
   (18, 9, 5, 936), (18, 9, 6, 936), (18, 9, 7, 936), (18, 9, 8, 771)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c5_pass :
    ∀ e ∈ certRowsW_18_47_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 832), (18, 10, 1, 832), (18, 10, 2, 832), (18, 10, 3, 832), (18, 10, 4, 832),
   (18, 10, 5, 832), (18, 10, 6, 832), (18, 10, 7, 832), (18, 10, 8, 832), (18, 10, 9, 680)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c6_pass :
    ∀ e ∈ certRowsW_18_47_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 718), (18, 11, 1, 718), (18, 11, 2, 718), (18, 11, 3, 718), (18, 11, 4, 718),
   (18, 11, 5, 718), (18, 11, 6, 718), (18, 11, 7, 718), (18, 11, 8, 718), (18, 11, 9, 718),
   (18, 11, 10, 576)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c7_pass :
    ∀ e ∈ certRowsW_18_47_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c7 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 596), (18, 12, 1, 596), (18, 12, 2, 596), (18, 12, 3, 596), (18, 12, 4, 596),
   (18, 12, 5, 596), (18, 12, 6, 596), (18, 12, 7, 596), (18, 12, 8, 596), (18, 12, 9, 596),
   (18, 12, 10, 596), (18, 12, 11, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c8_pass :
    ∀ e ∈ certRowsW_18_47_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c8 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 470), (18, 13, 1, 470), (18, 13, 2, 470), (18, 13, 3, 470), (18, 13, 4, 470),
   (18, 13, 5, 470), (18, 13, 6, 470), (18, 13, 7, 470), (18, 13, 8, 470), (18, 13, 9, 470),
   (18, 13, 10, 470), (18, 13, 11, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c9_pass :
    ∀ e ∈ certRowsW_18_47_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c9 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c10_pass :
    ∀ e ∈ certRowsW_18_47_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c10 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 344), (18, 14, 1, 344), (18, 14, 2, 344), (18, 14, 3, 344), (18, 14, 4, 344),
   (18, 14, 5, 344), (18, 14, 6, 344), (18, 14, 7, 344), (18, 14, 8, 344), (18, 14, 9, 344),
   (18, 14, 10, 344), (18, 14, 11, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c11_pass :
    ∀ e ∈ certRowsW_18_47_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c11 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 344), (18, 14, 13, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c12_pass :
    ∀ e ∈ certRowsW_18_47_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c12 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 222), (18, 15, 1, 222), (18, 15, 2, 222), (18, 15, 3, 222), (18, 15, 4, 222),
   (18, 15, 5, 222), (18, 15, 6, 222), (18, 15, 7, 222), (18, 15, 8, 222), (18, 15, 9, 222),
   (18, 15, 10, 222), (18, 15, 11, 222)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c13_pass :
    ∀ e ∈ certRowsW_18_47_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c13 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 222), (18, 15, 13, 176), (18, 15, 14, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c14_pass :
    ∀ e ∈ certRowsW_18_47_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c14 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 74), (18, 16, 10, 69), (18, 16, 11, 62), (18, 16, 12, 52), (18, 16, 13, 37),
   (18, 16, 14, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c15_pass :
    ∀ e ∈ certRowsW_18_47_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c15 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1180), (18, 4, 1, 1180), (18, 4, 2, 1180)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c0_pass :
    ∀ e ∈ certRowsW_18_49_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1180), (18, 5, 1, 1180), (18, 5, 2, 1180), (18, 5, 3, 1180), (18, 5, 4, 924)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c1_pass :
    ∀ e ∈ certRowsW_18_49_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1151), (18, 6, 1, 1151), (18, 6, 2, 1151), (18, 6, 3, 1151), (18, 6, 4, 1151),
   (18, 6, 5, 924)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c2_pass :
    ∀ e ∈ certRowsW_18_49_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1097), (18, 7, 1, 1097), (18, 7, 2, 1097), (18, 7, 3, 1097), (18, 7, 4, 1097),
   (18, 7, 5, 1097), (18, 7, 6, 895)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c3_pass :
    ∀ e ∈ certRowsW_18_49_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1023), (18, 8, 1, 1023), (18, 8, 2, 1023), (18, 8, 3, 1023), (18, 8, 4, 1023),
   (18, 8, 5, 1023), (18, 8, 6, 1023), (18, 8, 7, 841)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c4_pass :
    ∀ e ∈ certRowsW_18_49_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 932), (18, 9, 1, 932), (18, 9, 2, 932), (18, 9, 3, 932), (18, 9, 4, 932),
   (18, 9, 5, 932), (18, 9, 6, 932), (18, 9, 7, 932), (18, 9, 8, 767)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c5_pass :
    ∀ e ∈ certRowsW_18_49_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 828), (18, 10, 1, 828), (18, 10, 2, 828), (18, 10, 3, 828), (18, 10, 4, 828),
   (18, 10, 5, 828), (18, 10, 6, 828), (18, 10, 7, 828), (18, 10, 8, 828), (18, 10, 9, 676)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c6_pass :
    ∀ e ∈ certRowsW_18_49_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 714), (18, 11, 1, 714), (18, 11, 2, 714), (18, 11, 3, 714), (18, 11, 4, 714),
   (18, 11, 5, 714), (18, 11, 6, 714), (18, 11, 7, 714), (18, 11, 8, 714), (18, 11, 9, 714),
   (18, 11, 10, 572)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c7_pass :
    ∀ e ∈ certRowsW_18_49_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 593), (18, 12, 1, 593), (18, 12, 2, 593), (18, 12, 3, 593), (18, 12, 4, 593),
   (18, 12, 5, 593), (18, 12, 6, 593), (18, 12, 7, 593), (18, 12, 8, 593), (18, 12, 9, 593),
   (18, 12, 10, 593), (18, 12, 11, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c8_pass :
    ∀ e ∈ certRowsW_18_49_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 468), (18, 13, 1, 468), (18, 13, 2, 468), (18, 13, 3, 468), (18, 13, 4, 468),
   (18, 13, 5, 468), (18, 13, 6, 468), (18, 13, 7, 468), (18, 13, 8, 468), (18, 13, 9, 468),
   (18, 13, 10, 468), (18, 13, 11, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c9_pass :
    ∀ e ∈ certRowsW_18_49_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c10_pass :
    ∀ e ∈ certRowsW_18_49_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c10 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 342), (18, 14, 1, 342), (18, 14, 2, 342), (18, 14, 3, 342), (18, 14, 4, 342),
   (18, 14, 5, 342), (18, 14, 6, 342), (18, 14, 7, 342), (18, 14, 8, 342), (18, 14, 9, 342),
   (18, 14, 10, 342), (18, 14, 11, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c11_pass :
    ∀ e ∈ certRowsW_18_49_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c11 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 342), (18, 14, 13, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c12_pass :
    ∀ e ∈ certRowsW_18_49_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c12 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 220), (18, 15, 1, 220), (18, 15, 2, 220), (18, 15, 3, 220), (18, 15, 4, 220),
   (18, 15, 5, 220), (18, 15, 6, 220), (18, 15, 7, 220), (18, 15, 8, 220), (18, 15, 9, 220),
   (18, 15, 10, 220), (18, 15, 11, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c13_pass :
    ∀ e ∈ certRowsW_18_49_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c13 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 220), (18, 15, 13, 174), (18, 15, 14, 86)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c14_pass :
    ∀ e ∈ certRowsW_18_49_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c14 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 73), (18, 16, 11, 60), (18, 16, 12, 50), (18, 16, 13, 35), (18, 16, 14, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c15_pass :
    ∀ e ∈ certRowsW_18_49_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c15 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1179), (18, 4, 1, 1179), (18, 4, 2, 1179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c0_pass :
    ∀ e ∈ certRowsW_18_25_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1178), (18, 5, 1, 1178), (18, 5, 2, 1178), (18, 5, 3, 1178), (18, 5, 4, 923)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c1_pass :
    ∀ e ∈ certRowsW_18_25_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1149), (18, 6, 1, 1149), (18, 6, 2, 1149), (18, 6, 3, 1149), (18, 6, 4, 1149),
   (18, 6, 5, 922)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c2_pass :
    ∀ e ∈ certRowsW_18_25_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1095), (18, 7, 1, 1095), (18, 7, 2, 1095), (18, 7, 3, 1095), (18, 7, 4, 1095),
   (18, 7, 5, 1095), (18, 7, 6, 893)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c3_pass :
    ∀ e ∈ certRowsW_18_25_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1021), (18, 8, 1, 1021), (18, 8, 2, 1021), (18, 8, 3, 1021), (18, 8, 4, 1021),
   (18, 8, 5, 1021), (18, 8, 6, 1021), (18, 8, 7, 839)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c4_pass :
    ∀ e ∈ certRowsW_18_25_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 930), (18, 9, 1, 930), (18, 9, 2, 930), (18, 9, 3, 930), (18, 9, 4, 930),
   (18, 9, 5, 930), (18, 9, 6, 930), (18, 9, 7, 930), (18, 9, 8, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c5_pass :
    ∀ e ∈ certRowsW_18_25_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 826), (18, 10, 1, 826), (18, 10, 2, 826), (18, 10, 3, 826), (18, 10, 4, 826),
   (18, 10, 5, 826), (18, 10, 6, 826), (18, 10, 7, 826), (18, 10, 8, 826), (18, 10, 9, 674)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c6_pass :
    ∀ e ∈ certRowsW_18_25_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 712), (18, 11, 1, 712), (18, 11, 2, 712), (18, 11, 3, 712), (18, 11, 4, 712),
   (18, 11, 5, 712), (18, 11, 6, 712), (18, 11, 7, 712), (18, 11, 8, 712), (18, 11, 9, 712),
   (18, 11, 10, 570)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c7_pass :
    ∀ e ∈ certRowsW_18_25_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 592), (18, 12, 1, 592), (18, 12, 2, 592), (18, 12, 3, 592), (18, 12, 4, 592),
   (18, 12, 5, 592), (18, 12, 6, 592), (18, 12, 7, 592), (18, 12, 8, 592), (18, 12, 9, 592),
   (18, 12, 10, 592), (18, 12, 11, 456)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c8_pass :
    ∀ e ∈ certRowsW_18_25_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 466), (18, 13, 1, 466), (18, 13, 2, 466), (18, 13, 3, 466), (18, 13, 4, 466),
   (18, 13, 5, 466), (18, 13, 6, 466), (18, 13, 7, 466), (18, 13, 8, 466), (18, 13, 9, 466),
   (18, 13, 10, 466), (18, 13, 11, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c9_pass :
    ∀ e ∈ certRowsW_18_25_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c10_pass :
    ∀ e ∈ certRowsW_18_25_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 340), (18, 14, 1, 340), (18, 14, 2, 340), (18, 14, 3, 340), (18, 14, 4, 340),
   (18, 14, 5, 340), (18, 14, 6, 340), (18, 14, 7, 340), (18, 14, 8, 340), (18, 14, 9, 340),
   (18, 14, 10, 340), (18, 14, 11, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c11_pass :
    ∀ e ∈ certRowsW_18_25_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 340), (18, 14, 13, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c12_pass :
    ∀ e ∈ certRowsW_18_25_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 219), (18, 15, 1, 219), (18, 15, 2, 219), (18, 15, 3, 219), (18, 15, 4, 219),
   (18, 15, 5, 219), (18, 15, 6, 219), (18, 15, 7, 219), (18, 15, 8, 219), (18, 15, 9, 219),
   (18, 15, 10, 219), (18, 15, 11, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c13_pass :
    ∀ e ∈ certRowsW_18_25_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c13 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 219), (18, 15, 13, 173), (18, 15, 14, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c14_pass :
    ∀ e ∈ certRowsW_18_25_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c14 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 72), (18, 16, 10, 67), (18, 16, 14, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c15_pass :
    ∀ e ∈ certRowsW_18_25_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c15 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_51_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1178), (18, 4, 1, 1178), (18, 4, 2, 1178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c0_pass :
    ∀ e ∈ certRowsW_18_51_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c0 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1176), (18, 5, 1, 1176), (18, 5, 2, 1176), (18, 5, 3, 1176), (18, 5, 4, 922)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c1_pass :
    ∀ e ∈ certRowsW_18_51_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c1 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1147), (18, 6, 1, 1147), (18, 6, 2, 1147), (18, 6, 3, 1147), (18, 6, 4, 1147),
   (18, 6, 5, 920)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c2_pass :
    ∀ e ∈ certRowsW_18_51_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c2 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1093), (18, 7, 1, 1093), (18, 7, 2, 1093), (18, 7, 3, 1093), (18, 7, 4, 1093),
   (18, 7, 5, 1093), (18, 7, 6, 891)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c3_pass :
    ∀ e ∈ certRowsW_18_51_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c3 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1019), (18, 8, 1, 1019), (18, 8, 2, 1019), (18, 8, 3, 1019), (18, 8, 4, 1019),
   (18, 8, 5, 1019), (18, 8, 6, 1019), (18, 8, 7, 837)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c4_pass :
    ∀ e ∈ certRowsW_18_51_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c4 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 928), (18, 9, 1, 928), (18, 9, 2, 928), (18, 9, 3, 928), (18, 9, 4, 928),
   (18, 9, 5, 928), (18, 9, 6, 928), (18, 9, 7, 928), (18, 9, 8, 763)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c5_pass :
    ∀ e ∈ certRowsW_18_51_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c5 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 824), (18, 10, 1, 824), (18, 10, 2, 824), (18, 10, 3, 824), (18, 10, 4, 824),
   (18, 10, 5, 824), (18, 10, 6, 824), (18, 10, 7, 824), (18, 10, 8, 824), (18, 10, 9, 672)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c6_pass :
    ∀ e ∈ certRowsW_18_51_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c6 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 711), (18, 11, 1, 711), (18, 11, 2, 711), (18, 11, 3, 711), (18, 11, 4, 711),
   (18, 11, 5, 711), (18, 11, 6, 711), (18, 11, 7, 711), (18, 11, 8, 711), (18, 11, 9, 711),
   (18, 11, 10, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c7_pass :
    ∀ e ∈ certRowsW_18_51_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c7 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 590), (18, 12, 1, 590), (18, 12, 2, 590), (18, 12, 3, 590), (18, 12, 4, 590),
   (18, 12, 5, 590), (18, 12, 6, 590), (18, 12, 7, 590), (18, 12, 8, 590), (18, 12, 9, 590),
   (18, 12, 10, 590), (18, 12, 11, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c8_pass :
    ∀ e ∈ certRowsW_18_51_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c8 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 465), (18, 13, 1, 465), (18, 13, 2, 465), (18, 13, 3, 465), (18, 13, 4, 465),
   (18, 13, 5, 465), (18, 13, 6, 465), (18, 13, 7, 465), (18, 13, 8, 465), (18, 13, 9, 465),
   (18, 13, 10, 465), (18, 13, 11, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c9_pass :
    ∀ e ∈ certRowsW_18_51_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c9 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c10_pass :
    ∀ e ∈ certRowsW_18_51_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c10 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 339), (18, 14, 1, 339), (18, 14, 2, 339), (18, 14, 3, 339), (18, 14, 4, 339),
   (18, 14, 5, 339), (18, 14, 6, 339), (18, 14, 7, 339), (18, 14, 8, 339), (18, 14, 9, 339),
   (18, 14, 10, 339), (18, 14, 11, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c11_pass :
    ∀ e ∈ certRowsW_18_51_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c11 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 339), (18, 14, 13, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c12_pass :
    ∀ e ∈ certRowsW_18_51_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c12 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 218), (18, 15, 1, 218), (18, 15, 2, 218), (18, 15, 3, 218), (18, 15, 4, 218),
   (18, 15, 5, 218), (18, 15, 6, 218), (18, 15, 7, 218), (18, 15, 8, 218), (18, 15, 9, 218),
   (18, 15, 10, 218), (18, 15, 11, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c13_pass :
    ∀ e ∈ certRowsW_18_51_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c13 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 218), (18, 15, 13, 172), (18, 15, 14, 83)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c14_pass :
    ∀ e ∈ certRowsW_18_51_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c14 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_51_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 66), (18, 16, 11, 59), (18, 16, 12, 49), (18, 16, 13, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_51_16_c15_pass :
    ∀ e ∈ certRowsW_18_51_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_51_16_c15 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_18_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1174), (18, 5, 1, 1174), (18, 5, 2, 1174), (18, 5, 3, 1174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c0_pass :
    ∀ e ∈ certRowsW_18_13_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1145), (18, 6, 1, 1145), (18, 6, 2, 1145), (18, 6, 3, 1145), (18, 6, 4, 1145),
   (18, 6, 5, 918)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c1_pass :
    ∀ e ∈ certRowsW_18_13_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1091), (18, 7, 1, 1091), (18, 7, 2, 1091), (18, 7, 3, 1091), (18, 7, 4, 1091),
   (18, 7, 5, 1091), (18, 7, 6, 889)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c2_pass :
    ∀ e ∈ certRowsW_18_13_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1017), (18, 8, 1, 1017), (18, 8, 2, 1017), (18, 8, 3, 1017), (18, 8, 4, 1017),
   (18, 8, 5, 1017), (18, 8, 6, 1017), (18, 8, 7, 835)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c3_pass :
    ∀ e ∈ certRowsW_18_13_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 926), (18, 9, 1, 926), (18, 9, 2, 926), (18, 9, 3, 926), (18, 9, 4, 926),
   (18, 9, 5, 926), (18, 9, 6, 926), (18, 9, 7, 926), (18, 9, 8, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c4_pass :
    ∀ e ∈ certRowsW_18_13_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 823), (18, 10, 1, 823), (18, 10, 2, 823), (18, 10, 3, 823), (18, 10, 4, 823),
   (18, 10, 5, 823), (18, 10, 6, 823), (18, 10, 7, 823), (18, 10, 8, 823), (18, 10, 9, 670)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c5_pass :
    ∀ e ∈ certRowsW_18_13_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 709), (18, 11, 1, 709), (18, 11, 2, 709), (18, 11, 3, 709), (18, 11, 4, 709),
   (18, 11, 5, 709), (18, 11, 6, 709), (18, 11, 7, 709), (18, 11, 8, 709), (18, 11, 9, 709),
   (18, 11, 10, 567)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c6_pass :
    ∀ e ∈ certRowsW_18_13_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 589), (18, 12, 1, 589), (18, 12, 2, 589), (18, 12, 3, 589), (18, 12, 4, 589),
   (18, 12, 5, 589), (18, 12, 6, 589), (18, 12, 7, 589), (18, 12, 8, 589), (18, 12, 9, 589),
   (18, 12, 10, 589), (18, 12, 11, 453)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c7_pass :
    ∀ e ∈ certRowsW_18_13_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 464), (18, 13, 1, 464), (18, 13, 2, 464), (18, 13, 3, 464), (18, 13, 4, 464),
   (18, 13, 5, 464), (18, 13, 6, 464), (18, 13, 7, 464), (18, 13, 8, 464), (18, 13, 9, 464),
   (18, 13, 10, 464), (18, 13, 11, 464)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c8_pass :
    ∀ e ∈ certRowsW_18_13_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c9_pass :
    ∀ e ∈ certRowsW_18_13_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 338), (18, 14, 1, 338), (18, 14, 2, 338), (18, 14, 3, 338), (18, 14, 4, 338),
   (18, 14, 5, 338), (18, 14, 6, 338), (18, 14, 7, 338), (18, 14, 8, 338), (18, 14, 9, 338),
   (18, 14, 10, 338), (18, 14, 11, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c10_pass :
    ∀ e ∈ certRowsW_18_13_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 338), (18, 14, 13, 208)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c11_pass :
    ∀ e ∈ certRowsW_18_13_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 217), (18, 15, 1, 217), (18, 15, 2, 217), (18, 15, 3, 217), (18, 15, 4, 217),
   (18, 15, 5, 217), (18, 15, 6, 217), (18, 15, 7, 217), (18, 15, 8, 217), (18, 15, 9, 217),
   (18, 15, 10, 217), (18, 15, 11, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c12_pass :
    ∀ e ∈ certRowsW_18_13_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 217), (18, 15, 13, 171), (18, 15, 14, 82)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c13_pass :
    ∀ e ∈ certRowsW_18_13_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c13 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 71), (18, 16, 11, 58), (18, 16, 12, 48), (18, 16, 13, 33), (18, 16, 14, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c14_pass :
    ∀ e ∈ certRowsW_18_13_4_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c14 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_53_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1177), (18, 4, 1, 1177), (18, 4, 2, 1177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c0_pass :
    ∀ e ∈ certRowsW_18_53_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c0 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1172), (18, 5, 1, 1172), (18, 5, 2, 1172), (18, 5, 3, 1172), (18, 5, 4, 921)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c1_pass :
    ∀ e ∈ certRowsW_18_53_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c1 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1143), (18, 6, 1, 1143), (18, 6, 2, 1143), (18, 6, 3, 1143), (18, 6, 4, 1143),
   (18, 6, 5, 916)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c2_pass :
    ∀ e ∈ certRowsW_18_53_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c2 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1089), (18, 7, 1, 1089), (18, 7, 2, 1089), (18, 7, 3, 1089), (18, 7, 4, 1089),
   (18, 7, 5, 1089), (18, 7, 6, 887)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c3_pass :
    ∀ e ∈ certRowsW_18_53_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c3 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1015), (18, 8, 1, 1015), (18, 8, 2, 1015), (18, 8, 3, 1015), (18, 8, 4, 1015),
   (18, 8, 5, 1015), (18, 8, 6, 1015), (18, 8, 7, 833)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c4_pass :
    ∀ e ∈ certRowsW_18_53_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c4 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 924), (18, 9, 1, 924), (18, 9, 2, 924), (18, 9, 3, 924), (18, 9, 4, 924),
   (18, 9, 5, 924), (18, 9, 6, 924), (18, 9, 7, 924), (18, 9, 8, 759)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c5_pass :
    ∀ e ∈ certRowsW_18_53_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c5 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 821), (18, 10, 1, 821), (18, 10, 2, 821), (18, 10, 3, 821), (18, 10, 4, 821),
   (18, 10, 5, 821), (18, 10, 6, 821), (18, 10, 7, 821), (18, 10, 8, 821), (18, 10, 9, 668)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c6_pass :
    ∀ e ∈ certRowsW_18_53_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c6 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 708), (18, 11, 1, 708), (18, 11, 2, 708), (18, 11, 3, 708), (18, 11, 4, 708),
   (18, 11, 5, 708), (18, 11, 6, 708), (18, 11, 7, 708), (18, 11, 8, 708), (18, 11, 9, 708),
   (18, 11, 10, 565)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c7_pass :
    ∀ e ∈ certRowsW_18_53_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c7 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 587), (18, 12, 1, 587), (18, 12, 2, 587), (18, 12, 3, 587), (18, 12, 4, 587),
   (18, 12, 5, 587), (18, 12, 6, 587), (18, 12, 7, 587), (18, 12, 8, 587), (18, 12, 9, 587),
   (18, 12, 10, 587), (18, 12, 11, 452)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c8_pass :
    ∀ e ∈ certRowsW_18_53_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c8 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 462), (18, 13, 1, 462), (18, 13, 2, 462), (18, 13, 3, 462), (18, 13, 4, 462),
   (18, 13, 5, 462), (18, 13, 6, 462), (18, 13, 7, 462), (18, 13, 8, 462), (18, 13, 9, 462),
   (18, 13, 10, 462), (18, 13, 11, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c9_pass :
    ∀ e ∈ certRowsW_18_53_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c9 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 331)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c10_pass :
    ∀ e ∈ certRowsW_18_53_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c10 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 337), (18, 14, 1, 337), (18, 14, 2, 337), (18, 14, 3, 337), (18, 14, 4, 337),
   (18, 14, 5, 337), (18, 14, 6, 337), (18, 14, 7, 337), (18, 14, 8, 337), (18, 14, 9, 337),
   (18, 14, 10, 337), (18, 14, 11, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c11_pass :
    ∀ e ∈ certRowsW_18_53_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c11 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 337), (18, 14, 13, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c12_pass :
    ∀ e ∈ certRowsW_18_53_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c12 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 14, 81)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c13_pass :
    ∀ e ∈ certRowsW_18_53_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c13 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 70), (18, 16, 10, 65), (18, 16, 14, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c14_pass :
    ∀ e ∈ certRowsW_18_53_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c14 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1170), (18, 5, 1, 1170), (18, 5, 2, 1170), (18, 5, 3, 1170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c0_pass :
    ∀ e ∈ certRowsW_18_27_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1141), (18, 6, 1, 1141), (18, 6, 2, 1141), (18, 6, 3, 1141), (18, 6, 4, 1141),
   (18, 6, 5, 914)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c1_pass :
    ∀ e ∈ certRowsW_18_27_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1087), (18, 7, 1, 1087), (18, 7, 2, 1087), (18, 7, 3, 1087), (18, 7, 4, 1087),
   (18, 7, 5, 1087), (18, 7, 6, 885)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c2_pass :
    ∀ e ∈ certRowsW_18_27_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1013), (18, 8, 1, 1013), (18, 8, 2, 1013), (18, 8, 3, 1013), (18, 8, 4, 1013),
   (18, 8, 5, 1013), (18, 8, 6, 1013), (18, 8, 7, 831)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c3_pass :
    ∀ e ∈ certRowsW_18_27_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 923), (18, 9, 1, 923), (18, 9, 2, 923), (18, 9, 3, 923), (18, 9, 4, 923),
   (18, 9, 5, 923), (18, 9, 6, 923), (18, 9, 7, 923), (18, 9, 8, 757)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c4_pass :
    ∀ e ∈ certRowsW_18_27_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 819), (18, 10, 1, 819), (18, 10, 2, 819), (18, 10, 3, 819), (18, 10, 4, 819),
   (18, 10, 5, 819), (18, 10, 6, 819), (18, 10, 7, 819), (18, 10, 8, 819), (18, 10, 9, 667)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c5_pass :
    ∀ e ∈ certRowsW_18_27_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 706), (18, 11, 1, 706), (18, 11, 2, 706), (18, 11, 3, 706), (18, 11, 4, 706),
   (18, 11, 5, 706), (18, 11, 6, 706), (18, 11, 7, 706), (18, 11, 8, 706), (18, 11, 9, 706),
   (18, 11, 10, 563)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c6_pass :
    ∀ e ∈ certRowsW_18_27_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 586), (18, 12, 1, 586), (18, 12, 2, 586), (18, 12, 3, 586), (18, 12, 4, 586),
   (18, 12, 5, 586), (18, 12, 6, 586), (18, 12, 7, 586), (18, 12, 8, 586), (18, 12, 9, 586),
   (18, 12, 10, 586), (18, 12, 11, 450)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c7_pass :
    ∀ e ∈ certRowsW_18_27_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 461), (18, 13, 1, 461), (18, 13, 2, 461), (18, 13, 3, 461), (18, 13, 4, 461),
   (18, 13, 5, 461), (18, 13, 6, 461), (18, 13, 7, 461), (18, 13, 8, 461), (18, 13, 9, 461),
   (18, 13, 10, 461), (18, 13, 11, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c8_pass :
    ∀ e ∈ certRowsW_18_27_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c9_pass :
    ∀ e ∈ certRowsW_18_27_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 336), (18, 14, 1, 336), (18, 14, 2, 336), (18, 14, 3, 336), (18, 14, 4, 336),
   (18, 14, 5, 336), (18, 14, 6, 336), (18, 14, 7, 336), (18, 14, 8, 336), (18, 14, 9, 336),
   (18, 14, 10, 336), (18, 14, 11, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c10_pass :
    ∀ e ∈ certRowsW_18_27_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 336), (18, 14, 13, 205)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c11_pass :
    ∀ e ∈ certRowsW_18_27_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 216), (18, 15, 1, 216), (18, 15, 2, 216), (18, 15, 3, 216), (18, 15, 4, 216),
   (18, 15, 5, 216), (18, 15, 6, 216), (18, 15, 7, 216), (18, 15, 8, 216), (18, 15, 9, 216),
   (18, 15, 10, 216), (18, 15, 11, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c12_pass :
    ∀ e ∈ certRowsW_18_27_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 216), (18, 15, 13, 170), (18, 15, 14, 80)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c13_pass :
    ∀ e ∈ certRowsW_18_27_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 8, 74), (18, 16, 10, 64), (18, 16, 11, 57), (18, 16, 12, 47), (18, 16, 13, 32),
   (18, 16, 14, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c14_pass :
    ∀ e ∈ certRowsW_18_27_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_55_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1176), (18, 4, 1, 1176), (18, 4, 2, 1176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c0_pass :
    ∀ e ∈ certRowsW_18_55_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c0 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1168), (18, 5, 1, 1168), (18, 5, 2, 1168), (18, 5, 3, 1168), (18, 5, 4, 920)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c1_pass :
    ∀ e ∈ certRowsW_18_55_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c1 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1140), (18, 6, 1, 1140), (18, 6, 2, 1140), (18, 6, 3, 1140), (18, 6, 4, 1140),
   (18, 6, 5, 912)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c2_pass :
    ∀ e ∈ certRowsW_18_55_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c2 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1086), (18, 7, 1, 1086), (18, 7, 2, 1086), (18, 7, 3, 1086), (18, 7, 4, 1086),
   (18, 7, 5, 1086), (18, 7, 6, 884)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c3_pass :
    ∀ e ∈ certRowsW_18_55_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c3 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1011), (18, 8, 1, 1011), (18, 8, 2, 1011), (18, 8, 3, 1011), (18, 8, 4, 1011),
   (18, 8, 5, 1011), (18, 8, 6, 1011), (18, 8, 7, 830)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c4_pass :
    ∀ e ∈ certRowsW_18_55_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c4 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 921), (18, 9, 1, 921), (18, 9, 2, 921), (18, 9, 3, 921), (18, 9, 4, 921),
   (18, 9, 5, 921), (18, 9, 6, 921), (18, 9, 7, 921), (18, 9, 8, 755)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c5_pass :
    ∀ e ∈ certRowsW_18_55_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c5 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 818), (18, 10, 1, 818), (18, 10, 2, 818), (18, 10, 3, 818), (18, 10, 4, 818),
   (18, 10, 5, 818), (18, 10, 6, 818), (18, 10, 7, 818), (18, 10, 8, 818), (18, 10, 9, 665)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c6_pass :
    ∀ e ∈ certRowsW_18_55_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c6 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 705), (18, 11, 1, 705), (18, 11, 2, 705), (18, 11, 3, 705), (18, 11, 4, 705),
   (18, 11, 5, 705), (18, 11, 6, 705), (18, 11, 7, 705), (18, 11, 8, 705), (18, 11, 9, 705),
   (18, 11, 10, 562)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c7_pass :
    ∀ e ∈ certRowsW_18_55_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c7 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 584), (18, 12, 1, 584), (18, 12, 2, 584), (18, 12, 3, 584), (18, 12, 4, 584),
   (18, 12, 5, 584), (18, 12, 6, 584), (18, 12, 7, 584), (18, 12, 8, 584), (18, 12, 9, 584),
   (18, 12, 10, 584), (18, 12, 11, 449)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c8_pass :
    ∀ e ∈ certRowsW_18_55_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c8 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 460), (18, 13, 1, 460), (18, 13, 2, 460), (18, 13, 3, 460), (18, 13, 4, 460),
   (18, 13, 5, 460), (18, 13, 6, 460), (18, 13, 7, 460), (18, 13, 8, 460), (18, 13, 9, 460),
   (18, 13, 10, 460), (18, 13, 11, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c9_pass :
    ∀ e ∈ certRowsW_18_55_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c9 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 328)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c10_pass :
    ∀ e ∈ certRowsW_18_55_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c10 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 335), (18, 14, 1, 335), (18, 14, 2, 335), (18, 14, 3, 335), (18, 14, 4, 335),
   (18, 14, 5, 335), (18, 14, 6, 335), (18, 14, 7, 335), (18, 14, 8, 335), (18, 14, 9, 335),
   (18, 14, 10, 335), (18, 14, 11, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c11_pass :
    ∀ e ∈ certRowsW_18_55_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c11 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 335), (18, 14, 13, 204)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c12_pass :
    ∀ e ∈ certRowsW_18_55_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c12 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 215), (18, 15, 1, 215), (18, 15, 2, 215), (18, 15, 3, 215), (18, 15, 4, 215),
   (18, 15, 5, 215), (18, 15, 6, 215), (18, 15, 7, 215), (18, 15, 8, 215), (18, 15, 9, 215),
   (18, 15, 10, 215), (18, 15, 11, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c13_pass :
    ∀ e ∈ certRowsW_18_55_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c13 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 215), (18, 15, 13, 169), (18, 15, 14, 79)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c14_pass :
    ∀ e ∈ certRowsW_18_55_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c14 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_55_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 8, 73), (18, 16, 9, 69), (18, 16, 10, 63), (18, 16, 11, 56), (18, 16, 12, 46),
   (18, 16, 13, 31), (18, 16, 14, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_55_16_c15_pass :
    ∀ e ∈ certRowsW_18_55_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_55_16_c15 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1175), (18, 4, 1, 1175), (18, 4, 2, 1175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c0_pass :
    ∀ e ∈ certRowsW_18_57_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c0 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1165), (18, 5, 1, 1165), (18, 5, 2, 1165), (18, 5, 3, 1165), (18, 5, 4, 919)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c1_pass :
    ∀ e ∈ certRowsW_18_57_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c1 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1136), (18, 6, 1, 1136), (18, 6, 2, 1136), (18, 6, 3, 1136), (18, 6, 4, 1136),
   (18, 6, 5, 909)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c2_pass :
    ∀ e ∈ certRowsW_18_57_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c2 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1082), (18, 7, 1, 1082), (18, 7, 2, 1082), (18, 7, 3, 1082), (18, 7, 4, 1082),
   (18, 7, 5, 1082), (18, 7, 6, 880)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c3_pass :
    ∀ e ∈ certRowsW_18_57_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c3 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1008), (18, 8, 1, 1008), (18, 8, 2, 1008), (18, 8, 3, 1008), (18, 8, 4, 1008),
   (18, 8, 5, 1008), (18, 8, 6, 1008), (18, 8, 7, 826)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c4_pass :
    ∀ e ∈ certRowsW_18_57_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c4 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 918), (18, 9, 1, 918), (18, 9, 2, 918), (18, 9, 3, 918), (18, 9, 4, 918),
   (18, 9, 5, 918), (18, 9, 6, 918), (18, 9, 7, 918), (18, 9, 8, 752)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c5_pass :
    ∀ e ∈ certRowsW_18_57_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c5 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 815), (18, 10, 1, 815), (18, 10, 2, 815), (18, 10, 3, 815), (18, 10, 4, 815),
   (18, 10, 5, 815), (18, 10, 6, 815), (18, 10, 7, 815), (18, 10, 8, 815), (18, 10, 9, 662)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c6_pass :
    ∀ e ∈ certRowsW_18_57_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c6 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 702), (18, 11, 1, 702), (18, 11, 2, 702), (18, 11, 3, 702), (18, 11, 4, 702),
   (18, 11, 5, 702), (18, 11, 6, 702), (18, 11, 7, 702), (18, 11, 8, 702), (18, 11, 9, 702),
   (18, 11, 10, 559)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c7_pass :
    ∀ e ∈ certRowsW_18_57_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c7 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 582), (18, 12, 1, 582), (18, 12, 2, 582), (18, 12, 3, 582), (18, 12, 4, 582),
   (18, 12, 5, 582), (18, 12, 6, 582), (18, 12, 7, 582), (18, 12, 8, 582), (18, 12, 9, 582),
   (18, 12, 10, 582), (18, 12, 11, 446)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c8_pass :
    ∀ e ∈ certRowsW_18_57_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c8 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 458), (18, 13, 1, 458), (18, 13, 2, 458), (18, 13, 3, 458), (18, 13, 4, 458),
   (18, 13, 5, 458), (18, 13, 6, 458), (18, 13, 7, 458), (18, 13, 8, 458), (18, 13, 9, 458),
   (18, 13, 10, 458), (18, 13, 11, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c9_pass :
    ∀ e ∈ certRowsW_18_57_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c9 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c10_pass :
    ∀ e ∈ certRowsW_18_57_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c10 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 333), (18, 14, 1, 333), (18, 14, 2, 333), (18, 14, 3, 333), (18, 14, 4, 333),
   (18, 14, 5, 333), (18, 14, 6, 333), (18, 14, 7, 333), (18, 14, 8, 333), (18, 14, 9, 333),
   (18, 14, 10, 333), (18, 14, 11, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c11_pass :
    ∀ e ∈ certRowsW_18_57_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c11 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 333), (18, 14, 13, 202)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c12_pass :
    ∀ e ∈ certRowsW_18_57_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c12 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 213), (18, 15, 1, 213), (18, 15, 2, 213), (18, 15, 3, 213), (18, 15, 4, 213),
   (18, 15, 5, 213), (18, 15, 6, 213), (18, 15, 7, 213), (18, 15, 8, 213), (18, 15, 9, 213),
   (18, 15, 10, 213), (18, 15, 11, 213)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c13_pass :
    ∀ e ∈ certRowsW_18_57_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c13 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 213), (18, 15, 13, 167), (18, 15, 14, 77)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c14_pass :
    ∀ e ∈ certRowsW_18_57_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c14 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_57_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 8, 72), (18, 16, 9, 68), (18, 16, 10, 62), (18, 16, 11, 55), (18, 16, 12, 45),
   (18, 16, 13, 30), (18, 16, 14, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_57_16_c15_pass :
    ∀ e ∈ certRowsW_18_57_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_57_16_c15 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_18_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1161), (18, 5, 1, 1161), (18, 5, 2, 1161), (18, 5, 3, 1161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c0_pass :
    ∀ e ∈ certRowsW_18_15_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1131), (18, 6, 1, 1131), (18, 6, 2, 1131), (18, 6, 3, 1131), (18, 6, 4, 1131),
   (18, 6, 5, 905)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c1_pass :
    ∀ e ∈ certRowsW_18_15_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1077), (18, 7, 1, 1077), (18, 7, 2, 1077), (18, 7, 3, 1077), (18, 7, 4, 1077),
   (18, 7, 5, 1077), (18, 7, 6, 875)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c2_pass :
    ∀ e ∈ certRowsW_18_15_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1003), (18, 8, 1, 1003), (18, 8, 2, 1003), (18, 8, 3, 1003), (18, 8, 4, 1003),
   (18, 8, 5, 1003), (18, 8, 6, 1003), (18, 8, 7, 821)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c3_pass :
    ∀ e ∈ certRowsW_18_15_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 913), (18, 9, 1, 913), (18, 9, 2, 913), (18, 9, 3, 913), (18, 9, 4, 913),
   (18, 9, 5, 913), (18, 9, 6, 913), (18, 9, 7, 913), (18, 9, 8, 747)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c4_pass :
    ∀ e ∈ certRowsW_18_15_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 810), (18, 10, 1, 810), (18, 10, 2, 810), (18, 10, 3, 810), (18, 10, 4, 810),
   (18, 10, 5, 810), (18, 10, 6, 810), (18, 10, 7, 810), (18, 10, 8, 810), (18, 10, 9, 657)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c5_pass :
    ∀ e ∈ certRowsW_18_15_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 698), (18, 11, 1, 698), (18, 11, 2, 698), (18, 11, 3, 698), (18, 11, 4, 698),
   (18, 11, 5, 698), (18, 11, 6, 698), (18, 11, 7, 698), (18, 11, 8, 698), (18, 11, 9, 698),
   (18, 11, 10, 554)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c6_pass :
    ∀ e ∈ certRowsW_18_15_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 578), (18, 12, 1, 578), (18, 12, 2, 578), (18, 12, 3, 578), (18, 12, 4, 578),
   (18, 12, 5, 578), (18, 12, 6, 578), (18, 12, 7, 578), (18, 12, 8, 578), (18, 12, 9, 578),
   (18, 12, 10, 578), (18, 12, 11, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c7_pass :
    ∀ e ∈ certRowsW_18_15_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 455), (18, 13, 1, 455), (18, 13, 2, 455), (18, 13, 3, 455), (18, 13, 4, 455),
   (18, 13, 5, 455), (18, 13, 6, 455), (18, 13, 7, 455), (18, 13, 8, 455), (18, 13, 9, 455),
   (18, 13, 10, 455), (18, 13, 11, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c8_pass :
    ∀ e ∈ certRowsW_18_15_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 322)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c9_pass :
    ∀ e ∈ certRowsW_18_15_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 331), (18, 14, 1, 331), (18, 14, 2, 331), (18, 14, 3, 331), (18, 14, 4, 331),
   (18, 14, 5, 331), (18, 14, 6, 331), (18, 14, 7, 331), (18, 14, 8, 331), (18, 14, 9, 331),
   (18, 14, 10, 331), (18, 14, 11, 331)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c10_pass :
    ∀ e ∈ certRowsW_18_15_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 331), (18, 14, 13, 199)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c11_pass :
    ∀ e ∈ certRowsW_18_15_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 165), (18, 15, 14, 75)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c12_pass :
    ∀ e ∈ certRowsW_18_15_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 8, 71), (18, 16, 10, 61), (18, 16, 13, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c13_pass :
    ∀ e ∈ certRowsW_18_15_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c13 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_61_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1160), (18, 5, 1, 1160), (18, 5, 2, 1160), (18, 5, 3, 1160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c0_pass :
    ∀ e ∈ certRowsW_18_61_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c0 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1129), (18, 6, 1, 1129), (18, 6, 2, 1129), (18, 6, 3, 1129), (18, 6, 4, 1129),
   (18, 6, 5, 904)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c1_pass :
    ∀ e ∈ certRowsW_18_61_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c1 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1075), (18, 7, 1, 1075), (18, 7, 2, 1075), (18, 7, 3, 1075), (18, 7, 4, 1075),
   (18, 7, 5, 1075), (18, 7, 6, 873)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c2_pass :
    ∀ e ∈ certRowsW_18_61_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c2 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1001), (18, 8, 1, 1001), (18, 8, 2, 1001), (18, 8, 3, 1001), (18, 8, 4, 1001),
   (18, 8, 5, 1001), (18, 8, 6, 1001), (18, 8, 7, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c3_pass :
    ∀ e ∈ certRowsW_18_61_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c3 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 911), (18, 9, 1, 911), (18, 9, 2, 911), (18, 9, 3, 911), (18, 9, 4, 911),
   (18, 9, 5, 911), (18, 9, 6, 911), (18, 9, 7, 911), (18, 9, 8, 745)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c4_pass :
    ∀ e ∈ certRowsW_18_61_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c4 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 809), (18, 10, 1, 809), (18, 10, 2, 809), (18, 10, 3, 809), (18, 10, 4, 809),
   (18, 10, 5, 809), (18, 10, 6, 809), (18, 10, 7, 809), (18, 10, 8, 809), (18, 10, 9, 655)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c5_pass :
    ∀ e ∈ certRowsW_18_61_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c5 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 696), (18, 11, 1, 696), (18, 11, 2, 696), (18, 11, 3, 696), (18, 11, 4, 696),
   (18, 11, 5, 696), (18, 11, 6, 696), (18, 11, 7, 696), (18, 11, 8, 696), (18, 11, 9, 696),
   (18, 11, 10, 553)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c6_pass :
    ∀ e ∈ certRowsW_18_61_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c6 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 577), (18, 12, 1, 577), (18, 12, 2, 577), (18, 12, 3, 577), (18, 12, 4, 577),
   (18, 12, 5, 577), (18, 12, 6, 577), (18, 12, 7, 577), (18, 12, 8, 577), (18, 12, 9, 577),
   (18, 12, 10, 577), (18, 12, 11, 440)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c7_pass :
    ∀ e ∈ certRowsW_18_61_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c7 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 453), (18, 13, 1, 453), (18, 13, 2, 453), (18, 13, 3, 453), (18, 13, 4, 453),
   (18, 13, 5, 453), (18, 13, 6, 453), (18, 13, 7, 453), (18, 13, 8, 453), (18, 13, 9, 453),
   (18, 13, 10, 453), (18, 13, 11, 453)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c8_pass :
    ∀ e ∈ certRowsW_18_61_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c8 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 321)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c9_pass :
    ∀ e ∈ certRowsW_18_61_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c9 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 330), (18, 14, 1, 330), (18, 14, 2, 330), (18, 14, 3, 330), (18, 14, 4, 330),
   (18, 14, 5, 330), (18, 14, 6, 330), (18, 14, 7, 330), (18, 14, 8, 330), (18, 14, 9, 330),
   (18, 14, 10, 330), (18, 14, 11, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c10_pass :
    ∀ e ∈ certRowsW_18_61_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c10 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 330), (18, 14, 13, 197)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c11_pass :
    ∀ e ∈ certRowsW_18_61_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c11 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 211), (18, 15, 1, 211), (18, 15, 2, 211), (18, 15, 3, 211), (18, 15, 4, 211),
   (18, 15, 5, 211), (18, 15, 6, 211), (18, 15, 7, 211), (18, 15, 8, 211), (18, 15, 9, 211),
   (18, 15, 10, 211), (18, 15, 11, 211)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c12_pass :
    ∀ e ∈ certRowsW_18_61_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c12 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 211), (18, 15, 13, 164), (18, 15, 14, 74)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c13_pass :
    ∀ e ∈ certRowsW_18_61_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c13 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_61_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 7, 74), (18, 16, 9, 66), (18, 16, 11, 53), (18, 16, 12, 43), (18, 16, 14, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_61_16_c14_pass :
    ∀ e ∈ certRowsW_18_61_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_61_16_c14 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1159), (18, 5, 1, 1159), (18, 5, 2, 1159), (18, 5, 3, 1159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c0_pass :
    ∀ e ∈ certRowsW_18_31_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1127), (18, 6, 1, 1127), (18, 6, 2, 1127), (18, 6, 3, 1127), (18, 6, 4, 1127),
   (18, 6, 5, 903)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c1_pass :
    ∀ e ∈ certRowsW_18_31_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1074), (18, 7, 1, 1074), (18, 7, 2, 1074), (18, 7, 3, 1074), (18, 7, 4, 1074),
   (18, 7, 5, 1074), (18, 7, 6, 871)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c2_pass :
    ∀ e ∈ certRowsW_18_31_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 1000), (18, 8, 1, 1000), (18, 8, 2, 1000), (18, 8, 3, 1000), (18, 8, 4, 1000),
   (18, 8, 5, 1000), (18, 8, 6, 1000), (18, 8, 7, 818)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c3_pass :
    ∀ e ∈ certRowsW_18_31_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 910), (18, 9, 1, 910), (18, 9, 2, 910), (18, 9, 3, 910), (18, 9, 4, 910),
   (18, 9, 5, 910), (18, 9, 6, 910), (18, 9, 7, 910), (18, 9, 8, 744)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c4_pass :
    ∀ e ∈ certRowsW_18_31_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 807), (18, 10, 1, 807), (18, 10, 2, 807), (18, 10, 3, 807), (18, 10, 4, 807),
   (18, 10, 5, 807), (18, 10, 6, 807), (18, 10, 7, 807), (18, 10, 8, 807), (18, 10, 9, 654)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c5_pass :
    ∀ e ∈ certRowsW_18_31_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 695), (18, 11, 1, 695), (18, 11, 2, 695), (18, 11, 3, 695), (18, 11, 4, 695),
   (18, 11, 5, 695), (18, 11, 6, 695), (18, 11, 7, 695), (18, 11, 8, 695), (18, 11, 9, 695),
   (18, 11, 10, 551)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c6_pass :
    ∀ e ∈ certRowsW_18_31_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 576), (18, 12, 1, 576), (18, 12, 2, 576), (18, 12, 3, 576), (18, 12, 4, 576),
   (18, 12, 5, 576), (18, 12, 6, 576), (18, 12, 7, 576), (18, 12, 8, 576), (18, 12, 9, 576),
   (18, 12, 10, 576), (18, 12, 11, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c7_pass :
    ∀ e ∈ certRowsW_18_31_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 452), (18, 13, 1, 452), (18, 13, 2, 452), (18, 13, 3, 452), (18, 13, 4, 452),
   (18, 13, 5, 452), (18, 13, 6, 452), (18, 13, 7, 452), (18, 13, 8, 452), (18, 13, 9, 452),
   (18, 13, 10, 452), (18, 13, 11, 452)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c8_pass :
    ∀ e ∈ certRowsW_18_31_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 320)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c9_pass :
    ∀ e ∈ certRowsW_18_31_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 329), (18, 14, 1, 329), (18, 14, 2, 329), (18, 14, 3, 329), (18, 14, 4, 329),
   (18, 14, 5, 329), (18, 14, 6, 329), (18, 14, 7, 329), (18, 14, 8, 329), (18, 14, 9, 329),
   (18, 14, 10, 329), (18, 14, 11, 329)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c10_pass :
    ∀ e ∈ certRowsW_18_31_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 329), (18, 14, 13, 196)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c11_pass :
    ∀ e ∈ certRowsW_18_31_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 210), (18, 15, 1, 210), (18, 15, 2, 210), (18, 15, 3, 210), (18, 15, 4, 210),
   (18, 15, 5, 210), (18, 15, 6, 210), (18, 15, 7, 210), (18, 15, 8, 210), (18, 15, 9, 210),
   (18, 15, 10, 210), (18, 15, 11, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c12_pass :
    ∀ e ∈ certRowsW_18_31_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 210), (18, 15, 14, 73)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c13_pass :
    ∀ e ∈ certRowsW_18_31_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 8, 70), (18, 16, 10, 60), (18, 16, 13, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c14_pass :
    ∀ e ∈ certRowsW_18_31_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_63_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1158), (18, 5, 1, 1158), (18, 5, 2, 1158), (18, 5, 3, 1158)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c0_pass :
    ∀ e ∈ certRowsW_18_63_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c0 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1126), (18, 6, 1, 1126), (18, 6, 2, 1126), (18, 6, 3, 1126), (18, 6, 4, 1126),
   (18, 6, 5, 902)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c1_pass :
    ∀ e ∈ certRowsW_18_63_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c1 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1072), (18, 7, 1, 1072), (18, 7, 2, 1072), (18, 7, 3, 1072), (18, 7, 4, 1072),
   (18, 7, 5, 1072), (18, 7, 6, 870)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c2_pass :
    ∀ e ∈ certRowsW_18_63_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c2 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 998), (18, 8, 1, 998), (18, 8, 2, 998), (18, 8, 3, 998), (18, 8, 4, 998),
   (18, 8, 5, 998), (18, 8, 6, 998), (18, 8, 7, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c3_pass :
    ∀ e ∈ certRowsW_18_63_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c3 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 908), (18, 9, 1, 908), (18, 9, 2, 908), (18, 9, 3, 908), (18, 9, 4, 908),
   (18, 9, 5, 908), (18, 9, 6, 908), (18, 9, 7, 908), (18, 9, 8, 742)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c4_pass :
    ∀ e ∈ certRowsW_18_63_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c4 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 806), (18, 10, 1, 806), (18, 10, 2, 806), (18, 10, 3, 806), (18, 10, 4, 806),
   (18, 10, 5, 806), (18, 10, 6, 806), (18, 10, 7, 806), (18, 10, 8, 806), (18, 10, 9, 652)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c5_pass :
    ∀ e ∈ certRowsW_18_63_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c5 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 694), (18, 11, 1, 694), (18, 11, 2, 694), (18, 11, 3, 694), (18, 11, 4, 694),
   (18, 11, 5, 694), (18, 11, 6, 694), (18, 11, 7, 694), (18, 11, 8, 694), (18, 11, 9, 694),
   (18, 11, 10, 550)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c6_pass :
    ∀ e ∈ certRowsW_18_63_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c6 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 575), (18, 12, 1, 575), (18, 12, 2, 575), (18, 12, 3, 575), (18, 12, 4, 575),
   (18, 12, 5, 575), (18, 12, 6, 575), (18, 12, 7, 575), (18, 12, 8, 575), (18, 12, 9, 575),
   (18, 12, 10, 575), (18, 12, 11, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c7_pass :
    ∀ e ∈ certRowsW_18_63_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c7 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 451), (18, 13, 1, 451), (18, 13, 2, 451), (18, 13, 3, 451), (18, 13, 4, 451),
   (18, 13, 5, 451), (18, 13, 6, 451), (18, 13, 7, 451), (18, 13, 8, 451), (18, 13, 9, 451),
   (18, 13, 10, 451), (18, 13, 11, 451)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c8_pass :
    ∀ e ∈ certRowsW_18_63_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c8 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 319)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c9_pass :
    ∀ e ∈ certRowsW_18_63_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c9 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 328), (18, 14, 1, 328), (18, 14, 2, 328), (18, 14, 3, 328), (18, 14, 4, 328),
   (18, 14, 5, 328), (18, 14, 6, 328), (18, 14, 7, 328), (18, 14, 8, 328), (18, 14, 9, 328),
   (18, 14, 10, 328), (18, 14, 11, 328)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c10_pass :
    ∀ e ∈ certRowsW_18_63_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c10 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 328), (18, 14, 13, 195)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c11_pass :
    ∀ e ∈ certRowsW_18_63_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c11 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 209), (18, 15, 1, 209), (18, 15, 2, 209), (18, 15, 3, 209), (18, 15, 4, 209),
   (18, 15, 5, 209), (18, 15, 6, 209), (18, 15, 7, 209), (18, 15, 8, 209), (18, 15, 9, 209),
   (18, 15, 10, 209), (18, 15, 11, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c12_pass :
    ∀ e ∈ certRowsW_18_63_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c12 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 209), (18, 15, 13, 163), (18, 15, 14, 72)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c13_pass :
    ∀ e ∈ certRowsW_18_63_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c13 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_63_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 6, 74), (18, 16, 7, 73), (18, 16, 8, 69), (18, 16, 9, 65), (18, 16, 10, 59),
   (18, 16, 11, 52), (18, 16, 12, 42), (18, 16, 13, 26), (18, 16, 14, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_63_16_c14_pass :
    ∀ e ∈ certRowsW_18_63_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_63_16_c14 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1155), (18, 5, 1, 1155), (18, 5, 2, 1155), (18, 5, 3, 1155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c0_pass :
    ∀ e ∈ certRowsW_18_69_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c0 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1116), (18, 6, 1, 1116), (18, 6, 2, 1116), (18, 6, 3, 1116), (18, 6, 4, 1116),
   (18, 6, 5, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c1_pass :
    ∀ e ∈ certRowsW_18_69_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c1 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1063), (18, 7, 1, 1063), (18, 7, 2, 1063), (18, 7, 3, 1063), (18, 7, 4, 1063),
   (18, 7, 5, 1063), (18, 7, 6, 860)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c2_pass :
    ∀ e ∈ certRowsW_18_69_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c2 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 989), (18, 8, 1, 989), (18, 8, 2, 989), (18, 8, 3, 989), (18, 8, 4, 989),
   (18, 8, 5, 989), (18, 8, 6, 989), (18, 8, 7, 807)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c3_pass :
    ∀ e ∈ certRowsW_18_69_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c3 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 900), (18, 9, 1, 900), (18, 9, 2, 900), (18, 9, 3, 900), (18, 9, 4, 900),
   (18, 9, 5, 900), (18, 9, 6, 900), (18, 9, 7, 900), (18, 9, 8, 733)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c4_pass :
    ∀ e ∈ certRowsW_18_69_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c4 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 798), (18, 10, 1, 798), (18, 10, 2, 798), (18, 10, 3, 798), (18, 10, 4, 798),
   (18, 10, 5, 798), (18, 10, 6, 798), (18, 10, 7, 798), (18, 10, 8, 798), (18, 10, 9, 644)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c5_pass :
    ∀ e ∈ certRowsW_18_69_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c5 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 687), (18, 11, 1, 687), (18, 11, 2, 687), (18, 11, 3, 687), (18, 11, 4, 687),
   (18, 11, 5, 687), (18, 11, 6, 687), (18, 11, 7, 687), (18, 11, 8, 687), (18, 11, 9, 687),
   (18, 11, 10, 542)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c6_pass :
    ∀ e ∈ certRowsW_18_69_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c6 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 568), (18, 12, 1, 568), (18, 12, 2, 568), (18, 12, 3, 568), (18, 12, 4, 568),
   (18, 12, 5, 568), (18, 12, 6, 568), (18, 12, 7, 568), (18, 12, 8, 568), (18, 12, 9, 568),
   (18, 12, 10, 568), (18, 12, 11, 431)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c7_pass :
    ∀ e ∈ certRowsW_18_69_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c7 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 446), (18, 13, 1, 446), (18, 13, 2, 446), (18, 13, 3, 446), (18, 13, 4, 446),
   (18, 13, 5, 446), (18, 13, 6, 446), (18, 13, 7, 446), (18, 13, 8, 446), (18, 13, 9, 446),
   (18, 13, 10, 446), (18, 13, 11, 446)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c8_pass :
    ∀ e ∈ certRowsW_18_69_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c8 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 312)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c9_pass :
    ∀ e ∈ certRowsW_18_69_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c9 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 323), (18, 14, 1, 323), (18, 14, 2, 323), (18, 14, 3, 323), (18, 14, 4, 323),
   (18, 14, 5, 323), (18, 14, 6, 323), (18, 14, 7, 323), (18, 14, 8, 323), (18, 14, 9, 323),
   (18, 14, 10, 323), (18, 14, 11, 323)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c10_pass :
    ∀ e ∈ certRowsW_18_69_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c10 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 323), (18, 14, 13, 190)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c11_pass :
    ∀ e ∈ certRowsW_18_69_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c11 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 206), (18, 15, 1, 206), (18, 15, 2, 206), (18, 15, 3, 206), (18, 15, 4, 206),
   (18, 15, 5, 206), (18, 15, 6, 206), (18, 15, 7, 206), (18, 15, 8, 206), (18, 15, 9, 206),
   (18, 15, 10, 206), (18, 15, 11, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c12_pass :
    ∀ e ∈ certRowsW_18_69_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c12 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 206), (18, 15, 13, 159), (18, 15, 14, 67)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c13_pass :
    ∀ e ∈ certRowsW_18_69_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c13 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 5, 74), (18, 16, 6, 73), (18, 16, 7, 70), (18, 16, 8, 67), (18, 16, 9, 62),
   (18, 16, 10, 57), (18, 16, 11, 49), (18, 16, 12, 39), (18, 16, 13, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c14_pass :
    ∀ e ∈ certRowsW_18_69_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c14 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1111), (18, 6, 1, 1111), (18, 6, 2, 1111), (18, 6, 3, 1111), (18, 6, 4, 1111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c0_pass :
    ∀ e ∈ certRowsW_18_75_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c0 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1054), (18, 7, 1, 1054), (18, 7, 2, 1054), (18, 7, 3, 1054), (18, 7, 4, 1054),
   (18, 7, 5, 1054), (18, 7, 6, 855)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c1_pass :
    ∀ e ∈ certRowsW_18_75_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c1 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 981), (18, 8, 1, 981), (18, 8, 2, 981), (18, 8, 3, 981), (18, 8, 4, 981),
   (18, 8, 5, 981), (18, 8, 6, 981), (18, 8, 7, 798)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c2_pass :
    ∀ e ∈ certRowsW_18_75_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c2 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 892), (18, 9, 1, 892), (18, 9, 2, 892), (18, 9, 3, 892), (18, 9, 4, 892),
   (18, 9, 5, 892), (18, 9, 6, 892), (18, 9, 7, 892), (18, 9, 8, 725)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c3_pass :
    ∀ e ∈ certRowsW_18_75_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c3 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 791), (18, 10, 1, 791), (18, 10, 2, 791), (18, 10, 3, 791), (18, 10, 4, 791),
   (18, 10, 5, 791), (18, 10, 6, 791), (18, 10, 7, 791), (18, 10, 8, 791), (18, 10, 9, 636)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c4_pass :
    ∀ e ∈ certRowsW_18_75_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c4 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 680), (18, 11, 1, 680), (18, 11, 2, 680), (18, 11, 3, 680), (18, 11, 4, 680),
   (18, 11, 5, 680), (18, 11, 6, 680), (18, 11, 7, 680), (18, 11, 8, 680), (18, 11, 9, 680),
   (18, 11, 10, 535)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c5_pass :
    ∀ e ∈ certRowsW_18_75_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c5 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 562), (18, 12, 1, 562), (18, 12, 2, 562), (18, 12, 3, 562), (18, 12, 4, 562),
   (18, 12, 5, 562), (18, 12, 6, 562), (18, 12, 7, 562), (18, 12, 8, 562), (18, 12, 9, 562),
   (18, 12, 10, 562), (18, 12, 11, 424)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c6_pass :
    ∀ e ∈ certRowsW_18_75_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c6 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 441), (18, 13, 1, 441), (18, 13, 2, 441), (18, 13, 3, 441), (18, 13, 4, 441),
   (18, 13, 5, 441), (18, 13, 6, 441), (18, 13, 7, 441), (18, 13, 8, 441), (18, 13, 9, 441),
   (18, 13, 10, 441), (18, 13, 11, 441)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c7_pass :
    ∀ e ∈ certRowsW_18_75_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c7 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 306)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c8_pass :
    ∀ e ∈ certRowsW_18_75_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c8 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 319), (18, 14, 1, 319), (18, 14, 2, 319), (18, 14, 3, 319), (18, 14, 4, 319),
   (18, 14, 5, 319), (18, 14, 6, 319), (18, 14, 7, 319), (18, 14, 8, 319), (18, 14, 9, 319),
   (18, 14, 10, 319), (18, 14, 11, 319)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c9_pass :
    ∀ e ∈ certRowsW_18_75_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c9 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 319), (18, 14, 13, 185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c10_pass :
    ∀ e ∈ certRowsW_18_75_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c10 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 203), (18, 15, 1, 203), (18, 15, 2, 203), (18, 15, 3, 203), (18, 15, 4, 203),
   (18, 15, 5, 203), (18, 15, 6, 203), (18, 15, 7, 203), (18, 15, 8, 203), (18, 15, 9, 203),
   (18, 15, 10, 203), (18, 15, 11, 203)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c11_pass :
    ∀ e ∈ certRowsW_18_75_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c11 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 203), (18, 15, 13, 155), (18, 15, 14, 63)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c12_pass :
    ∀ e ∈ certRowsW_18_75_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c12 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_75_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 4, 74), (18, 16, 5, 73), (18, 16, 6, 71), (18, 16, 7, 68), (18, 16, 8, 64),
   (18, 16, 9, 60), (18, 16, 10, 54), (18, 16, 11, 47), (18, 16, 12, 36), (18, 16, 13, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_75_16_c13_pass :
    ∀ e ∈ certRowsW_18_75_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 75 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_75_16_c13 (by decide +kernel)
  rwa [show (((75 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((75 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1044), (18, 7, 1, 1044), (18, 7, 2, 1044), (18, 7, 3, 1044), (18, 7, 4, 1044),
   (18, 7, 5, 1044)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c0_pass :
    ∀ e ∈ certRowsW_18_85_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c0 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 969), (18, 8, 1, 969), (18, 8, 2, 969), (18, 8, 3, 969), (18, 8, 4, 969),
   (18, 8, 5, 969), (18, 8, 6, 969), (18, 8, 7, 788)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c1_pass :
    ∀ e ∈ certRowsW_18_85_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c1 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 881), (18, 9, 1, 881), (18, 9, 2, 881), (18, 9, 3, 881), (18, 9, 4, 881),
   (18, 9, 5, 881), (18, 9, 6, 881), (18, 9, 7, 881), (18, 9, 8, 713)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c2_pass :
    ∀ e ∈ certRowsW_18_85_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c2 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 781), (18, 10, 1, 781), (18, 10, 2, 781), (18, 10, 3, 781), (18, 10, 4, 781),
   (18, 10, 5, 781), (18, 10, 6, 781), (18, 10, 7, 781), (18, 10, 8, 781), (18, 10, 9, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c3_pass :
    ∀ e ∈ certRowsW_18_85_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c3 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 671), (18, 11, 1, 671), (18, 11, 2, 671), (18, 11, 3, 671), (18, 11, 4, 671),
   (18, 11, 5, 671), (18, 11, 6, 671), (18, 11, 7, 671), (18, 11, 8, 671), (18, 11, 9, 671),
   (18, 11, 10, 525)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c4_pass :
    ∀ e ∈ certRowsW_18_85_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c4 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 554), (18, 12, 1, 554), (18, 12, 2, 554), (18, 12, 3, 554), (18, 12, 4, 554),
   (18, 12, 5, 554), (18, 12, 6, 554), (18, 12, 7, 554), (18, 12, 8, 554), (18, 12, 9, 554),
   (18, 12, 10, 554), (18, 12, 11, 415)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c5_pass :
    ∀ e ∈ certRowsW_18_85_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c5 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 434), (18, 13, 1, 434), (18, 13, 2, 434), (18, 13, 3, 434), (18, 13, 4, 434),
   (18, 13, 5, 434), (18, 13, 6, 434), (18, 13, 7, 434), (18, 13, 8, 434), (18, 13, 9, 434),
   (18, 13, 10, 434), (18, 13, 11, 434)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c6_pass :
    ∀ e ∈ certRowsW_18_85_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c6 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 298)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c7_pass :
    ∀ e ∈ certRowsW_18_85_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c7 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 314), (18, 14, 1, 314), (18, 14, 2, 314), (18, 14, 3, 314), (18, 14, 4, 314),
   (18, 14, 5, 314), (18, 14, 6, 314), (18, 14, 7, 314), (18, 14, 8, 314), (18, 14, 9, 314),
   (18, 14, 10, 314), (18, 14, 11, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c8_pass :
    ∀ e ∈ certRowsW_18_85_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c8 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 314), (18, 14, 13, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c9_pass :
    ∀ e ∈ certRowsW_18_85_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c9 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 199), (18, 15, 1, 199), (18, 15, 2, 199), (18, 15, 3, 199), (18, 15, 4, 199),
   (18, 15, 5, 199), (18, 15, 6, 199), (18, 15, 7, 199), (18, 15, 8, 199), (18, 15, 9, 199),
   (18, 15, 10, 199), (18, 15, 11, 199)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c10_pass :
    ∀ e ∈ certRowsW_18_85_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c10 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 199), (18, 15, 13, 151), (18, 15, 14, 58)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c11_pass :
    ∀ e ∈ certRowsW_18_85_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c11 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 3, 74), (18, 16, 6, 68), (18, 16, 7, 65), (18, 16, 8, 61), (18, 16, 9, 57),
   (18, 16, 10, 51), (18, 16, 11, 44), (18, 16, 12, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c12_pass :
    ∀ e ∈ certRowsW_18_85_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c12 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1043), (18, 7, 1, 1043), (18, 7, 2, 1043), (18, 7, 3, 1043), (18, 7, 4, 1043),
   (18, 7, 5, 1043)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c0_pass :
    ∀ e ∈ certRowsW_18_11_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 966), (18, 8, 1, 966), (18, 8, 2, 966), (18, 8, 3, 966), (18, 8, 4, 966),
   (18, 8, 5, 966), (18, 8, 6, 966), (18, 8, 7, 787)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c1_pass :
    ∀ e ∈ certRowsW_18_11_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 878), (18, 9, 1, 878), (18, 9, 2, 878), (18, 9, 3, 878), (18, 9, 4, 878),
   (18, 9, 5, 878), (18, 9, 6, 878), (18, 9, 7, 878), (18, 9, 8, 710)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c2_pass :
    ∀ e ∈ certRowsW_18_11_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 778), (18, 10, 1, 778), (18, 10, 2, 778), (18, 10, 3, 778), (18, 10, 4, 778),
   (18, 10, 5, 778), (18, 10, 6, 778), (18, 10, 7, 778), (18, 10, 8, 778), (18, 10, 9, 622)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c3_pass :
    ∀ e ∈ certRowsW_18_11_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 668), (18, 11, 1, 668), (18, 11, 2, 668), (18, 11, 3, 668), (18, 11, 4, 668),
   (18, 11, 5, 668), (18, 11, 6, 668), (18, 11, 7, 668), (18, 11, 8, 668), (18, 11, 9, 668),
   (18, 11, 10, 522)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c4_pass :
    ∀ e ∈ certRowsW_18_11_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 552), (18, 12, 1, 552), (18, 12, 2, 552), (18, 12, 3, 552), (18, 12, 4, 552),
   (18, 12, 5, 552), (18, 12, 6, 552), (18, 12, 7, 552), (18, 12, 8, 552), (18, 12, 9, 552),
   (18, 12, 10, 552), (18, 12, 11, 412)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c5_pass :
    ∀ e ∈ certRowsW_18_11_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 432), (18, 13, 1, 432), (18, 13, 2, 432), (18, 13, 3, 432), (18, 13, 4, 432),
   (18, 13, 5, 432), (18, 13, 6, 432), (18, 13, 7, 432), (18, 13, 8, 432), (18, 13, 9, 432),
   (18, 13, 10, 432), (18, 13, 11, 432)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c6_pass :
    ∀ e ∈ certRowsW_18_11_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 296)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c7_pass :
    ∀ e ∈ certRowsW_18_11_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 312), (18, 14, 1, 312), (18, 14, 2, 312), (18, 14, 3, 312), (18, 14, 4, 312),
   (18, 14, 5, 312), (18, 14, 6, 312), (18, 14, 7, 312), (18, 14, 8, 312), (18, 14, 9, 312),
   (18, 14, 10, 312), (18, 14, 11, 312)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c8_pass :
    ∀ e ∈ certRowsW_18_11_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 312), (18, 14, 13, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c9_pass :
    ∀ e ∈ certRowsW_18_11_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 197), (18, 15, 1, 197), (18, 15, 2, 197), (18, 15, 3, 197), (18, 15, 4, 197),
   (18, 15, 5, 197), (18, 15, 6, 197), (18, 15, 7, 197), (18, 15, 8, 197), (18, 15, 9, 197),
   (18, 15, 10, 197), (18, 15, 11, 197)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c10_pass :
    ∀ e ∈ certRowsW_18_11_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 197), (18, 15, 13, 149), (18, 15, 14, 56)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c11_pass :
    ∀ e ∈ certRowsW_18_11_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 2, 74), (18, 16, 3, 73), (18, 16, 4, 72), (18, 16, 5, 70), (18, 16, 6, 67),
   (18, 16, 7, 64), (18, 16, 8, 60), (18, 16, 9, 56), (18, 16, 10, 50), (18, 16, 11, 43),
   (18, 16, 12, 32), (18, 16, 13, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c12_pass :
    ∀ e ∈ certRowsW_18_11_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 961), (18, 8, 1, 961), (18, 8, 2, 961), (18, 8, 3, 961), (18, 8, 4, 961),
   (18, 8, 5, 961), (18, 8, 6, 961)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c0_pass :
    ∀ e ∈ certRowsW_18_6_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 871), (18, 9, 1, 871), (18, 9, 2, 871), (18, 9, 3, 871), (18, 9, 4, 871),
   (18, 9, 5, 871), (18, 9, 6, 871), (18, 9, 7, 871), (18, 9, 8, 705)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c1_pass :
    ∀ e ∈ certRowsW_18_6_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 771), (18, 10, 1, 771), (18, 10, 2, 771), (18, 10, 3, 771), (18, 10, 4, 771),
   (18, 10, 5, 771), (18, 10, 6, 771), (18, 10, 7, 771), (18, 10, 8, 771), (18, 10, 9, 615)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c2_pass :
    ∀ e ∈ certRowsW_18_6_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 662), (18, 11, 1, 662), (18, 11, 2, 662), (18, 11, 3, 662), (18, 11, 4, 662),
   (18, 11, 5, 662), (18, 11, 6, 662), (18, 11, 7, 662), (18, 11, 8, 662), (18, 11, 9, 662),
   (18, 11, 10, 515)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c3_pass :
    ∀ e ∈ certRowsW_18_6_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c3 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 546), (18, 12, 1, 546), (18, 12, 2, 546), (18, 12, 3, 546), (18, 12, 4, 546),
   (18, 12, 5, 546), (18, 12, 6, 546), (18, 12, 7, 546), (18, 12, 8, 546), (18, 12, 9, 546),
   (18, 12, 10, 546), (18, 12, 11, 406)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c4_pass :
    ∀ e ∈ certRowsW_18_6_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c4 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 427), (18, 13, 1, 427), (18, 13, 2, 427), (18, 13, 3, 427), (18, 13, 4, 427),
   (18, 13, 5, 427), (18, 13, 6, 427), (18, 13, 7, 427), (18, 13, 8, 427), (18, 13, 9, 427),
   (18, 13, 10, 427), (18, 13, 11, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c5_pass :
    ∀ e ∈ certRowsW_18_6_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c5 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c6_pass :
    ∀ e ∈ certRowsW_18_6_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c6 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 308), (18, 14, 1, 308), (18, 14, 2, 308), (18, 14, 3, 308), (18, 14, 4, 308),
   (18, 14, 5, 308), (18, 14, 6, 308), (18, 14, 7, 308), (18, 14, 8, 308), (18, 14, 9, 308),
   (18, 14, 10, 308), (18, 14, 11, 308)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c7_pass :
    ∀ e ∈ certRowsW_18_6_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c7 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 308), (18, 14, 13, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c8_pass :
    ∀ e ∈ certRowsW_18_6_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c8 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 195), (18, 15, 1, 195), (18, 15, 2, 195), (18, 15, 3, 195), (18, 15, 4, 195),
   (18, 15, 5, 195), (18, 15, 6, 195), (18, 15, 7, 195), (18, 15, 8, 195), (18, 15, 9, 195),
   (18, 15, 10, 195), (18, 15, 11, 195)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c9_pass :
    ∀ e ∈ certRowsW_18_6_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c9 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 195), (18, 15, 13, 146), (18, 15, 14, 52)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c10_pass :
    ∀ e ∈ certRowsW_18_6_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c10 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 1, 74), (18, 16, 2, 73), (18, 16, 3, 72), (18, 16, 4, 70), (18, 16, 5, 68),
   (18, 16, 6, 65), (18, 16, 7, 62), (18, 16, 8, 59), (18, 16, 9, 54), (18, 16, 10, 48),
   (18, 16, 11, 41), (18, 16, 12, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c11_pass :
    ∀ e ∈ certRowsW_18_6_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c11 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 13, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c12_pass :
    ∀ e ∈ certRowsW_18_6_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c12 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 651), (18, 11, 1, 651), (18, 11, 2, 651), (18, 11, 3, 651), (18, 11, 4, 651),
   (18, 11, 5, 651), (18, 11, 6, 651), (18, 11, 7, 651), (18, 11, 8, 651), (18, 11, 9, 651)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c0_pass :
    ∀ e ∈ certRowsW_18_7_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 537), (18, 12, 1, 537), (18, 12, 2, 537), (18, 12, 3, 537), (18, 12, 4, 537),
   (18, 12, 5, 537), (18, 12, 6, 537), (18, 12, 7, 537), (18, 12, 8, 537), (18, 12, 9, 537),
   (18, 12, 10, 537), (18, 12, 11, 395)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c1_pass :
    ∀ e ∈ certRowsW_18_7_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 420), (18, 13, 1, 420), (18, 13, 2, 420), (18, 13, 3, 420), (18, 13, 4, 420),
   (18, 13, 5, 420), (18, 13, 6, 420), (18, 13, 7, 420), (18, 13, 8, 420), (18, 13, 9, 420),
   (18, 13, 10, 420), (18, 13, 11, 420)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c2_pass :
    ∀ e ∈ certRowsW_18_7_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c3_pass :
    ∀ e ∈ certRowsW_18_7_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 302), (18, 14, 1, 302), (18, 14, 2, 302), (18, 14, 3, 302), (18, 14, 4, 302),
   (18, 14, 5, 302), (18, 14, 6, 302), (18, 14, 7, 302), (18, 14, 8, 302), (18, 14, 9, 302),
   (18, 14, 10, 302), (18, 14, 11, 302)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c4_pass :
    ∀ e ∈ certRowsW_18_7_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 302), (18, 14, 13, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c5_pass :
    ∀ e ∈ certRowsW_18_7_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 190), (18, 15, 1, 190), (18, 15, 2, 190), (18, 15, 3, 190), (18, 15, 4, 190),
   (18, 15, 5, 190), (18, 15, 6, 190), (18, 15, 7, 190), (18, 15, 8, 190), (18, 15, 9, 190),
   (18, 15, 10, 190), (18, 15, 11, 190)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c6_pass :
    ∀ e ∈ certRowsW_18_7_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 190), (18, 15, 13, 141), (18, 15, 14, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c7_pass :
    ∀ e ∈ certRowsW_18_7_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 1, 72), (18, 16, 2, 70), (18, 16, 3, 69), (18, 16, 4, 67), (18, 16, 5, 65),
   (18, 16, 6, 62), (18, 16, 7, 59), (18, 16, 8, 55), (18, 16, 9, 51), (18, 16, 10, 45),
   (18, 16, 11, 37), (18, 16, 12, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c8_pass :
    ∀ e ∈ certRowsW_18_7_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 13, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_1_c9_pass :
    ∀ e ∈ certRowsW_18_7_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c0_pass :
    ∀ e ∈ certRowsW_18_9_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 1100), (18, 2, 1, 702)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c1_pass :
    ∀ e ∈ certRowsW_18_9_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 1160), (18, 3, 1, 1160), (18, 3, 2, 844)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c2_pass :
    ∀ e ∈ certRowsW_18_9_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c3_pass :
    ∀ e ∈ certRowsW_18_9_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 1154), (18, 5, 1, 1154), (18, 5, 2, 1154), (18, 5, 3, 1154), (18, 5, 4, 918)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c4_pass :
    ∀ e ∈ certRowsW_18_9_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 1109), (18, 6, 1, 1109), (18, 6, 2, 1109), (18, 6, 3, 1109), (18, 6, 4, 1109),
   (18, 6, 5, 898)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c5_pass :
    ∀ e ∈ certRowsW_18_9_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 1042), (18, 7, 1, 1042), (18, 7, 2, 1042), (18, 7, 3, 1042), (18, 7, 4, 1042),
   (18, 7, 5, 1042), (18, 7, 6, 853)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c6_pass :
    ∀ e ∈ certRowsW_18_9_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 960), (18, 8, 1, 960), (18, 8, 2, 960), (18, 8, 3, 960), (18, 8, 4, 960),
   (18, 8, 5, 960), (18, 8, 6, 960), (18, 8, 7, 786)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c7_pass :
    ∀ e ∈ certRowsW_18_9_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 865), (18, 9, 1, 865), (18, 9, 2, 865), (18, 9, 3, 865), (18, 9, 4, 865),
   (18, 9, 5, 865), (18, 9, 6, 865), (18, 9, 7, 865), (18, 9, 8, 704)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c8_pass :
    ∀ e ∈ certRowsW_18_9_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 761), (18, 10, 1, 761), (18, 10, 2, 761), (18, 10, 3, 761), (18, 10, 4, 761),
   (18, 10, 5, 761), (18, 10, 6, 761), (18, 10, 7, 761), (18, 10, 8, 761), (18, 10, 9, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c9_pass :
    ∀ e ∈ certRowsW_18_9_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 649), (18, 11, 1, 649), (18, 11, 2, 649), (18, 11, 3, 649), (18, 11, 4, 649),
   (18, 11, 5, 649), (18, 11, 6, 649), (18, 11, 7, 649), (18, 11, 8, 649), (18, 11, 9, 649),
   (18, 11, 10, 505)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c10_pass :
    ∀ e ∈ certRowsW_18_9_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 532), (18, 12, 1, 532), (18, 12, 2, 532), (18, 12, 3, 532), (18, 12, 4, 532),
   (18, 12, 5, 532), (18, 12, 6, 532), (18, 12, 7, 532), (18, 12, 8, 532), (18, 12, 9, 532),
   (18, 12, 10, 532), (18, 12, 11, 393)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c11_pass :
    ∀ e ∈ certRowsW_18_9_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 413), (18, 13, 1, 413), (18, 13, 2, 413), (18, 13, 3, 413), (18, 13, 4, 413),
   (18, 13, 5, 413), (18, 13, 6, 413), (18, 13, 7, 413), (18, 13, 8, 413), (18, 13, 9, 413),
   (18, 13, 10, 413), (18, 13, 11, 413)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c12_pass :
    ∀ e ∈ certRowsW_18_9_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 276)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c13_pass :
    ∀ e ∈ certRowsW_18_9_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 296), (18, 14, 1, 296), (18, 14, 2, 296), (18, 14, 3, 296), (18, 14, 4, 296),
   (18, 14, 5, 296), (18, 14, 6, 296), (18, 14, 7, 296), (18, 14, 8, 296), (18, 14, 9, 296),
   (18, 14, 10, 296), (18, 14, 11, 296)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c14_pass :
    ∀ e ∈ certRowsW_18_9_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 296), (18, 14, 13, 157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c15_pass :
    ∀ e ∈ certRowsW_18_9_1_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 185), (18, 15, 1, 185), (18, 15, 2, 185), (18, 15, 3, 185), (18, 15, 4, 185),
   (18, 15, 5, 185), (18, 15, 6, 185), (18, 15, 7, 185), (18, 15, 8, 185), (18, 15, 9, 185),
   (18, 15, 10, 185), (18, 15, 11, 185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c16_pass :
    ∀ e ∈ certRowsW_18_9_1_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 185), (18, 15, 13, 136), (18, 15, 14, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c17_pass :
    ∀ e ∈ certRowsW_18_9_1_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 71), (18, 16, 1, 69), (18, 16, 2, 68), (18, 16, 3, 66), (18, 16, 4, 64),
   (18, 16, 5, 62), (18, 16, 6, 60), (18, 16, 7, 56), (18, 16, 8, 53), (18, 16, 9, 48),
   (18, 16, 10, 42), (18, 16, 11, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c18_pass :
    ∀ e ∈ certRowsW_18_9_1_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 23), (18, 16, 13, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c19_pass :
    ∀ e ∈ certRowsW_18_9_1_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certTableW_18_g0 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((13 : ℚ) / 8, certRowsW_18_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c2),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c3),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c4),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c5),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c6),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c7),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c8),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c9),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c10),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c11),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c12),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c13),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c14),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c15),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c16),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c0),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c1),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c2),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c3),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c4),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c5),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c6),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c7),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c8),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c9),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c10),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c11),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c12),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c13),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c14)
]

theorem certTableW_18_g0_pass :
    ∀ p ∈ certTableW_18_g0, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_13_8_c0_pass e he
  · exact certRowsW_18_13_8_c1_pass e he
  · exact certRowsW_18_13_8_c2_pass e he
  · exact certRowsW_18_13_8_c3_pass e he
  · exact certRowsW_18_13_8_c4_pass e he
  · exact certRowsW_18_13_8_c5_pass e he
  · exact certRowsW_18_13_8_c6_pass e he
  · exact certRowsW_18_13_8_c7_pass e he
  · exact certRowsW_18_13_8_c8_pass e he
  · exact certRowsW_18_13_8_c9_pass e he
  · exact certRowsW_18_13_8_c10_pass e he
  · exact certRowsW_18_13_8_c11_pass e he
  · exact certRowsW_18_13_8_c12_pass e he
  · exact certRowsW_18_13_8_c13_pass e he
  · exact certRowsW_18_13_8_c14_pass e he
  · exact certRowsW_18_13_8_c15_pass e he
  · exact certRowsW_18_13_8_c16_pass e he
  · exact certRowsW_18_7_4_c0_pass e he
  · exact certRowsW_18_7_4_c1_pass e he
  · exact certRowsW_18_7_4_c2_pass e he
  · exact certRowsW_18_7_4_c3_pass e he
  · exact certRowsW_18_7_4_c4_pass e he
  · exact certRowsW_18_7_4_c5_pass e he
  · exact certRowsW_18_7_4_c6_pass e he
  · exact certRowsW_18_7_4_c7_pass e he
  · exact certRowsW_18_7_4_c8_pass e he
  · exact certRowsW_18_7_4_c9_pass e he
  · exact certRowsW_18_7_4_c10_pass e he
  · exact certRowsW_18_7_4_c11_pass e he
  · exact certRowsW_18_7_4_c12_pass e he
  · exact certRowsW_18_7_4_c13_pass e he
  · exact certRowsW_18_7_4_c14_pass e he

def certTableW_18_g1 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((7 : ℚ) / 4, certRowsW_18_7_4_c15),
  ((7 : ℚ) / 4, certRowsW_18_7_4_c16),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c2),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c3),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c4),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c5),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c6),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c7),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c8),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c9),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c10),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c11),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c12),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c13),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c14),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c15),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c16),
  ((2 : ℚ), certRowsW_18_2_1_c0),
  ((2 : ℚ), certRowsW_18_2_1_c1),
  ((2 : ℚ), certRowsW_18_2_1_c2),
  ((2 : ℚ), certRowsW_18_2_1_c3),
  ((2 : ℚ), certRowsW_18_2_1_c4),
  ((2 : ℚ), certRowsW_18_2_1_c5),
  ((2 : ℚ), certRowsW_18_2_1_c6),
  ((2 : ℚ), certRowsW_18_2_1_c7),
  ((2 : ℚ), certRowsW_18_2_1_c8),
  ((2 : ℚ), certRowsW_18_2_1_c9),
  ((2 : ℚ), certRowsW_18_2_1_c10),
  ((2 : ℚ), certRowsW_18_2_1_c11),
  ((2 : ℚ), certRowsW_18_2_1_c12)
]

theorem certTableW_18_g1_pass :
    ∀ p ∈ certTableW_18_g1, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_7_4_c15_pass e he
  · exact certRowsW_18_7_4_c16_pass e he
  · exact certRowsW_18_15_8_c0_pass e he
  · exact certRowsW_18_15_8_c1_pass e he
  · exact certRowsW_18_15_8_c2_pass e he
  · exact certRowsW_18_15_8_c3_pass e he
  · exact certRowsW_18_15_8_c4_pass e he
  · exact certRowsW_18_15_8_c5_pass e he
  · exact certRowsW_18_15_8_c6_pass e he
  · exact certRowsW_18_15_8_c7_pass e he
  · exact certRowsW_18_15_8_c8_pass e he
  · exact certRowsW_18_15_8_c9_pass e he
  · exact certRowsW_18_15_8_c10_pass e he
  · exact certRowsW_18_15_8_c11_pass e he
  · exact certRowsW_18_15_8_c12_pass e he
  · exact certRowsW_18_15_8_c13_pass e he
  · exact certRowsW_18_15_8_c14_pass e he
  · exact certRowsW_18_15_8_c15_pass e he
  · exact certRowsW_18_15_8_c16_pass e he
  · exact certRowsW_18_2_1_c0_pass e he
  · exact certRowsW_18_2_1_c1_pass e he
  · exact certRowsW_18_2_1_c2_pass e he
  · exact certRowsW_18_2_1_c3_pass e he
  · exact certRowsW_18_2_1_c4_pass e he
  · exact certRowsW_18_2_1_c5_pass e he
  · exact certRowsW_18_2_1_c6_pass e he
  · exact certRowsW_18_2_1_c7_pass e he
  · exact certRowsW_18_2_1_c8_pass e he
  · exact certRowsW_18_2_1_c9_pass e he
  · exact certRowsW_18_2_1_c10_pass e he
  · exact certRowsW_18_2_1_c11_pass e he
  · exact certRowsW_18_2_1_c12_pass e he

def certTableW_18_g2 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((2 : ℚ), certRowsW_18_2_1_c13),
  ((2 : ℚ), certRowsW_18_2_1_c14),
  ((2 : ℚ), certRowsW_18_2_1_c15),
  ((2 : ℚ), certRowsW_18_2_1_c16),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c0),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c1),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c2),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c3),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c4),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c5),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c6),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c7),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c8),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c9),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c10),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c11),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c12),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c13),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c14),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c15),
  ((33 : ℚ) / 16, certRowsW_18_33_16_c16),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c1),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c2),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c3),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c4),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c5),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c6),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c7),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c8),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c9),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c10)
]

theorem certTableW_18_g2_pass :
    ∀ p ∈ certTableW_18_g2, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_2_1_c13_pass e he
  · exact certRowsW_18_2_1_c14_pass e he
  · exact certRowsW_18_2_1_c15_pass e he
  · exact certRowsW_18_2_1_c16_pass e he
  · exact certRowsW_18_33_16_c0_pass e he
  · exact certRowsW_18_33_16_c1_pass e he
  · exact certRowsW_18_33_16_c2_pass e he
  · exact certRowsW_18_33_16_c3_pass e he
  · exact certRowsW_18_33_16_c4_pass e he
  · exact certRowsW_18_33_16_c5_pass e he
  · exact certRowsW_18_33_16_c6_pass e he
  · exact certRowsW_18_33_16_c7_pass e he
  · exact certRowsW_18_33_16_c8_pass e he
  · exact certRowsW_18_33_16_c9_pass e he
  · exact certRowsW_18_33_16_c10_pass e he
  · exact certRowsW_18_33_16_c11_pass e he
  · exact certRowsW_18_33_16_c12_pass e he
  · exact certRowsW_18_33_16_c13_pass e he
  · exact certRowsW_18_33_16_c14_pass e he
  · exact certRowsW_18_33_16_c15_pass e he
  · exact certRowsW_18_33_16_c16_pass e he
  · exact certRowsW_18_17_8_c0_pass e he
  · exact certRowsW_18_17_8_c1_pass e he
  · exact certRowsW_18_17_8_c2_pass e he
  · exact certRowsW_18_17_8_c3_pass e he
  · exact certRowsW_18_17_8_c4_pass e he
  · exact certRowsW_18_17_8_c5_pass e he
  · exact certRowsW_18_17_8_c6_pass e he
  · exact certRowsW_18_17_8_c7_pass e he
  · exact certRowsW_18_17_8_c8_pass e he
  · exact certRowsW_18_17_8_c9_pass e he
  · exact certRowsW_18_17_8_c10_pass e he

def certTableW_18_g3 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((17 : ℚ) / 8, certRowsW_18_17_8_c11),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c12),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c13),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c14),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c15),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c16),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c0),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c1),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c2),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c3),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c4),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c5),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c6),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c7),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c8),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c9),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c10),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c11),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c12),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c13),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c14),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c15),
  ((35 : ℚ) / 16, certRowsW_18_35_16_c16),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c1),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c2),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c3),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c4),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c5),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c6),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c7),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c8)
]

theorem certTableW_18_g3_pass :
    ∀ p ∈ certTableW_18_g3, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_17_8_c11_pass e he
  · exact certRowsW_18_17_8_c12_pass e he
  · exact certRowsW_18_17_8_c13_pass e he
  · exact certRowsW_18_17_8_c14_pass e he
  · exact certRowsW_18_17_8_c15_pass e he
  · exact certRowsW_18_17_8_c16_pass e he
  · exact certRowsW_18_35_16_c0_pass e he
  · exact certRowsW_18_35_16_c1_pass e he
  · exact certRowsW_18_35_16_c2_pass e he
  · exact certRowsW_18_35_16_c3_pass e he
  · exact certRowsW_18_35_16_c4_pass e he
  · exact certRowsW_18_35_16_c5_pass e he
  · exact certRowsW_18_35_16_c6_pass e he
  · exact certRowsW_18_35_16_c7_pass e he
  · exact certRowsW_18_35_16_c8_pass e he
  · exact certRowsW_18_35_16_c9_pass e he
  · exact certRowsW_18_35_16_c10_pass e he
  · exact certRowsW_18_35_16_c11_pass e he
  · exact certRowsW_18_35_16_c12_pass e he
  · exact certRowsW_18_35_16_c13_pass e he
  · exact certRowsW_18_35_16_c14_pass e he
  · exact certRowsW_18_35_16_c15_pass e he
  · exact certRowsW_18_35_16_c16_pass e he
  · exact certRowsW_18_9_4_c0_pass e he
  · exact certRowsW_18_9_4_c1_pass e he
  · exact certRowsW_18_9_4_c2_pass e he
  · exact certRowsW_18_9_4_c3_pass e he
  · exact certRowsW_18_9_4_c4_pass e he
  · exact certRowsW_18_9_4_c5_pass e he
  · exact certRowsW_18_9_4_c6_pass e he
  · exact certRowsW_18_9_4_c7_pass e he
  · exact certRowsW_18_9_4_c8_pass e he

def certTableW_18_g4 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((9 : ℚ) / 4, certRowsW_18_9_4_c9),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c10),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c11),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c12),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c13),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c14),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c15),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c16),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c0),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c1),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c2),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c3),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c4),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c5),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c6),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c7),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c8),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c9),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c10),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c11),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c12),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c13),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c14),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c15),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c1),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c2),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c3),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c4),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c5),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c6),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c7)
]

theorem certTableW_18_g4_pass :
    ∀ p ∈ certTableW_18_g4, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_9_4_c9_pass e he
  · exact certRowsW_18_9_4_c10_pass e he
  · exact certRowsW_18_9_4_c11_pass e he
  · exact certRowsW_18_9_4_c12_pass e he
  · exact certRowsW_18_9_4_c13_pass e he
  · exact certRowsW_18_9_4_c14_pass e he
  · exact certRowsW_18_9_4_c15_pass e he
  · exact certRowsW_18_9_4_c16_pass e he
  · exact certRowsW_18_37_16_c0_pass e he
  · exact certRowsW_18_37_16_c1_pass e he
  · exact certRowsW_18_37_16_c2_pass e he
  · exact certRowsW_18_37_16_c3_pass e he
  · exact certRowsW_18_37_16_c4_pass e he
  · exact certRowsW_18_37_16_c5_pass e he
  · exact certRowsW_18_37_16_c6_pass e he
  · exact certRowsW_18_37_16_c7_pass e he
  · exact certRowsW_18_37_16_c8_pass e he
  · exact certRowsW_18_37_16_c9_pass e he
  · exact certRowsW_18_37_16_c10_pass e he
  · exact certRowsW_18_37_16_c11_pass e he
  · exact certRowsW_18_37_16_c12_pass e he
  · exact certRowsW_18_37_16_c13_pass e he
  · exact certRowsW_18_37_16_c14_pass e he
  · exact certRowsW_18_37_16_c15_pass e he
  · exact certRowsW_18_19_8_c0_pass e he
  · exact certRowsW_18_19_8_c1_pass e he
  · exact certRowsW_18_19_8_c2_pass e he
  · exact certRowsW_18_19_8_c3_pass e he
  · exact certRowsW_18_19_8_c4_pass e he
  · exact certRowsW_18_19_8_c5_pass e he
  · exact certRowsW_18_19_8_c6_pass e he
  · exact certRowsW_18_19_8_c7_pass e he

def certTableW_18_g5 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((19 : ℚ) / 8, certRowsW_18_19_8_c8),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c9),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c10),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c11),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c12),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c13),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c14),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c15),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c16),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c0),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c1),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c2),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c3),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c4),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c5),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c6),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c7),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c8),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c9),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c10),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c11),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c12),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c13),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c14),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c15),
  ((39 : ℚ) / 16, certRowsW_18_39_16_c16),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c2),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c3),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c4),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c5)
]

theorem certTableW_18_g5_pass :
    ∀ p ∈ certTableW_18_g5, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_19_8_c8_pass e he
  · exact certRowsW_18_19_8_c9_pass e he
  · exact certRowsW_18_19_8_c10_pass e he
  · exact certRowsW_18_19_8_c11_pass e he
  · exact certRowsW_18_19_8_c12_pass e he
  · exact certRowsW_18_19_8_c13_pass e he
  · exact certRowsW_18_19_8_c14_pass e he
  · exact certRowsW_18_19_8_c15_pass e he
  · exact certRowsW_18_19_8_c16_pass e he
  · exact certRowsW_18_39_16_c0_pass e he
  · exact certRowsW_18_39_16_c1_pass e he
  · exact certRowsW_18_39_16_c2_pass e he
  · exact certRowsW_18_39_16_c3_pass e he
  · exact certRowsW_18_39_16_c4_pass e he
  · exact certRowsW_18_39_16_c5_pass e he
  · exact certRowsW_18_39_16_c6_pass e he
  · exact certRowsW_18_39_16_c7_pass e he
  · exact certRowsW_18_39_16_c8_pass e he
  · exact certRowsW_18_39_16_c9_pass e he
  · exact certRowsW_18_39_16_c10_pass e he
  · exact certRowsW_18_39_16_c11_pass e he
  · exact certRowsW_18_39_16_c12_pass e he
  · exact certRowsW_18_39_16_c13_pass e he
  · exact certRowsW_18_39_16_c14_pass e he
  · exact certRowsW_18_39_16_c15_pass e he
  · exact certRowsW_18_39_16_c16_pass e he
  · exact certRowsW_18_5_2_c0_pass e he
  · exact certRowsW_18_5_2_c1_pass e he
  · exact certRowsW_18_5_2_c2_pass e he
  · exact certRowsW_18_5_2_c3_pass e he
  · exact certRowsW_18_5_2_c4_pass e he
  · exact certRowsW_18_5_2_c5_pass e he

def certTableW_18_g6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 2, certRowsW_18_5_2_c6),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c7),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c8),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c9),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c10),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c11),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c12),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c13),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c14),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c15),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c0),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c1),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c2),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c3),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c4),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c5),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c6),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c7),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c8),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c9),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c10),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c11),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c12),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c13),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c14),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c15),
  ((41 : ℚ) / 16, certRowsW_18_41_16_c16),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c3),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c4)
]

theorem certTableW_18_g6_pass :
    ∀ p ∈ certTableW_18_g6, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_5_2_c6_pass e he
  · exact certRowsW_18_5_2_c7_pass e he
  · exact certRowsW_18_5_2_c8_pass e he
  · exact certRowsW_18_5_2_c9_pass e he
  · exact certRowsW_18_5_2_c10_pass e he
  · exact certRowsW_18_5_2_c11_pass e he
  · exact certRowsW_18_5_2_c12_pass e he
  · exact certRowsW_18_5_2_c13_pass e he
  · exact certRowsW_18_5_2_c14_pass e he
  · exact certRowsW_18_5_2_c15_pass e he
  · exact certRowsW_18_41_16_c0_pass e he
  · exact certRowsW_18_41_16_c1_pass e he
  · exact certRowsW_18_41_16_c2_pass e he
  · exact certRowsW_18_41_16_c3_pass e he
  · exact certRowsW_18_41_16_c4_pass e he
  · exact certRowsW_18_41_16_c5_pass e he
  · exact certRowsW_18_41_16_c6_pass e he
  · exact certRowsW_18_41_16_c7_pass e he
  · exact certRowsW_18_41_16_c8_pass e he
  · exact certRowsW_18_41_16_c9_pass e he
  · exact certRowsW_18_41_16_c10_pass e he
  · exact certRowsW_18_41_16_c11_pass e he
  · exact certRowsW_18_41_16_c12_pass e he
  · exact certRowsW_18_41_16_c13_pass e he
  · exact certRowsW_18_41_16_c14_pass e he
  · exact certRowsW_18_41_16_c15_pass e he
  · exact certRowsW_18_41_16_c16_pass e he
  · exact certRowsW_18_43_16_c0_pass e he
  · exact certRowsW_18_43_16_c1_pass e he
  · exact certRowsW_18_43_16_c2_pass e he
  · exact certRowsW_18_43_16_c3_pass e he
  · exact certRowsW_18_43_16_c4_pass e he

def certTableW_18_g7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((43 : ℚ) / 16, certRowsW_18_43_16_c5),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c6),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c7),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c8),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c9),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c10),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c11),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c12),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c13),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c14),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c15),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c0),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c1),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c2),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c3),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c4),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c5),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c6),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c7),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c8),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c9),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c10),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c11),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c12),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c13),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c14),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c15),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c4)
]

theorem certTableW_18_g7_pass :
    ∀ p ∈ certTableW_18_g7, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_43_16_c5_pass e he
  · exact certRowsW_18_43_16_c6_pass e he
  · exact certRowsW_18_43_16_c7_pass e he
  · exact certRowsW_18_43_16_c8_pass e he
  · exact certRowsW_18_43_16_c9_pass e he
  · exact certRowsW_18_43_16_c10_pass e he
  · exact certRowsW_18_43_16_c11_pass e he
  · exact certRowsW_18_43_16_c12_pass e he
  · exact certRowsW_18_43_16_c13_pass e he
  · exact certRowsW_18_43_16_c14_pass e he
  · exact certRowsW_18_43_16_c15_pass e he
  · exact certRowsW_18_11_4_c0_pass e he
  · exact certRowsW_18_11_4_c1_pass e he
  · exact certRowsW_18_11_4_c2_pass e he
  · exact certRowsW_18_11_4_c3_pass e he
  · exact certRowsW_18_11_4_c4_pass e he
  · exact certRowsW_18_11_4_c5_pass e he
  · exact certRowsW_18_11_4_c6_pass e he
  · exact certRowsW_18_11_4_c7_pass e he
  · exact certRowsW_18_11_4_c8_pass e he
  · exact certRowsW_18_11_4_c9_pass e he
  · exact certRowsW_18_11_4_c10_pass e he
  · exact certRowsW_18_11_4_c11_pass e he
  · exact certRowsW_18_11_4_c12_pass e he
  · exact certRowsW_18_11_4_c13_pass e he
  · exact certRowsW_18_11_4_c14_pass e he
  · exact certRowsW_18_11_4_c15_pass e he
  · exact certRowsW_18_45_16_c0_pass e he
  · exact certRowsW_18_45_16_c1_pass e he
  · exact certRowsW_18_45_16_c2_pass e he
  · exact certRowsW_18_45_16_c3_pass e he
  · exact certRowsW_18_45_16_c4_pass e he

def certTableW_18_g8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((45 : ℚ) / 16, certRowsW_18_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c8),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c9),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c10),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c11),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c12),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c13),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c14),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c15),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c16),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c0),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c1),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c2),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c3),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c4),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c5),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c6),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c7),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c8),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c9),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c10),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c11),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c12),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c13),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c14),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c15),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c0),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c1),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c2),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c3)
]

theorem certTableW_18_g8_pass :
    ∀ p ∈ certTableW_18_g8, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_45_16_c5_pass e he
  · exact certRowsW_18_45_16_c6_pass e he
  · exact certRowsW_18_45_16_c7_pass e he
  · exact certRowsW_18_45_16_c8_pass e he
  · exact certRowsW_18_45_16_c9_pass e he
  · exact certRowsW_18_45_16_c10_pass e he
  · exact certRowsW_18_45_16_c11_pass e he
  · exact certRowsW_18_45_16_c12_pass e he
  · exact certRowsW_18_45_16_c13_pass e he
  · exact certRowsW_18_45_16_c14_pass e he
  · exact certRowsW_18_45_16_c15_pass e he
  · exact certRowsW_18_45_16_c16_pass e he
  · exact certRowsW_18_47_16_c0_pass e he
  · exact certRowsW_18_47_16_c1_pass e he
  · exact certRowsW_18_47_16_c2_pass e he
  · exact certRowsW_18_47_16_c3_pass e he
  · exact certRowsW_18_47_16_c4_pass e he
  · exact certRowsW_18_47_16_c5_pass e he
  · exact certRowsW_18_47_16_c6_pass e he
  · exact certRowsW_18_47_16_c7_pass e he
  · exact certRowsW_18_47_16_c8_pass e he
  · exact certRowsW_18_47_16_c9_pass e he
  · exact certRowsW_18_47_16_c10_pass e he
  · exact certRowsW_18_47_16_c11_pass e he
  · exact certRowsW_18_47_16_c12_pass e he
  · exact certRowsW_18_47_16_c13_pass e he
  · exact certRowsW_18_47_16_c14_pass e he
  · exact certRowsW_18_47_16_c15_pass e he
  · exact certRowsW_18_49_16_c0_pass e he
  · exact certRowsW_18_49_16_c1_pass e he
  · exact certRowsW_18_49_16_c2_pass e he
  · exact certRowsW_18_49_16_c3_pass e he

def certTableW_18_g9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((49 : ℚ) / 16, certRowsW_18_49_16_c4),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c5),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c6),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c7),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c8),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c9),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c10),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c11),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c12),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c13),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c14),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c15),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c0),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c1),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c2),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c3),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c4),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c5),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c6),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c7),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c8),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c9),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c10),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c11),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c12),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c13),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c14),
  ((25 : ℚ) / 8, certRowsW_18_25_8_c15),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c0),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c1),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c2),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c3)
]

theorem certTableW_18_g9_pass :
    ∀ p ∈ certTableW_18_g9, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_49_16_c4_pass e he
  · exact certRowsW_18_49_16_c5_pass e he
  · exact certRowsW_18_49_16_c6_pass e he
  · exact certRowsW_18_49_16_c7_pass e he
  · exact certRowsW_18_49_16_c8_pass e he
  · exact certRowsW_18_49_16_c9_pass e he
  · exact certRowsW_18_49_16_c10_pass e he
  · exact certRowsW_18_49_16_c11_pass e he
  · exact certRowsW_18_49_16_c12_pass e he
  · exact certRowsW_18_49_16_c13_pass e he
  · exact certRowsW_18_49_16_c14_pass e he
  · exact certRowsW_18_49_16_c15_pass e he
  · exact certRowsW_18_25_8_c0_pass e he
  · exact certRowsW_18_25_8_c1_pass e he
  · exact certRowsW_18_25_8_c2_pass e he
  · exact certRowsW_18_25_8_c3_pass e he
  · exact certRowsW_18_25_8_c4_pass e he
  · exact certRowsW_18_25_8_c5_pass e he
  · exact certRowsW_18_25_8_c6_pass e he
  · exact certRowsW_18_25_8_c7_pass e he
  · exact certRowsW_18_25_8_c8_pass e he
  · exact certRowsW_18_25_8_c9_pass e he
  · exact certRowsW_18_25_8_c10_pass e he
  · exact certRowsW_18_25_8_c11_pass e he
  · exact certRowsW_18_25_8_c12_pass e he
  · exact certRowsW_18_25_8_c13_pass e he
  · exact certRowsW_18_25_8_c14_pass e he
  · exact certRowsW_18_25_8_c15_pass e he
  · exact certRowsW_18_51_16_c0_pass e he
  · exact certRowsW_18_51_16_c1_pass e he
  · exact certRowsW_18_51_16_c2_pass e he
  · exact certRowsW_18_51_16_c3_pass e he

def certTableW_18_g10 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((51 : ℚ) / 16, certRowsW_18_51_16_c4),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c5),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c6),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c7),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c8),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c9),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c10),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c11),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c12),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c13),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c14),
  ((51 : ℚ) / 16, certRowsW_18_51_16_c15),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c1),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c2),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c3),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c4),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c5),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c6),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c7),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c8),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c9),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c10),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c11),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c12),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c13),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c14),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c0),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c1),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c2),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c3),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c4)
]

theorem certTableW_18_g10_pass :
    ∀ p ∈ certTableW_18_g10, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_51_16_c4_pass e he
  · exact certRowsW_18_51_16_c5_pass e he
  · exact certRowsW_18_51_16_c6_pass e he
  · exact certRowsW_18_51_16_c7_pass e he
  · exact certRowsW_18_51_16_c8_pass e he
  · exact certRowsW_18_51_16_c9_pass e he
  · exact certRowsW_18_51_16_c10_pass e he
  · exact certRowsW_18_51_16_c11_pass e he
  · exact certRowsW_18_51_16_c12_pass e he
  · exact certRowsW_18_51_16_c13_pass e he
  · exact certRowsW_18_51_16_c14_pass e he
  · exact certRowsW_18_51_16_c15_pass e he
  · exact certRowsW_18_13_4_c0_pass e he
  · exact certRowsW_18_13_4_c1_pass e he
  · exact certRowsW_18_13_4_c2_pass e he
  · exact certRowsW_18_13_4_c3_pass e he
  · exact certRowsW_18_13_4_c4_pass e he
  · exact certRowsW_18_13_4_c5_pass e he
  · exact certRowsW_18_13_4_c6_pass e he
  · exact certRowsW_18_13_4_c7_pass e he
  · exact certRowsW_18_13_4_c8_pass e he
  · exact certRowsW_18_13_4_c9_pass e he
  · exact certRowsW_18_13_4_c10_pass e he
  · exact certRowsW_18_13_4_c11_pass e he
  · exact certRowsW_18_13_4_c12_pass e he
  · exact certRowsW_18_13_4_c13_pass e he
  · exact certRowsW_18_13_4_c14_pass e he
  · exact certRowsW_18_53_16_c0_pass e he
  · exact certRowsW_18_53_16_c1_pass e he
  · exact certRowsW_18_53_16_c2_pass e he
  · exact certRowsW_18_53_16_c3_pass e he
  · exact certRowsW_18_53_16_c4_pass e he

def certTableW_18_g11 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((53 : ℚ) / 16, certRowsW_18_53_16_c5),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c6),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c7),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c8),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c9),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c10),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c11),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c12),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c13),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c14),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c0),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c1),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c2),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c3),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c4),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c5),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c6),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c7),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c8),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c9),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c10),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c11),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c12),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c13),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c14),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c0),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c1),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c2),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c3),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c4),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c5),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c6)
]

theorem certTableW_18_g11_pass :
    ∀ p ∈ certTableW_18_g11, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_53_16_c5_pass e he
  · exact certRowsW_18_53_16_c6_pass e he
  · exact certRowsW_18_53_16_c7_pass e he
  · exact certRowsW_18_53_16_c8_pass e he
  · exact certRowsW_18_53_16_c9_pass e he
  · exact certRowsW_18_53_16_c10_pass e he
  · exact certRowsW_18_53_16_c11_pass e he
  · exact certRowsW_18_53_16_c12_pass e he
  · exact certRowsW_18_53_16_c13_pass e he
  · exact certRowsW_18_53_16_c14_pass e he
  · exact certRowsW_18_27_8_c0_pass e he
  · exact certRowsW_18_27_8_c1_pass e he
  · exact certRowsW_18_27_8_c2_pass e he
  · exact certRowsW_18_27_8_c3_pass e he
  · exact certRowsW_18_27_8_c4_pass e he
  · exact certRowsW_18_27_8_c5_pass e he
  · exact certRowsW_18_27_8_c6_pass e he
  · exact certRowsW_18_27_8_c7_pass e he
  · exact certRowsW_18_27_8_c8_pass e he
  · exact certRowsW_18_27_8_c9_pass e he
  · exact certRowsW_18_27_8_c10_pass e he
  · exact certRowsW_18_27_8_c11_pass e he
  · exact certRowsW_18_27_8_c12_pass e he
  · exact certRowsW_18_27_8_c13_pass e he
  · exact certRowsW_18_27_8_c14_pass e he
  · exact certRowsW_18_55_16_c0_pass e he
  · exact certRowsW_18_55_16_c1_pass e he
  · exact certRowsW_18_55_16_c2_pass e he
  · exact certRowsW_18_55_16_c3_pass e he
  · exact certRowsW_18_55_16_c4_pass e he
  · exact certRowsW_18_55_16_c5_pass e he
  · exact certRowsW_18_55_16_c6_pass e he

def certTableW_18_g12 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((55 : ℚ) / 16, certRowsW_18_55_16_c7),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c8),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c9),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c10),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c11),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c12),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c13),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c14),
  ((55 : ℚ) / 16, certRowsW_18_55_16_c15),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c0),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c1),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c2),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c3),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c4),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c5),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c6),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c7),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c8),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c9),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c10),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c11),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c12),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c13),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c14),
  ((57 : ℚ) / 16, certRowsW_18_57_16_c15),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c0),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c1),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c2),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c3),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c4),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c5),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c6)
]

theorem certTableW_18_g12_pass :
    ∀ p ∈ certTableW_18_g12, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_55_16_c7_pass e he
  · exact certRowsW_18_55_16_c8_pass e he
  · exact certRowsW_18_55_16_c9_pass e he
  · exact certRowsW_18_55_16_c10_pass e he
  · exact certRowsW_18_55_16_c11_pass e he
  · exact certRowsW_18_55_16_c12_pass e he
  · exact certRowsW_18_55_16_c13_pass e he
  · exact certRowsW_18_55_16_c14_pass e he
  · exact certRowsW_18_55_16_c15_pass e he
  · exact certRowsW_18_57_16_c0_pass e he
  · exact certRowsW_18_57_16_c1_pass e he
  · exact certRowsW_18_57_16_c2_pass e he
  · exact certRowsW_18_57_16_c3_pass e he
  · exact certRowsW_18_57_16_c4_pass e he
  · exact certRowsW_18_57_16_c5_pass e he
  · exact certRowsW_18_57_16_c6_pass e he
  · exact certRowsW_18_57_16_c7_pass e he
  · exact certRowsW_18_57_16_c8_pass e he
  · exact certRowsW_18_57_16_c9_pass e he
  · exact certRowsW_18_57_16_c10_pass e he
  · exact certRowsW_18_57_16_c11_pass e he
  · exact certRowsW_18_57_16_c12_pass e he
  · exact certRowsW_18_57_16_c13_pass e he
  · exact certRowsW_18_57_16_c14_pass e he
  · exact certRowsW_18_57_16_c15_pass e he
  · exact certRowsW_18_15_4_c0_pass e he
  · exact certRowsW_18_15_4_c1_pass e he
  · exact certRowsW_18_15_4_c2_pass e he
  · exact certRowsW_18_15_4_c3_pass e he
  · exact certRowsW_18_15_4_c4_pass e he
  · exact certRowsW_18_15_4_c5_pass e he
  · exact certRowsW_18_15_4_c6_pass e he

def certTableW_18_g13 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((15 : ℚ) / 4, certRowsW_18_15_4_c7),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c8),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c9),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c10),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c11),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c12),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c13),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c0),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c1),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c2),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c3),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c4),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c5),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c6),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c7),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c8),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c9),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c10),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c11),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c12),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c13),
  ((61 : ℚ) / 16, certRowsW_18_61_16_c14),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c0),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c1),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c2),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c3),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c4),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c5),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c6),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c7),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c8),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c9)
]

theorem certTableW_18_g13_pass :
    ∀ p ∈ certTableW_18_g13, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_15_4_c7_pass e he
  · exact certRowsW_18_15_4_c8_pass e he
  · exact certRowsW_18_15_4_c9_pass e he
  · exact certRowsW_18_15_4_c10_pass e he
  · exact certRowsW_18_15_4_c11_pass e he
  · exact certRowsW_18_15_4_c12_pass e he
  · exact certRowsW_18_15_4_c13_pass e he
  · exact certRowsW_18_61_16_c0_pass e he
  · exact certRowsW_18_61_16_c1_pass e he
  · exact certRowsW_18_61_16_c2_pass e he
  · exact certRowsW_18_61_16_c3_pass e he
  · exact certRowsW_18_61_16_c4_pass e he
  · exact certRowsW_18_61_16_c5_pass e he
  · exact certRowsW_18_61_16_c6_pass e he
  · exact certRowsW_18_61_16_c7_pass e he
  · exact certRowsW_18_61_16_c8_pass e he
  · exact certRowsW_18_61_16_c9_pass e he
  · exact certRowsW_18_61_16_c10_pass e he
  · exact certRowsW_18_61_16_c11_pass e he
  · exact certRowsW_18_61_16_c12_pass e he
  · exact certRowsW_18_61_16_c13_pass e he
  · exact certRowsW_18_61_16_c14_pass e he
  · exact certRowsW_18_31_8_c0_pass e he
  · exact certRowsW_18_31_8_c1_pass e he
  · exact certRowsW_18_31_8_c2_pass e he
  · exact certRowsW_18_31_8_c3_pass e he
  · exact certRowsW_18_31_8_c4_pass e he
  · exact certRowsW_18_31_8_c5_pass e he
  · exact certRowsW_18_31_8_c6_pass e he
  · exact certRowsW_18_31_8_c7_pass e he
  · exact certRowsW_18_31_8_c8_pass e he
  · exact certRowsW_18_31_8_c9_pass e he

def certTableW_18_g14 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((31 : ℚ) / 8, certRowsW_18_31_8_c10),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c11),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c12),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c13),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c14),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c0),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c1),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c2),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c3),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c4),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c5),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c6),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c7),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c8),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c9),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c10),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c11),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c12),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c13),
  ((63 : ℚ) / 16, certRowsW_18_63_16_c14),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c0),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c1),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c2),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c3),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c4),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c5),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c6),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c7),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c8),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c9),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c10),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c11)
]

theorem certTableW_18_g14_pass :
    ∀ p ∈ certTableW_18_g14, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_31_8_c10_pass e he
  · exact certRowsW_18_31_8_c11_pass e he
  · exact certRowsW_18_31_8_c12_pass e he
  · exact certRowsW_18_31_8_c13_pass e he
  · exact certRowsW_18_31_8_c14_pass e he
  · exact certRowsW_18_63_16_c0_pass e he
  · exact certRowsW_18_63_16_c1_pass e he
  · exact certRowsW_18_63_16_c2_pass e he
  · exact certRowsW_18_63_16_c3_pass e he
  · exact certRowsW_18_63_16_c4_pass e he
  · exact certRowsW_18_63_16_c5_pass e he
  · exact certRowsW_18_63_16_c6_pass e he
  · exact certRowsW_18_63_16_c7_pass e he
  · exact certRowsW_18_63_16_c8_pass e he
  · exact certRowsW_18_63_16_c9_pass e he
  · exact certRowsW_18_63_16_c10_pass e he
  · exact certRowsW_18_63_16_c11_pass e he
  · exact certRowsW_18_63_16_c12_pass e he
  · exact certRowsW_18_63_16_c13_pass e he
  · exact certRowsW_18_63_16_c14_pass e he
  · exact certRowsW_18_69_16_c0_pass e he
  · exact certRowsW_18_69_16_c1_pass e he
  · exact certRowsW_18_69_16_c2_pass e he
  · exact certRowsW_18_69_16_c3_pass e he
  · exact certRowsW_18_69_16_c4_pass e he
  · exact certRowsW_18_69_16_c5_pass e he
  · exact certRowsW_18_69_16_c6_pass e he
  · exact certRowsW_18_69_16_c7_pass e he
  · exact certRowsW_18_69_16_c8_pass e he
  · exact certRowsW_18_69_16_c9_pass e he
  · exact certRowsW_18_69_16_c10_pass e he
  · exact certRowsW_18_69_16_c11_pass e he

def certTableW_18_g15 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((69 : ℚ) / 16, certRowsW_18_69_16_c12),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c13),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c14),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c0),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c1),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c2),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c3),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c4),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c5),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c6),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c7),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c8),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c9),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c10),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c11),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c12),
  ((75 : ℚ) / 16, certRowsW_18_75_16_c13),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c0),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c1),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c2),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c3),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c4),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c5),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c6),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c7),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c8),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c9),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c10),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c11),
  ((85 : ℚ) / 16, certRowsW_18_85_16_c12),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c1)
]

theorem certTableW_18_g15_pass :
    ∀ p ∈ certTableW_18_g15, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_69_16_c12_pass e he
  · exact certRowsW_18_69_16_c13_pass e he
  · exact certRowsW_18_69_16_c14_pass e he
  · exact certRowsW_18_75_16_c0_pass e he
  · exact certRowsW_18_75_16_c1_pass e he
  · exact certRowsW_18_75_16_c2_pass e he
  · exact certRowsW_18_75_16_c3_pass e he
  · exact certRowsW_18_75_16_c4_pass e he
  · exact certRowsW_18_75_16_c5_pass e he
  · exact certRowsW_18_75_16_c6_pass e he
  · exact certRowsW_18_75_16_c7_pass e he
  · exact certRowsW_18_75_16_c8_pass e he
  · exact certRowsW_18_75_16_c9_pass e he
  · exact certRowsW_18_75_16_c10_pass e he
  · exact certRowsW_18_75_16_c11_pass e he
  · exact certRowsW_18_75_16_c12_pass e he
  · exact certRowsW_18_75_16_c13_pass e he
  · exact certRowsW_18_85_16_c0_pass e he
  · exact certRowsW_18_85_16_c1_pass e he
  · exact certRowsW_18_85_16_c2_pass e he
  · exact certRowsW_18_85_16_c3_pass e he
  · exact certRowsW_18_85_16_c4_pass e he
  · exact certRowsW_18_85_16_c5_pass e he
  · exact certRowsW_18_85_16_c6_pass e he
  · exact certRowsW_18_85_16_c7_pass e he
  · exact certRowsW_18_85_16_c8_pass e he
  · exact certRowsW_18_85_16_c9_pass e he
  · exact certRowsW_18_85_16_c10_pass e he
  · exact certRowsW_18_85_16_c11_pass e he
  · exact certRowsW_18_85_16_c12_pass e he
  · exact certRowsW_18_11_2_c0_pass e he
  · exact certRowsW_18_11_2_c1_pass e he

def certTableW_18_g16 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((11 : ℚ) / 2, certRowsW_18_11_2_c2),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c3),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c4),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c5),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c6),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c7),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c8),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c9),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c10),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c11),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c12),
  ((6 : ℚ), certRowsW_18_6_1_c0),
  ((6 : ℚ), certRowsW_18_6_1_c1),
  ((6 : ℚ), certRowsW_18_6_1_c2),
  ((6 : ℚ), certRowsW_18_6_1_c3),
  ((6 : ℚ), certRowsW_18_6_1_c4),
  ((6 : ℚ), certRowsW_18_6_1_c5),
  ((6 : ℚ), certRowsW_18_6_1_c6),
  ((6 : ℚ), certRowsW_18_6_1_c7),
  ((6 : ℚ), certRowsW_18_6_1_c8),
  ((6 : ℚ), certRowsW_18_6_1_c9),
  ((6 : ℚ), certRowsW_18_6_1_c10),
  ((6 : ℚ), certRowsW_18_6_1_c11),
  ((6 : ℚ), certRowsW_18_6_1_c12),
  ((7 : ℚ), certRowsW_18_7_1_c0),
  ((7 : ℚ), certRowsW_18_7_1_c1),
  ((7 : ℚ), certRowsW_18_7_1_c2),
  ((7 : ℚ), certRowsW_18_7_1_c3),
  ((7 : ℚ), certRowsW_18_7_1_c4),
  ((7 : ℚ), certRowsW_18_7_1_c5),
  ((7 : ℚ), certRowsW_18_7_1_c6),
  ((7 : ℚ), certRowsW_18_7_1_c7)
]

theorem certTableW_18_g16_pass :
    ∀ p ∈ certTableW_18_g16, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_11_2_c2_pass e he
  · exact certRowsW_18_11_2_c3_pass e he
  · exact certRowsW_18_11_2_c4_pass e he
  · exact certRowsW_18_11_2_c5_pass e he
  · exact certRowsW_18_11_2_c6_pass e he
  · exact certRowsW_18_11_2_c7_pass e he
  · exact certRowsW_18_11_2_c8_pass e he
  · exact certRowsW_18_11_2_c9_pass e he
  · exact certRowsW_18_11_2_c10_pass e he
  · exact certRowsW_18_11_2_c11_pass e he
  · exact certRowsW_18_11_2_c12_pass e he
  · exact certRowsW_18_6_1_c0_pass e he
  · exact certRowsW_18_6_1_c1_pass e he
  · exact certRowsW_18_6_1_c2_pass e he
  · exact certRowsW_18_6_1_c3_pass e he
  · exact certRowsW_18_6_1_c4_pass e he
  · exact certRowsW_18_6_1_c5_pass e he
  · exact certRowsW_18_6_1_c6_pass e he
  · exact certRowsW_18_6_1_c7_pass e he
  · exact certRowsW_18_6_1_c8_pass e he
  · exact certRowsW_18_6_1_c9_pass e he
  · exact certRowsW_18_6_1_c10_pass e he
  · exact certRowsW_18_6_1_c11_pass e he
  · exact certRowsW_18_6_1_c12_pass e he
  · exact certRowsW_18_7_1_c0_pass e he
  · exact certRowsW_18_7_1_c1_pass e he
  · exact certRowsW_18_7_1_c2_pass e he
  · exact certRowsW_18_7_1_c3_pass e he
  · exact certRowsW_18_7_1_c4_pass e he
  · exact certRowsW_18_7_1_c5_pass e he
  · exact certRowsW_18_7_1_c6_pass e he
  · exact certRowsW_18_7_1_c7_pass e he

def certTableW_18_g17 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((7 : ℚ), certRowsW_18_7_1_c8),
  ((7 : ℚ), certRowsW_18_7_1_c9),
  ((9 : ℚ), certRowsW_18_9_1_c0),
  ((9 : ℚ), certRowsW_18_9_1_c1),
  ((9 : ℚ), certRowsW_18_9_1_c2),
  ((9 : ℚ), certRowsW_18_9_1_c3),
  ((9 : ℚ), certRowsW_18_9_1_c4),
  ((9 : ℚ), certRowsW_18_9_1_c5),
  ((9 : ℚ), certRowsW_18_9_1_c6),
  ((9 : ℚ), certRowsW_18_9_1_c7),
  ((9 : ℚ), certRowsW_18_9_1_c8),
  ((9 : ℚ), certRowsW_18_9_1_c9),
  ((9 : ℚ), certRowsW_18_9_1_c10),
  ((9 : ℚ), certRowsW_18_9_1_c11),
  ((9 : ℚ), certRowsW_18_9_1_c12),
  ((9 : ℚ), certRowsW_18_9_1_c13),
  ((9 : ℚ), certRowsW_18_9_1_c14),
  ((9 : ℚ), certRowsW_18_9_1_c15),
  ((9 : ℚ), certRowsW_18_9_1_c16),
  ((9 : ℚ), certRowsW_18_9_1_c17),
  ((9 : ℚ), certRowsW_18_9_1_c18),
  ((9 : ℚ), certRowsW_18_9_1_c19)
]

theorem certTableW_18_g17_pass :
    ∀ p ∈ certTableW_18_g17, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g17, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_7_1_c8_pass e he
  · exact certRowsW_18_7_1_c9_pass e he
  · exact certRowsW_18_9_1_c0_pass e he
  · exact certRowsW_18_9_1_c1_pass e he
  · exact certRowsW_18_9_1_c2_pass e he
  · exact certRowsW_18_9_1_c3_pass e he
  · exact certRowsW_18_9_1_c4_pass e he
  · exact certRowsW_18_9_1_c5_pass e he
  · exact certRowsW_18_9_1_c6_pass e he
  · exact certRowsW_18_9_1_c7_pass e he
  · exact certRowsW_18_9_1_c8_pass e he
  · exact certRowsW_18_9_1_c9_pass e he
  · exact certRowsW_18_9_1_c10_pass e he
  · exact certRowsW_18_9_1_c11_pass e he
  · exact certRowsW_18_9_1_c12_pass e he
  · exact certRowsW_18_9_1_c13_pass e he
  · exact certRowsW_18_9_1_c14_pass e he
  · exact certRowsW_18_9_1_c15_pass e he
  · exact certRowsW_18_9_1_c16_pass e he
  · exact certRowsW_18_9_1_c17_pass e he
  · exact certRowsW_18_9_1_c18_pass e he
  · exact certRowsW_18_9_1_c19_pass e he

def certTableW_18 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) :=
  certTableW_18_g0 ++ (certTableW_18_g1 ++ (certTableW_18_g2 ++ (certTableW_18_g3 ++ (certTableW_18_g4 ++ (certTableW_18_g5 ++ (certTableW_18_g6 ++ (certTableW_18_g7 ++ (certTableW_18_g8 ++ (certTableW_18_g9 ++ (certTableW_18_g10 ++ (certTableW_18_g11 ++ (certTableW_18_g12 ++ (certTableW_18_g13 ++ (certTableW_18_g14 ++ (certTableW_18_g15 ++ (certTableW_18_g16 ++ (certTableW_18_g17)))))))))))))))))

theorem certTableW_18_pass :
    ∀ p ∈ certTableW_18, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  unfold certTableW_18 at hp
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g0_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g1_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g2_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g3_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g4_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g5_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g6_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g7_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g8_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g9_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g10_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g11_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g12_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g13_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g14_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g15_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_18_g16_pass p hp_g e he
  exact certTableW_18_g17_pass p hp e he

/-! ## Per-Slice Tables (`n = 18`) -/

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 13/8`, `M = 2048`. -/
def tableRppW_18_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1188), (18, 3, 1, 1188),
   (18, 3, 2, 844), (18, 4, 0, 1234), (18, 4, 1, 1234), (18, 4, 2, 1234), (18, 4, 3, 932),
   (18, 5, 0, 1238), (18, 5, 1, 1238), (18, 5, 2, 1238), (18, 5, 3, 1238), (18, 5, 4, 978),
   (18, 6, 0, 1210), (18, 6, 1, 1210), (18, 6, 2, 1210), (18, 6, 3, 1210), (18, 6, 4, 1210),
   (18, 6, 5, 982), (18, 7, 0, 1156), (18, 7, 1, 1156), (18, 7, 2, 1156), (18, 7, 3, 1156),
   (18, 7, 4, 1156), (18, 7, 5, 1156), (18, 7, 6, 954), (18, 8, 0, 1080), (18, 8, 1, 1080),
   (18, 8, 2, 1080), (18, 8, 3, 1080), (18, 8, 4, 1080), (18, 8, 5, 1080), (18, 8, 6, 1080),
   (18, 8, 7, 900), (18, 9, 0, 988), (18, 9, 1, 988), (18, 9, 2, 988), (18, 9, 3, 988),
   (18, 9, 4, 988), (18, 9, 5, 988), (18, 9, 6, 988), (18, 9, 7, 988), (18, 9, 8, 824),
   (18, 10, 0, 882), (18, 10, 1, 882), (18, 10, 2, 882), (18, 10, 3, 882), (18, 10, 4, 882),
   (18, 10, 5, 882), (18, 10, 6, 882), (18, 10, 7, 882), (18, 10, 8, 882), (18, 10, 9, 732),
   (18, 11, 0, 765), (18, 11, 1, 765), (18, 11, 2, 765), (18, 11, 3, 765), (18, 11, 4, 765),
   (18, 11, 5, 765), (18, 11, 6, 765), (18, 11, 7, 765), (18, 11, 8, 765), (18, 11, 9, 765),
   (18, 11, 10, 626), (18, 12, 0, 641), (18, 12, 1, 641), (18, 12, 2, 641), (18, 12, 3, 641),
   (18, 12, 4, 641), (18, 12, 5, 641), (18, 12, 6, 641), (18, 12, 7, 641), (18, 12, 8, 641),
   (18, 12, 9, 641), (18, 12, 10, 641), (18, 12, 11, 509), (18, 13, 0, 511), (18, 13, 1, 511),
   (18, 13, 2, 511), (18, 13, 3, 511), (18, 13, 4, 511), (18, 13, 5, 511), (18, 13, 6, 511),
   (18, 13, 7, 511), (18, 13, 8, 511), (18, 13, 9, 511), (18, 13, 10, 511), (18, 13, 11, 511),
   (18, 13, 12, 385), (18, 14, 0, 380), (18, 14, 1, 380), (18, 14, 2, 380), (18, 14, 3, 380),
   (18, 14, 4, 380), (18, 14, 5, 380), (18, 14, 6, 380), (18, 14, 7, 380), (18, 14, 8, 380),
   (18, 14, 9, 380), (18, 14, 10, 380), (18, 14, 11, 380), (18, 14, 12, 380), (18, 14, 13, 255),
   (18, 15, 0, 251), (18, 15, 1, 251), (18, 15, 2, 251), (18, 15, 3, 251), (18, 15, 4, 251),
   (18, 15, 5, 251), (18, 15, 6, 251), (18, 15, 7, 251), (18, 15, 8, 251), (18, 15, 9, 251),
   (18, 15, 10, 251), (18, 15, 11, 251), (18, 15, 12, 251), (18, 15, 13, 208), (18, 15, 14, 124),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 74), (18, 16, 12, 74), (18, 16, 13, 62), (18, 16, 14, 40)]

theorem tableRppW_18_13_8_pass :
    ∀ e ∈ tableRppW_18_13_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 7/4`, `M = 2048`. -/
def tableRppW_18_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1182), (18, 3, 1, 1182),
   (18, 3, 2, 844), (18, 4, 0, 1228), (18, 4, 1, 1228), (18, 4, 2, 1228), (18, 4, 3, 926),
   (18, 5, 0, 1232), (18, 5, 1, 1232), (18, 5, 2, 1232), (18, 5, 3, 1232), (18, 5, 4, 972),
   (18, 6, 0, 1204), (18, 6, 1, 1204), (18, 6, 2, 1204), (18, 6, 3, 1204), (18, 6, 4, 1204),
   (18, 6, 5, 976), (18, 7, 0, 1149), (18, 7, 1, 1149), (18, 7, 2, 1149), (18, 7, 3, 1149),
   (18, 7, 4, 1149), (18, 7, 5, 1149), (18, 7, 6, 948), (18, 8, 0, 1074), (18, 8, 1, 1074),
   (18, 8, 2, 1074), (18, 8, 3, 1074), (18, 8, 4, 1074), (18, 8, 5, 1074), (18, 8, 6, 1074),
   (18, 8, 7, 893), (18, 9, 0, 982), (18, 9, 1, 982), (18, 9, 2, 982), (18, 9, 3, 982),
   (18, 9, 4, 982), (18, 9, 5, 982), (18, 9, 6, 982), (18, 9, 7, 982), (18, 9, 8, 818),
   (18, 10, 0, 876), (18, 10, 1, 876), (18, 10, 2, 876), (18, 10, 3, 876), (18, 10, 4, 876),
   (18, 10, 5, 876), (18, 10, 6, 876), (18, 10, 7, 876), (18, 10, 8, 876), (18, 10, 9, 726),
   (18, 11, 0, 760), (18, 11, 1, 760), (18, 11, 2, 760), (18, 11, 3, 760), (18, 11, 4, 760),
   (18, 11, 5, 760), (18, 11, 6, 760), (18, 11, 7, 760), (18, 11, 8, 760), (18, 11, 9, 760),
   (18, 11, 10, 620), (18, 12, 0, 635), (18, 12, 1, 635), (18, 12, 2, 635), (18, 12, 3, 635),
   (18, 12, 4, 635), (18, 12, 5, 635), (18, 12, 6, 635), (18, 12, 7, 635), (18, 12, 8, 635),
   (18, 12, 9, 635), (18, 12, 10, 635), (18, 12, 11, 504), (18, 13, 0, 506), (18, 13, 1, 506),
   (18, 13, 2, 506), (18, 13, 3, 506), (18, 13, 4, 506), (18, 13, 5, 506), (18, 13, 6, 506),
   (18, 13, 7, 506), (18, 13, 8, 506), (18, 13, 9, 506), (18, 13, 10, 506), (18, 13, 11, 506),
   (18, 13, 12, 379), (18, 14, 0, 375), (18, 14, 1, 375), (18, 14, 2, 375), (18, 14, 3, 375),
   (18, 14, 4, 375), (18, 14, 5, 375), (18, 14, 6, 375), (18, 14, 7, 375), (18, 14, 8, 375),
   (18, 14, 9, 375), (18, 14, 10, 375), (18, 14, 11, 375), (18, 14, 12, 375), (18, 14, 13, 250),
   (18, 15, 0, 247), (18, 15, 1, 247), (18, 15, 2, 247), (18, 15, 3, 247), (18, 15, 4, 247),
   (18, 15, 5, 247), (18, 15, 6, 247), (18, 15, 7, 247), (18, 15, 8, 247), (18, 15, 9, 247),
   (18, 15, 10, 247), (18, 15, 11, 247), (18, 15, 12, 247), (18, 15, 13, 204), (18, 15, 14, 119),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 74), (18, 16, 12, 73), (18, 16, 13, 59), (18, 16, 14, 36)]

theorem tableRppW_18_7_4_pass :
    ∀ e ∈ tableRppW_18_7_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 15/8`, `M = 2048`. -/
def tableRppW_18_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1177), (18, 3, 1, 1177),
   (18, 3, 2, 844), (18, 4, 0, 1222), (18, 4, 1, 1222), (18, 4, 2, 1222), (18, 4, 3, 921),
   (18, 5, 0, 1226), (18, 5, 1, 1226), (18, 5, 2, 1226), (18, 5, 3, 1226), (18, 5, 4, 966),
   (18, 6, 0, 1198), (18, 6, 1, 1198), (18, 6, 2, 1198), (18, 6, 3, 1198), (18, 6, 4, 1198),
   (18, 6, 5, 970), (18, 7, 0, 1143), (18, 7, 1, 1143), (18, 7, 2, 1143), (18, 7, 3, 1143),
   (18, 7, 4, 1143), (18, 7, 5, 1143), (18, 7, 6, 942), (18, 8, 0, 1068), (18, 8, 1, 1068),
   (18, 8, 2, 1068), (18, 8, 3, 1068), (18, 8, 4, 1068), (18, 8, 5, 1068), (18, 8, 6, 1068),
   (18, 8, 7, 887), (18, 9, 0, 976), (18, 9, 1, 976), (18, 9, 2, 976), (18, 9, 3, 976),
   (18, 9, 4, 976), (18, 9, 5, 976), (18, 9, 6, 976), (18, 9, 7, 976), (18, 9, 8, 812),
   (18, 10, 0, 870), (18, 10, 1, 870), (18, 10, 2, 870), (18, 10, 3, 870), (18, 10, 4, 870),
   (18, 10, 5, 870), (18, 10, 6, 870), (18, 10, 7, 870), (18, 10, 8, 870), (18, 10, 9, 720),
   (18, 11, 0, 754), (18, 11, 1, 754), (18, 11, 2, 754), (18, 11, 3, 754), (18, 11, 4, 754),
   (18, 11, 5, 754), (18, 11, 6, 754), (18, 11, 7, 754), (18, 11, 8, 754), (18, 11, 9, 754),
   (18, 11, 10, 614), (18, 12, 0, 630), (18, 12, 1, 630), (18, 12, 2, 630), (18, 12, 3, 630),
   (18, 12, 4, 630), (18, 12, 5, 630), (18, 12, 6, 630), (18, 12, 7, 630), (18, 12, 8, 630),
   (18, 12, 9, 630), (18, 12, 10, 630), (18, 12, 11, 498), (18, 13, 0, 501), (18, 13, 1, 501),
   (18, 13, 2, 501), (18, 13, 3, 501), (18, 13, 4, 501), (18, 13, 5, 501), (18, 13, 6, 501),
   (18, 13, 7, 501), (18, 13, 8, 501), (18, 13, 9, 501), (18, 13, 10, 501), (18, 13, 11, 501),
   (18, 13, 12, 374), (18, 14, 0, 371), (18, 14, 1, 371), (18, 14, 2, 371), (18, 14, 3, 371),
   (18, 14, 4, 371), (18, 14, 5, 371), (18, 14, 6, 371), (18, 14, 7, 371), (18, 14, 8, 371),
   (18, 14, 9, 371), (18, 14, 10, 371), (18, 14, 11, 371), (18, 14, 12, 371), (18, 14, 13, 245),
   (18, 15, 0, 244), (18, 15, 1, 244), (18, 15, 2, 244), (18, 15, 3, 244), (18, 15, 4, 244),
   (18, 15, 5, 244), (18, 15, 6, 244), (18, 15, 7, 244), (18, 15, 8, 244), (18, 15, 9, 244),
   (18, 15, 10, 244), (18, 15, 11, 244), (18, 15, 12, 244), (18, 15, 13, 200), (18, 15, 14, 115),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 74), (18, 16, 12, 70), (18, 16, 13, 56), (18, 16, 14, 33)]

theorem tableRppW_18_15_8_pass :
    ∀ e ∈ tableRppW_18_15_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 2/1`, `M = 2048`. -/
def tableRppW_18_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1172), (18, 3, 1, 1172),
   (18, 3, 2, 844), (18, 4, 0, 1217), (18, 4, 1, 1217), (18, 4, 2, 1217), (18, 4, 3, 916),
   (18, 5, 0, 1221), (18, 5, 1, 1221), (18, 5, 2, 1221), (18, 5, 3, 1221), (18, 5, 4, 961),
   (18, 6, 0, 1192), (18, 6, 1, 1192), (18, 6, 2, 1192), (18, 6, 3, 1192), (18, 6, 4, 1192),
   (18, 6, 5, 965), (18, 7, 0, 1138), (18, 7, 1, 1138), (18, 7, 2, 1138), (18, 7, 3, 1138),
   (18, 7, 4, 1138), (18, 7, 5, 1138), (18, 7, 6, 936), (18, 8, 0, 1062), (18, 8, 1, 1062),
   (18, 8, 2, 1062), (18, 8, 3, 1062), (18, 8, 4, 1062), (18, 8, 5, 1062), (18, 8, 6, 1062),
   (18, 8, 7, 882), (18, 9, 0, 970), (18, 9, 1, 970), (18, 9, 2, 970), (18, 9, 3, 970),
   (18, 9, 4, 970), (18, 9, 5, 970), (18, 9, 6, 970), (18, 9, 7, 970), (18, 9, 8, 806),
   (18, 10, 0, 865), (18, 10, 1, 865), (18, 10, 2, 865), (18, 10, 3, 865), (18, 10, 4, 865),
   (18, 10, 5, 865), (18, 10, 6, 865), (18, 10, 7, 865), (18, 10, 8, 865), (18, 10, 9, 714),
   (18, 11, 0, 749), (18, 11, 1, 749), (18, 11, 2, 749), (18, 11, 3, 749), (18, 11, 4, 749),
   (18, 11, 5, 749), (18, 11, 6, 749), (18, 11, 7, 749), (18, 11, 8, 749), (18, 11, 9, 749),
   (18, 11, 10, 609), (18, 12, 0, 625), (18, 12, 1, 625), (18, 12, 2, 625), (18, 12, 3, 625),
   (18, 12, 4, 625), (18, 12, 5, 625), (18, 12, 6, 625), (18, 12, 7, 625), (18, 12, 8, 625),
   (18, 12, 9, 625), (18, 12, 10, 625), (18, 12, 11, 493), (18, 13, 0, 497), (18, 13, 1, 497),
   (18, 13, 2, 497), (18, 13, 3, 497), (18, 13, 4, 497), (18, 13, 5, 497), (18, 13, 6, 497),
   (18, 13, 7, 497), (18, 13, 8, 497), (18, 13, 9, 497), (18, 13, 10, 497), (18, 13, 11, 497),
   (18, 13, 12, 369), (18, 14, 0, 367), (18, 14, 1, 367), (18, 14, 2, 367), (18, 14, 3, 367),
   (18, 14, 4, 367), (18, 14, 5, 367), (18, 14, 6, 367), (18, 14, 7, 367), (18, 14, 8, 367),
   (18, 14, 9, 367), (18, 14, 10, 367), (18, 14, 11, 367), (18, 14, 12, 367), (18, 14, 13, 241),
   (18, 15, 0, 240), (18, 15, 1, 240), (18, 15, 2, 240), (18, 15, 3, 240), (18, 15, 4, 240),
   (18, 15, 5, 240), (18, 15, 6, 240), (18, 15, 7, 240), (18, 15, 8, 240), (18, 15, 9, 240),
   (18, 15, 10, 240), (18, 15, 11, 240), (18, 15, 12, 240), (18, 15, 13, 196), (18, 15, 14, 111),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 74), (18, 16, 12, 67), (18, 16, 13, 53), (18, 16, 14, 29)]

theorem tableRppW_18_2_1_pass :
    ∀ e ∈ tableRppW_18_2_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 33/16`, `M = 2048`. -/
def tableRppW_18_33_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1170), (18, 3, 1, 1170),
   (18, 3, 2, 844), (18, 4, 0, 1214), (18, 4, 1, 1214), (18, 4, 2, 1214), (18, 4, 3, 914),
   (18, 5, 0, 1218), (18, 5, 1, 1218), (18, 5, 2, 1218), (18, 5, 3, 1218), (18, 5, 4, 958),
   (18, 6, 0, 1189), (18, 6, 1, 1189), (18, 6, 2, 1189), (18, 6, 3, 1189), (18, 6, 4, 1189),
   (18, 6, 5, 962), (18, 7, 0, 1135), (18, 7, 1, 1135), (18, 7, 2, 1135), (18, 7, 3, 1135),
   (18, 7, 4, 1135), (18, 7, 5, 1135), (18, 7, 6, 933), (18, 8, 0, 1060), (18, 8, 1, 1060),
   (18, 8, 2, 1060), (18, 8, 3, 1060), (18, 8, 4, 1060), (18, 8, 5, 1060), (18, 8, 6, 1060),
   (18, 8, 7, 879), (18, 9, 0, 968), (18, 9, 1, 968), (18, 9, 2, 968), (18, 9, 3, 968),
   (18, 9, 4, 968), (18, 9, 5, 968), (18, 9, 6, 968), (18, 9, 7, 968), (18, 9, 8, 804),
   (18, 10, 0, 862), (18, 10, 1, 862), (18, 10, 2, 862), (18, 10, 3, 862), (18, 10, 4, 862),
   (18, 10, 5, 862), (18, 10, 6, 862), (18, 10, 7, 862), (18, 10, 8, 862), (18, 10, 9, 712),
   (18, 11, 0, 747), (18, 11, 1, 747), (18, 11, 2, 747), (18, 11, 3, 747), (18, 11, 4, 747),
   (18, 11, 5, 747), (18, 11, 6, 747), (18, 11, 7, 747), (18, 11, 8, 747), (18, 11, 9, 747),
   (18, 11, 10, 606), (18, 12, 0, 623), (18, 12, 1, 623), (18, 12, 2, 623), (18, 12, 3, 623),
   (18, 12, 4, 623), (18, 12, 5, 623), (18, 12, 6, 623), (18, 12, 7, 623), (18, 12, 8, 623),
   (18, 12, 9, 623), (18, 12, 10, 623), (18, 12, 11, 491), (18, 13, 0, 495), (18, 13, 1, 495),
   (18, 13, 2, 495), (18, 13, 3, 495), (18, 13, 4, 495), (18, 13, 5, 495), (18, 13, 6, 495),
   (18, 13, 7, 495), (18, 13, 8, 495), (18, 13, 9, 495), (18, 13, 10, 495), (18, 13, 11, 495),
   (18, 13, 12, 367), (18, 14, 0, 365), (18, 14, 1, 365), (18, 14, 2, 365), (18, 14, 3, 365),
   (18, 14, 4, 365), (18, 14, 5, 365), (18, 14, 6, 365), (18, 14, 7, 365), (18, 14, 8, 365),
   (18, 14, 9, 365), (18, 14, 10, 365), (18, 14, 11, 365), (18, 14, 12, 365), (18, 14, 13, 239),
   (18, 15, 0, 239), (18, 15, 1, 239), (18, 15, 2, 239), (18, 15, 3, 239), (18, 15, 4, 239),
   (18, 15, 5, 239), (18, 15, 6, 239), (18, 15, 7, 239), (18, 15, 8, 239), (18, 15, 9, 239),
   (18, 15, 10, 239), (18, 15, 11, 239), (18, 15, 12, 239), (18, 15, 13, 195), (18, 15, 14, 109),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 74), (18, 16, 12, 66), (18, 16, 13, 51), (18, 16, 14, 28)]

theorem tableRppW_18_33_16_pass :
    ∀ e ∈ tableRppW_18_33_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 17/8`, `M = 2048`. -/
def tableRppW_18_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1168), (18, 3, 1, 1168),
   (18, 3, 2, 844), (18, 4, 0, 1211), (18, 4, 1, 1211), (18, 4, 2, 1211), (18, 4, 3, 912),
   (18, 5, 0, 1215), (18, 5, 1, 1215), (18, 5, 2, 1215), (18, 5, 3, 1215), (18, 5, 4, 955),
   (18, 6, 0, 1187), (18, 6, 1, 1187), (18, 6, 2, 1187), (18, 6, 3, 1187), (18, 6, 4, 1187),
   (18, 6, 5, 959), (18, 7, 0, 1132), (18, 7, 1, 1132), (18, 7, 2, 1132), (18, 7, 3, 1132),
   (18, 7, 4, 1132), (18, 7, 5, 1132), (18, 7, 6, 931), (18, 8, 0, 1057), (18, 8, 1, 1057),
   (18, 8, 2, 1057), (18, 8, 3, 1057), (18, 8, 4, 1057), (18, 8, 5, 1057), (18, 8, 6, 1057),
   (18, 8, 7, 876), (18, 9, 0, 965), (18, 9, 1, 965), (18, 9, 2, 965), (18, 9, 3, 965),
   (18, 9, 4, 965), (18, 9, 5, 965), (18, 9, 6, 965), (18, 9, 7, 965), (18, 9, 8, 801),
   (18, 10, 0, 860), (18, 10, 1, 860), (18, 10, 2, 860), (18, 10, 3, 860), (18, 10, 4, 860),
   (18, 10, 5, 860), (18, 10, 6, 860), (18, 10, 7, 860), (18, 10, 8, 860), (18, 10, 9, 709),
   (18, 11, 0, 744), (18, 11, 1, 744), (18, 11, 2, 744), (18, 11, 3, 744), (18, 11, 4, 744),
   (18, 11, 5, 744), (18, 11, 6, 744), (18, 11, 7, 744), (18, 11, 8, 744), (18, 11, 9, 744),
   (18, 11, 10, 604), (18, 12, 0, 621), (18, 12, 1, 621), (18, 12, 2, 621), (18, 12, 3, 621),
   (18, 12, 4, 621), (18, 12, 5, 621), (18, 12, 6, 621), (18, 12, 7, 621), (18, 12, 8, 621),
   (18, 12, 9, 621), (18, 12, 10, 621), (18, 12, 11, 488), (18, 13, 0, 493), (18, 13, 1, 493),
   (18, 13, 2, 493), (18, 13, 3, 493), (18, 13, 4, 493), (18, 13, 5, 493), (18, 13, 6, 493),
   (18, 13, 7, 493), (18, 13, 8, 493), (18, 13, 9, 493), (18, 13, 10, 493), (18, 13, 11, 493),
   (18, 13, 12, 365), (18, 14, 0, 363), (18, 14, 1, 363), (18, 14, 2, 363), (18, 14, 3, 363),
   (18, 14, 4, 363), (18, 14, 5, 363), (18, 14, 6, 363), (18, 14, 7, 363), (18, 14, 8, 363),
   (18, 14, 9, 363), (18, 14, 10, 363), (18, 14, 11, 363), (18, 14, 12, 363), (18, 14, 13, 237),
   (18, 15, 0, 237), (18, 15, 1, 237), (18, 15, 2, 237), (18, 15, 3, 237), (18, 15, 4, 237),
   (18, 15, 5, 237), (18, 15, 6, 237), (18, 15, 7, 237), (18, 15, 8, 237), (18, 15, 9, 237),
   (18, 15, 10, 237), (18, 15, 11, 237), (18, 15, 12, 237), (18, 15, 13, 193), (18, 15, 14, 107),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 74), (18, 16, 12, 64), (18, 16, 13, 50), (18, 16, 14, 27)]

theorem tableRppW_18_17_8_pass :
    ∀ e ∈ tableRppW_18_17_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 35/16`, `M = 2048`. -/
def tableRppW_18_35_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1167), (18, 3, 1, 1167),
   (18, 3, 2, 844), (18, 4, 0, 1209), (18, 4, 1, 1209), (18, 4, 2, 1209), (18, 4, 3, 911),
   (18, 5, 0, 1212), (18, 5, 1, 1212), (18, 5, 2, 1212), (18, 5, 3, 1212), (18, 5, 4, 953),
   (18, 6, 0, 1184), (18, 6, 1, 1184), (18, 6, 2, 1184), (18, 6, 3, 1184), (18, 6, 4, 1184),
   (18, 6, 5, 956), (18, 7, 0, 1129), (18, 7, 1, 1129), (18, 7, 2, 1129), (18, 7, 3, 1129),
   (18, 7, 4, 1129), (18, 7, 5, 1129), (18, 7, 6, 928), (18, 8, 0, 1054), (18, 8, 1, 1054),
   (18, 8, 2, 1054), (18, 8, 3, 1054), (18, 8, 4, 1054), (18, 8, 5, 1054), (18, 8, 6, 1054),
   (18, 8, 7, 873), (18, 9, 0, 962), (18, 9, 1, 962), (18, 9, 2, 962), (18, 9, 3, 962),
   (18, 9, 4, 962), (18, 9, 5, 962), (18, 9, 6, 962), (18, 9, 7, 962), (18, 9, 8, 798),
   (18, 10, 0, 857), (18, 10, 1, 857), (18, 10, 2, 857), (18, 10, 3, 857), (18, 10, 4, 857),
   (18, 10, 5, 857), (18, 10, 6, 857), (18, 10, 7, 857), (18, 10, 8, 857), (18, 10, 9, 706),
   (18, 11, 0, 742), (18, 11, 1, 742), (18, 11, 2, 742), (18, 11, 3, 742), (18, 11, 4, 742),
   (18, 11, 5, 742), (18, 11, 6, 742), (18, 11, 7, 742), (18, 11, 8, 742), (18, 11, 9, 742),
   (18, 11, 10, 601), (18, 12, 0, 619), (18, 12, 1, 619), (18, 12, 2, 619), (18, 12, 3, 619),
   (18, 12, 4, 619), (18, 12, 5, 619), (18, 12, 6, 619), (18, 12, 7, 619), (18, 12, 8, 619),
   (18, 12, 9, 619), (18, 12, 10, 619), (18, 12, 11, 486), (18, 13, 0, 491), (18, 13, 1, 491),
   (18, 13, 2, 491), (18, 13, 3, 491), (18, 13, 4, 491), (18, 13, 5, 491), (18, 13, 6, 491),
   (18, 13, 7, 491), (18, 13, 8, 491), (18, 13, 9, 491), (18, 13, 10, 491), (18, 13, 11, 491),
   (18, 13, 12, 363), (18, 14, 0, 361), (18, 14, 1, 361), (18, 14, 2, 361), (18, 14, 3, 361),
   (18, 14, 4, 361), (18, 14, 5, 361), (18, 14, 6, 361), (18, 14, 7, 361), (18, 14, 8, 361),
   (18, 14, 9, 361), (18, 14, 10, 361), (18, 14, 11, 361), (18, 14, 12, 361), (18, 14, 13, 235),
   (18, 15, 0, 236), (18, 15, 1, 236), (18, 15, 2, 236), (18, 15, 3, 236), (18, 15, 4, 236),
   (18, 15, 5, 236), (18, 15, 6, 236), (18, 15, 7, 236), (18, 15, 8, 236), (18, 15, 9, 236),
   (18, 15, 10, 236), (18, 15, 11, 236), (18, 15, 12, 236), (18, 15, 13, 191), (18, 15, 14, 105),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 73), (18, 16, 12, 63), (18, 16, 13, 49), (18, 16, 14, 25)]

theorem tableRppW_18_35_16_pass :
    ∀ e ∈ tableRppW_18_35_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 9/4`, `M = 2048`. -/
def tableRppW_18_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1165), (18, 3, 1, 1165),
   (18, 3, 2, 844), (18, 4, 0, 1206), (18, 4, 1, 1206), (18, 4, 2, 1206), (18, 4, 3, 909),
   (18, 5, 0, 1210), (18, 5, 1, 1210), (18, 5, 2, 1210), (18, 5, 3, 1210), (18, 5, 4, 950),
   (18, 6, 0, 1181), (18, 6, 1, 1181), (18, 6, 2, 1181), (18, 6, 3, 1181), (18, 6, 4, 1181),
   (18, 6, 5, 954), (18, 7, 0, 1127), (18, 7, 1, 1127), (18, 7, 2, 1127), (18, 7, 3, 1127),
   (18, 7, 4, 1127), (18, 7, 5, 1127), (18, 7, 6, 925), (18, 8, 0, 1052), (18, 8, 1, 1052),
   (18, 8, 2, 1052), (18, 8, 3, 1052), (18, 8, 4, 1052), (18, 8, 5, 1052), (18, 8, 6, 1052),
   (18, 8, 7, 871), (18, 9, 0, 960), (18, 9, 1, 960), (18, 9, 2, 960), (18, 9, 3, 960),
   (18, 9, 4, 960), (18, 9, 5, 960), (18, 9, 6, 960), (18, 9, 7, 960), (18, 9, 8, 796),
   (18, 10, 0, 855), (18, 10, 1, 855), (18, 10, 2, 855), (18, 10, 3, 855), (18, 10, 4, 855),
   (18, 10, 5, 855), (18, 10, 6, 855), (18, 10, 7, 855), (18, 10, 8, 855), (18, 10, 9, 704),
   (18, 11, 0, 739), (18, 11, 1, 739), (18, 11, 2, 739), (18, 11, 3, 739), (18, 11, 4, 739),
   (18, 11, 5, 739), (18, 11, 6, 739), (18, 11, 7, 739), (18, 11, 8, 739), (18, 11, 9, 739),
   (18, 11, 10, 599), (18, 12, 0, 616), (18, 12, 1, 616), (18, 12, 2, 616), (18, 12, 3, 616),
   (18, 12, 4, 616), (18, 12, 5, 616), (18, 12, 6, 616), (18, 12, 7, 616), (18, 12, 8, 616),
   (18, 12, 9, 616), (18, 12, 10, 616), (18, 12, 11, 483), (18, 13, 0, 489), (18, 13, 1, 489),
   (18, 13, 2, 489), (18, 13, 3, 489), (18, 13, 4, 489), (18, 13, 5, 489), (18, 13, 6, 489),
   (18, 13, 7, 489), (18, 13, 8, 489), (18, 13, 9, 489), (18, 13, 10, 489), (18, 13, 11, 489),
   (18, 13, 12, 360), (18, 14, 0, 360), (18, 14, 1, 360), (18, 14, 2, 360), (18, 14, 3, 360),
   (18, 14, 4, 360), (18, 14, 5, 360), (18, 14, 6, 360), (18, 14, 7, 360), (18, 14, 8, 360),
   (18, 14, 9, 360), (18, 14, 10, 360), (18, 14, 11, 360), (18, 14, 12, 360), (18, 14, 13, 233),
   (18, 15, 0, 234), (18, 15, 1, 234), (18, 15, 2, 234), (18, 15, 3, 234), (18, 15, 4, 234),
   (18, 15, 5, 234), (18, 15, 6, 234), (18, 15, 7, 234), (18, 15, 8, 234), (18, 15, 9, 234),
   (18, 15, 10, 234), (18, 15, 11, 234), (18, 15, 12, 234), (18, 15, 13, 190), (18, 15, 14, 104),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 72), (18, 16, 12, 62), (18, 16, 13, 48), (18, 16, 14, 24)]

theorem tableRppW_18_9_4_pass :
    ∀ e ∈ tableRppW_18_9_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 37/16`, `M = 2048`. -/
def tableRppW_18_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1164), (18, 3, 1, 1164),
   (18, 3, 2, 844), (18, 4, 0, 1204), (18, 4, 1, 1204), (18, 4, 2, 1204), (18, 4, 3, 908),
   (18, 5, 0, 1207), (18, 5, 1, 1207), (18, 5, 2, 1207), (18, 5, 3, 1207), (18, 5, 4, 948),
   (18, 6, 0, 1179), (18, 6, 1, 1179), (18, 6, 2, 1179), (18, 6, 3, 1179), (18, 6, 4, 1179),
   (18, 6, 5, 951), (18, 7, 0, 1124), (18, 7, 1, 1124), (18, 7, 2, 1124), (18, 7, 3, 1124),
   (18, 7, 4, 1124), (18, 7, 5, 1124), (18, 7, 6, 923), (18, 8, 0, 1049), (18, 8, 1, 1049),
   (18, 8, 2, 1049), (18, 8, 3, 1049), (18, 8, 4, 1049), (18, 8, 5, 1049), (18, 8, 6, 1049),
   (18, 8, 7, 868), (18, 9, 0, 957), (18, 9, 1, 957), (18, 9, 2, 957), (18, 9, 3, 957),
   (18, 9, 4, 957), (18, 9, 5, 957), (18, 9, 6, 957), (18, 9, 7, 957), (18, 9, 8, 793),
   (18, 10, 0, 853), (18, 10, 1, 853), (18, 10, 2, 853), (18, 10, 3, 853), (18, 10, 4, 853),
   (18, 10, 5, 853), (18, 10, 6, 853), (18, 10, 7, 853), (18, 10, 8, 853), (18, 10, 9, 701),
   (18, 11, 0, 737), (18, 11, 1, 737), (18, 11, 2, 737), (18, 11, 3, 737), (18, 11, 4, 737),
   (18, 11, 5, 737), (18, 11, 6, 737), (18, 11, 7, 737), (18, 11, 8, 737), (18, 11, 9, 737),
   (18, 11, 10, 597), (18, 12, 0, 614), (18, 12, 1, 614), (18, 12, 2, 614), (18, 12, 3, 614),
   (18, 12, 4, 614), (18, 12, 5, 614), (18, 12, 6, 614), (18, 12, 7, 614), (18, 12, 8, 614),
   (18, 12, 9, 614), (18, 12, 10, 614), (18, 12, 11, 481), (18, 13, 0, 487), (18, 13, 1, 487),
   (18, 13, 2, 487), (18, 13, 3, 487), (18, 13, 4, 487), (18, 13, 5, 487), (18, 13, 6, 487),
   (18, 13, 7, 487), (18, 13, 8, 487), (18, 13, 9, 487), (18, 13, 10, 487), (18, 13, 11, 487),
   (18, 13, 12, 358), (18, 14, 0, 358), (18, 14, 1, 358), (18, 14, 2, 358), (18, 14, 3, 358),
   (18, 14, 4, 358), (18, 14, 5, 358), (18, 14, 6, 358), (18, 14, 7, 358), (18, 14, 8, 358),
   (18, 14, 9, 358), (18, 14, 10, 358), (18, 14, 11, 358), (18, 14, 12, 358), (18, 14, 13, 231),
   (18, 15, 0, 233), (18, 15, 1, 233), (18, 15, 2, 233), (18, 15, 3, 233), (18, 15, 4, 233),
   (18, 15, 5, 233), (18, 15, 6, 233), (18, 15, 7, 233), (18, 15, 8, 233), (18, 15, 9, 233),
   (18, 15, 10, 233), (18, 15, 11, 233), (18, 15, 12, 233), (18, 15, 13, 188), (18, 15, 14, 102),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 71), (18, 16, 12, 61), (18, 16, 13, 46), (18, 16, 14, 23)]

theorem tableRppW_18_37_16_pass :
    ∀ e ∈ tableRppW_18_37_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 19/8`, `M = 2048`. -/
def tableRppW_18_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1164), (18, 3, 1, 1164),
   (18, 3, 2, 844), (18, 4, 0, 1201), (18, 4, 1, 1201), (18, 4, 2, 1201), (18, 4, 3, 908),
   (18, 5, 0, 1205), (18, 5, 1, 1205), (18, 5, 2, 1205), (18, 5, 3, 1205), (18, 5, 4, 945),
   (18, 6, 0, 1176), (18, 6, 1, 1176), (18, 6, 2, 1176), (18, 6, 3, 1176), (18, 6, 4, 1176),
   (18, 6, 5, 949), (18, 7, 0, 1122), (18, 7, 1, 1122), (18, 7, 2, 1122), (18, 7, 3, 1122),
   (18, 7, 4, 1122), (18, 7, 5, 1122), (18, 7, 6, 920), (18, 8, 0, 1047), (18, 8, 1, 1047),
   (18, 8, 2, 1047), (18, 8, 3, 1047), (18, 8, 4, 1047), (18, 8, 5, 1047), (18, 8, 6, 1047),
   (18, 8, 7, 866), (18, 9, 0, 955), (18, 9, 1, 955), (18, 9, 2, 955), (18, 9, 3, 955),
   (18, 9, 4, 955), (18, 9, 5, 955), (18, 9, 6, 955), (18, 9, 7, 955), (18, 9, 8, 791),
   (18, 10, 0, 850), (18, 10, 1, 850), (18, 10, 2, 850), (18, 10, 3, 850), (18, 10, 4, 850),
   (18, 10, 5, 850), (18, 10, 6, 850), (18, 10, 7, 850), (18, 10, 8, 850), (18, 10, 9, 699),
   (18, 11, 0, 735), (18, 11, 1, 735), (18, 11, 2, 735), (18, 11, 3, 735), (18, 11, 4, 735),
   (18, 11, 5, 735), (18, 11, 6, 735), (18, 11, 7, 735), (18, 11, 8, 735), (18, 11, 9, 735),
   (18, 11, 10, 594), (18, 12, 0, 612), (18, 12, 1, 612), (18, 12, 2, 612), (18, 12, 3, 612),
   (18, 12, 4, 612), (18, 12, 5, 612), (18, 12, 6, 612), (18, 12, 7, 612), (18, 12, 8, 612),
   (18, 12, 9, 612), (18, 12, 10, 612), (18, 12, 11, 479), (18, 13, 0, 485), (18, 13, 1, 485),
   (18, 13, 2, 485), (18, 13, 3, 485), (18, 13, 4, 485), (18, 13, 5, 485), (18, 13, 6, 485),
   (18, 13, 7, 485), (18, 13, 8, 485), (18, 13, 9, 485), (18, 13, 10, 485), (18, 13, 11, 485),
   (18, 13, 12, 356), (18, 14, 0, 356), (18, 14, 1, 356), (18, 14, 2, 356), (18, 14, 3, 356),
   (18, 14, 4, 356), (18, 14, 5, 356), (18, 14, 6, 356), (18, 14, 7, 356), (18, 14, 8, 356),
   (18, 14, 9, 356), (18, 14, 10, 356), (18, 14, 11, 356), (18, 14, 12, 356), (18, 14, 13, 229),
   (18, 15, 0, 232), (18, 15, 1, 232), (18, 15, 2, 232), (18, 15, 3, 232), (18, 15, 4, 232),
   (18, 15, 5, 232), (18, 15, 6, 232), (18, 15, 7, 232), (18, 15, 8, 232), (18, 15, 9, 232),
   (18, 15, 10, 232), (18, 15, 11, 232), (18, 15, 12, 232), (18, 15, 13, 187), (18, 15, 14, 100),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 70), (18, 16, 12, 60), (18, 16, 13, 45), (18, 16, 14, 22)]

theorem tableRppW_18_19_8_pass :
    ∀ e ∈ tableRppW_18_19_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 39/16`, `M = 2048`. -/
def tableRppW_18_39_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1163), (18, 3, 1, 1163),
   (18, 3, 2, 844), (18, 4, 0, 1199), (18, 4, 1, 1199), (18, 4, 2, 1199), (18, 4, 3, 907),
   (18, 5, 0, 1202), (18, 5, 1, 1202), (18, 5, 2, 1202), (18, 5, 3, 1202), (18, 5, 4, 943),
   (18, 6, 0, 1174), (18, 6, 1, 1174), (18, 6, 2, 1174), (18, 6, 3, 1174), (18, 6, 4, 1174),
   (18, 6, 5, 946), (18, 7, 0, 1119), (18, 7, 1, 1119), (18, 7, 2, 1119), (18, 7, 3, 1119),
   (18, 7, 4, 1119), (18, 7, 5, 1119), (18, 7, 6, 918), (18, 8, 0, 1044), (18, 8, 1, 1044),
   (18, 8, 2, 1044), (18, 8, 3, 1044), (18, 8, 4, 1044), (18, 8, 5, 1044), (18, 8, 6, 1044),
   (18, 8, 7, 863), (18, 9, 0, 953), (18, 9, 1, 953), (18, 9, 2, 953), (18, 9, 3, 953),
   (18, 9, 4, 953), (18, 9, 5, 953), (18, 9, 6, 953), (18, 9, 7, 953), (18, 9, 8, 788),
   (18, 10, 0, 848), (18, 10, 1, 848), (18, 10, 2, 848), (18, 10, 3, 848), (18, 10, 4, 848),
   (18, 10, 5, 848), (18, 10, 6, 848), (18, 10, 7, 848), (18, 10, 8, 848), (18, 10, 9, 697),
   (18, 11, 0, 733), (18, 11, 1, 733), (18, 11, 2, 733), (18, 11, 3, 733), (18, 11, 4, 733),
   (18, 11, 5, 733), (18, 11, 6, 733), (18, 11, 7, 733), (18, 11, 8, 733), (18, 11, 9, 733),
   (18, 11, 10, 592), (18, 12, 0, 610), (18, 12, 1, 610), (18, 12, 2, 610), (18, 12, 3, 610),
   (18, 12, 4, 610), (18, 12, 5, 610), (18, 12, 6, 610), (18, 12, 7, 610), (18, 12, 8, 610),
   (18, 12, 9, 610), (18, 12, 10, 610), (18, 12, 11, 477), (18, 13, 0, 483), (18, 13, 1, 483),
   (18, 13, 2, 483), (18, 13, 3, 483), (18, 13, 4, 483), (18, 13, 5, 483), (18, 13, 6, 483),
   (18, 13, 7, 483), (18, 13, 8, 483), (18, 13, 9, 483), (18, 13, 10, 483), (18, 13, 11, 483),
   (18, 13, 12, 354), (18, 14, 0, 355), (18, 14, 1, 355), (18, 14, 2, 355), (18, 14, 3, 355),
   (18, 14, 4, 355), (18, 14, 5, 355), (18, 14, 6, 355), (18, 14, 7, 355), (18, 14, 8, 355),
   (18, 14, 9, 355), (18, 14, 10, 355), (18, 14, 11, 355), (18, 14, 12, 355), (18, 14, 13, 227),
   (18, 15, 0, 230), (18, 15, 1, 230), (18, 15, 2, 230), (18, 15, 3, 230), (18, 15, 4, 230),
   (18, 15, 5, 230), (18, 15, 6, 230), (18, 15, 7, 230), (18, 15, 8, 230), (18, 15, 9, 230),
   (18, 15, 10, 230), (18, 15, 11, 230), (18, 15, 12, 230), (18, 15, 13, 186), (18, 15, 14, 99),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 68), (18, 16, 12, 59), (18, 16, 13, 44), (18, 16, 14, 21)]

theorem tableRppW_18_39_16_pass :
    ∀ e ∈ tableRppW_18_39_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 5/2`, `M = 2048`. -/
def tableRppW_18_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1162), (18, 3, 1, 1162),
   (18, 3, 2, 844), (18, 4, 0, 1197), (18, 4, 1, 1197), (18, 4, 2, 1197), (18, 4, 3, 906),
   (18, 5, 0, 1200), (18, 5, 1, 1200), (18, 5, 2, 1200), (18, 5, 3, 1200), (18, 5, 4, 941),
   (18, 6, 0, 1171), (18, 6, 1, 1171), (18, 6, 2, 1171), (18, 6, 3, 1171), (18, 6, 4, 1171),
   (18, 6, 5, 944), (18, 7, 0, 1117), (18, 7, 1, 1117), (18, 7, 2, 1117), (18, 7, 3, 1117),
   (18, 7, 4, 1117), (18, 7, 5, 1117), (18, 7, 6, 915), (18, 8, 0, 1042), (18, 8, 1, 1042),
   (18, 8, 2, 1042), (18, 8, 3, 1042), (18, 8, 4, 1042), (18, 8, 5, 1042), (18, 8, 6, 1042),
   (18, 8, 7, 861), (18, 9, 0, 950), (18, 9, 1, 950), (18, 9, 2, 950), (18, 9, 3, 950),
   (18, 9, 4, 950), (18, 9, 5, 950), (18, 9, 6, 950), (18, 9, 7, 950), (18, 9, 8, 786),
   (18, 10, 0, 846), (18, 10, 1, 846), (18, 10, 2, 846), (18, 10, 3, 846), (18, 10, 4, 846),
   (18, 10, 5, 846), (18, 10, 6, 846), (18, 10, 7, 846), (18, 10, 8, 846), (18, 10, 9, 694),
   (18, 11, 0, 731), (18, 11, 1, 731), (18, 11, 2, 731), (18, 11, 3, 731), (18, 11, 4, 731),
   (18, 11, 5, 731), (18, 11, 6, 731), (18, 11, 7, 731), (18, 11, 8, 731), (18, 11, 9, 731),
   (18, 11, 10, 590), (18, 12, 0, 608), (18, 12, 1, 608), (18, 12, 2, 608), (18, 12, 3, 608),
   (18, 12, 4, 608), (18, 12, 5, 608), (18, 12, 6, 608), (18, 12, 7, 608), (18, 12, 8, 608),
   (18, 12, 9, 608), (18, 12, 10, 608), (18, 12, 11, 475), (18, 13, 0, 481), (18, 13, 1, 481),
   (18, 13, 2, 481), (18, 13, 3, 481), (18, 13, 4, 481), (18, 13, 5, 481), (18, 13, 6, 481),
   (18, 13, 7, 481), (18, 13, 8, 481), (18, 13, 9, 481), (18, 13, 10, 481), (18, 13, 11, 481),
   (18, 13, 12, 352), (18, 14, 0, 353), (18, 14, 1, 353), (18, 14, 2, 353), (18, 14, 3, 353),
   (18, 14, 4, 353), (18, 14, 5, 353), (18, 14, 6, 353), (18, 14, 7, 353), (18, 14, 8, 353),
   (18, 14, 9, 353), (18, 14, 10, 353), (18, 14, 11, 353), (18, 14, 12, 353), (18, 14, 13, 225),
   (18, 15, 0, 229), (18, 15, 1, 229), (18, 15, 2, 229), (18, 15, 3, 229), (18, 15, 4, 229),
   (18, 15, 5, 229), (18, 15, 6, 229), (18, 15, 7, 229), (18, 15, 8, 229), (18, 15, 9, 229),
   (18, 15, 10, 229), (18, 15, 11, 229), (18, 15, 12, 229), (18, 15, 13, 184), (18, 15, 14, 97),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 68), (18, 16, 12, 58), (18, 16, 13, 43), (18, 16, 14, 19)]

theorem tableRppW_18_5_2_pass :
    ∀ e ∈ tableRppW_18_5_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 41/16`, `M = 2048`. -/
def tableRppW_18_41_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1162), (18, 3, 1, 1162),
   (18, 3, 2, 844), (18, 4, 0, 1194), (18, 4, 1, 1194), (18, 4, 2, 1194), (18, 4, 3, 906),
   (18, 5, 0, 1198), (18, 5, 1, 1198), (18, 5, 2, 1198), (18, 5, 3, 1198), (18, 5, 4, 938),
   (18, 6, 0, 1169), (18, 6, 1, 1169), (18, 6, 2, 1169), (18, 6, 3, 1169), (18, 6, 4, 1169),
   (18, 6, 5, 942), (18, 7, 0, 1115), (18, 7, 1, 1115), (18, 7, 2, 1115), (18, 7, 3, 1115),
   (18, 7, 4, 1115), (18, 7, 5, 1115), (18, 7, 6, 913), (18, 8, 0, 1040), (18, 8, 1, 1040),
   (18, 8, 2, 1040), (18, 8, 3, 1040), (18, 8, 4, 1040), (18, 8, 5, 1040), (18, 8, 6, 1040),
   (18, 8, 7, 859), (18, 9, 0, 948), (18, 9, 1, 948), (18, 9, 2, 948), (18, 9, 3, 948),
   (18, 9, 4, 948), (18, 9, 5, 948), (18, 9, 6, 948), (18, 9, 7, 948), (18, 9, 8, 784),
   (18, 10, 0, 844), (18, 10, 1, 844), (18, 10, 2, 844), (18, 10, 3, 844), (18, 10, 4, 844),
   (18, 10, 5, 844), (18, 10, 6, 844), (18, 10, 7, 844), (18, 10, 8, 844), (18, 10, 9, 692),
   (18, 11, 0, 729), (18, 11, 1, 729), (18, 11, 2, 729), (18, 11, 3, 729), (18, 11, 4, 729),
   (18, 11, 5, 729), (18, 11, 6, 729), (18, 11, 7, 729), (18, 11, 8, 729), (18, 11, 9, 729),
   (18, 11, 10, 588), (18, 12, 0, 606), (18, 12, 1, 606), (18, 12, 2, 606), (18, 12, 3, 606),
   (18, 12, 4, 606), (18, 12, 5, 606), (18, 12, 6, 606), (18, 12, 7, 606), (18, 12, 8, 606),
   (18, 12, 9, 606), (18, 12, 10, 606), (18, 12, 11, 473), (18, 13, 0, 480), (18, 13, 1, 480),
   (18, 13, 2, 480), (18, 13, 3, 480), (18, 13, 4, 480), (18, 13, 5, 480), (18, 13, 6, 480),
   (18, 13, 7, 480), (18, 13, 8, 480), (18, 13, 9, 480), (18, 13, 10, 480), (18, 13, 11, 480),
   (18, 13, 12, 350), (18, 14, 0, 352), (18, 14, 1, 352), (18, 14, 2, 352), (18, 14, 3, 352),
   (18, 14, 4, 352), (18, 14, 5, 352), (18, 14, 6, 352), (18, 14, 7, 352), (18, 14, 8, 352),
   (18, 14, 9, 352), (18, 14, 10, 352), (18, 14, 11, 352), (18, 14, 12, 352), (18, 14, 13, 224),
   (18, 15, 0, 228), (18, 15, 1, 228), (18, 15, 2, 228), (18, 15, 3, 228), (18, 15, 4, 228),
   (18, 15, 5, 228), (18, 15, 6, 228), (18, 15, 7, 228), (18, 15, 8, 228), (18, 15, 9, 228),
   (18, 15, 10, 228), (18, 15, 11, 228), (18, 15, 12, 228), (18, 15, 13, 183), (18, 15, 14, 96),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 74), (18, 16, 11, 67), (18, 16, 12, 57), (18, 16, 13, 42), (18, 16, 14, 18)]

theorem tableRppW_18_41_16_pass :
    ∀ e ∈ tableRppW_18_41_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 43/16`, `M = 2048`. -/
def tableRppW_18_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1161), (18, 3, 1, 1161),
   (18, 3, 2, 844), (18, 4, 0, 1190), (18, 4, 1, 1190), (18, 4, 2, 1190), (18, 4, 3, 905),
   (18, 5, 0, 1193), (18, 5, 1, 1193), (18, 5, 2, 1193), (18, 5, 3, 1193), (18, 5, 4, 934),
   (18, 6, 0, 1164), (18, 6, 1, 1164), (18, 6, 2, 1164), (18, 6, 3, 1164), (18, 6, 4, 1164),
   (18, 6, 5, 937), (18, 7, 0, 1110), (18, 7, 1, 1110), (18, 7, 2, 1110), (18, 7, 3, 1110),
   (18, 7, 4, 1110), (18, 7, 5, 1110), (18, 7, 6, 908), (18, 8, 0, 1035), (18, 8, 1, 1035),
   (18, 8, 2, 1035), (18, 8, 3, 1035), (18, 8, 4, 1035), (18, 8, 5, 1035), (18, 8, 6, 1035),
   (18, 8, 7, 854), (18, 9, 0, 944), (18, 9, 1, 944), (18, 9, 2, 944), (18, 9, 3, 944),
   (18, 9, 4, 944), (18, 9, 5, 944), (18, 9, 6, 944), (18, 9, 7, 944), (18, 9, 8, 779),
   (18, 10, 0, 839), (18, 10, 1, 839), (18, 10, 2, 839), (18, 10, 3, 839), (18, 10, 4, 839),
   (18, 10, 5, 839), (18, 10, 6, 839), (18, 10, 7, 839), (18, 10, 8, 839), (18, 10, 9, 688),
   (18, 11, 0, 725), (18, 11, 1, 725), (18, 11, 2, 725), (18, 11, 3, 725), (18, 11, 4, 725),
   (18, 11, 5, 725), (18, 11, 6, 725), (18, 11, 7, 725), (18, 11, 8, 725), (18, 11, 9, 725),
   (18, 11, 10, 583), (18, 12, 0, 603), (18, 12, 1, 603), (18, 12, 2, 603), (18, 12, 3, 603),
   (18, 12, 4, 603), (18, 12, 5, 603), (18, 12, 6, 603), (18, 12, 7, 603), (18, 12, 8, 603),
   (18, 12, 9, 603), (18, 12, 10, 603), (18, 12, 11, 469), (18, 13, 0, 476), (18, 13, 1, 476),
   (18, 13, 2, 476), (18, 13, 3, 476), (18, 13, 4, 476), (18, 13, 5, 476), (18, 13, 6, 476),
   (18, 13, 7, 476), (18, 13, 8, 476), (18, 13, 9, 476), (18, 13, 10, 476), (18, 13, 11, 476),
   (18, 13, 12, 347), (18, 14, 0, 349), (18, 14, 1, 349), (18, 14, 2, 349), (18, 14, 3, 349),
   (18, 14, 4, 349), (18, 14, 5, 349), (18, 14, 6, 349), (18, 14, 7, 349), (18, 14, 8, 349),
   (18, 14, 9, 349), (18, 14, 10, 349), (18, 14, 11, 349), (18, 14, 12, 349), (18, 14, 13, 220),
   (18, 15, 0, 226), (18, 15, 1, 226), (18, 15, 2, 226), (18, 15, 3, 226), (18, 15, 4, 226),
   (18, 15, 5, 226), (18, 15, 6, 226), (18, 15, 7, 226), (18, 15, 8, 226), (18, 15, 9, 226),
   (18, 15, 10, 226), (18, 15, 11, 226), (18, 15, 12, 226), (18, 15, 13, 181), (18, 15, 14, 93),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 72), (18, 16, 11, 65), (18, 16, 12, 55), (18, 16, 13, 40), (18, 16, 14, 16)]

theorem tableRppW_18_43_16_pass :
    ∀ e ∈ tableRppW_18_43_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 11/4`, `M = 2048`. -/
def tableRppW_18_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1161), (18, 3, 1, 1161),
   (18, 3, 2, 844), (18, 4, 0, 1188), (18, 4, 1, 1188), (18, 4, 2, 1188), (18, 4, 3, 905),
   (18, 5, 0, 1191), (18, 5, 1, 1191), (18, 5, 2, 1191), (18, 5, 3, 1191), (18, 5, 4, 932),
   (18, 6, 0, 1162), (18, 6, 1, 1162), (18, 6, 2, 1162), (18, 6, 3, 1162), (18, 6, 4, 1162),
   (18, 6, 5, 935), (18, 7, 0, 1108), (18, 7, 1, 1108), (18, 7, 2, 1108), (18, 7, 3, 1108),
   (18, 7, 4, 1108), (18, 7, 5, 1108), (18, 7, 6, 906), (18, 8, 0, 1033), (18, 8, 1, 1033),
   (18, 8, 2, 1033), (18, 8, 3, 1033), (18, 8, 4, 1033), (18, 8, 5, 1033), (18, 8, 6, 1033),
   (18, 8, 7, 852), (18, 9, 0, 942), (18, 9, 1, 942), (18, 9, 2, 942), (18, 9, 3, 942),
   (18, 9, 4, 942), (18, 9, 5, 942), (18, 9, 6, 942), (18, 9, 7, 942), (18, 9, 8, 777),
   (18, 10, 0, 837), (18, 10, 1, 837), (18, 10, 2, 837), (18, 10, 3, 837), (18, 10, 4, 837),
   (18, 10, 5, 837), (18, 10, 6, 837), (18, 10, 7, 837), (18, 10, 8, 837), (18, 10, 9, 686),
   (18, 11, 0, 723), (18, 11, 1, 723), (18, 11, 2, 723), (18, 11, 3, 723), (18, 11, 4, 723),
   (18, 11, 5, 723), (18, 11, 6, 723), (18, 11, 7, 723), (18, 11, 8, 723), (18, 11, 9, 723),
   (18, 11, 10, 581), (18, 12, 0, 601), (18, 12, 1, 601), (18, 12, 2, 601), (18, 12, 3, 601),
   (18, 12, 4, 601), (18, 12, 5, 601), (18, 12, 6, 601), (18, 12, 7, 601), (18, 12, 8, 601),
   (18, 12, 9, 601), (18, 12, 10, 601), (18, 12, 11, 467), (18, 13, 0, 475), (18, 13, 1, 475),
   (18, 13, 2, 475), (18, 13, 3, 475), (18, 13, 4, 475), (18, 13, 5, 475), (18, 13, 6, 475),
   (18, 13, 7, 475), (18, 13, 8, 475), (18, 13, 9, 475), (18, 13, 10, 475), (18, 13, 11, 475),
   (18, 13, 12, 345), (18, 14, 0, 348), (18, 14, 1, 348), (18, 14, 2, 348), (18, 14, 3, 348),
   (18, 14, 4, 348), (18, 14, 5, 348), (18, 14, 6, 348), (18, 14, 7, 348), (18, 14, 8, 348),
   (18, 14, 9, 348), (18, 14, 10, 348), (18, 14, 11, 348), (18, 14, 12, 348), (18, 14, 13, 219),
   (18, 15, 0, 225), (18, 15, 1, 225), (18, 15, 2, 225), (18, 15, 3, 225), (18, 15, 4, 225),
   (18, 15, 5, 225), (18, 15, 6, 225), (18, 15, 7, 225), (18, 15, 8, 225), (18, 15, 9, 225),
   (18, 15, 10, 225), (18, 15, 11, 225), (18, 15, 12, 225), (18, 15, 13, 179), (18, 15, 14, 92),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 71), (18, 16, 11, 64), (18, 16, 12, 54), (18, 16, 13, 39), (18, 16, 14, 15)]

theorem tableRppW_18_11_4_pass :
    ∀ e ∈ tableRppW_18_11_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 45/16`, `M = 2048`. -/
def tableRppW_18_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1161), (18, 3, 1, 1161),
   (18, 3, 2, 844), (18, 4, 0, 1186), (18, 4, 1, 1186), (18, 4, 2, 1186), (18, 4, 3, 905),
   (18, 5, 0, 1189), (18, 5, 1, 1189), (18, 5, 2, 1189), (18, 5, 3, 1189), (18, 5, 4, 930),
   (18, 6, 0, 1160), (18, 6, 1, 1160), (18, 6, 2, 1160), (18, 6, 3, 1160), (18, 6, 4, 1160),
   (18, 6, 5, 933), (18, 7, 0, 1105), (18, 7, 1, 1105), (18, 7, 2, 1105), (18, 7, 3, 1105),
   (18, 7, 4, 1105), (18, 7, 5, 1105), (18, 7, 6, 904), (18, 8, 0, 1031), (18, 8, 1, 1031),
   (18, 8, 2, 1031), (18, 8, 3, 1031), (18, 8, 4, 1031), (18, 8, 5, 1031), (18, 8, 6, 1031),
   (18, 8, 7, 849), (18, 9, 0, 940), (18, 9, 1, 940), (18, 9, 2, 940), (18, 9, 3, 940),
   (18, 9, 4, 940), (18, 9, 5, 940), (18, 9, 6, 940), (18, 9, 7, 940), (18, 9, 8, 775),
   (18, 10, 0, 835), (18, 10, 1, 835), (18, 10, 2, 835), (18, 10, 3, 835), (18, 10, 4, 835),
   (18, 10, 5, 835), (18, 10, 6, 835), (18, 10, 7, 835), (18, 10, 8, 835), (18, 10, 9, 684),
   (18, 11, 0, 721), (18, 11, 1, 721), (18, 11, 2, 721), (18, 11, 3, 721), (18, 11, 4, 721),
   (18, 11, 5, 721), (18, 11, 6, 721), (18, 11, 7, 721), (18, 11, 8, 721), (18, 11, 9, 721),
   (18, 11, 10, 579), (18, 12, 0, 599), (18, 12, 1, 599), (18, 12, 2, 599), (18, 12, 3, 599),
   (18, 12, 4, 599), (18, 12, 5, 599), (18, 12, 6, 599), (18, 12, 7, 599), (18, 12, 8, 599),
   (18, 12, 9, 599), (18, 12, 10, 599), (18, 12, 11, 465), (18, 13, 0, 473), (18, 13, 1, 473),
   (18, 13, 2, 473), (18, 13, 3, 473), (18, 13, 4, 473), (18, 13, 5, 473), (18, 13, 6, 473),
   (18, 13, 7, 473), (18, 13, 8, 473), (18, 13, 9, 473), (18, 13, 10, 473), (18, 13, 11, 473),
   (18, 13, 12, 343), (18, 14, 0, 346), (18, 14, 1, 346), (18, 14, 2, 346), (18, 14, 3, 346),
   (18, 14, 4, 346), (18, 14, 5, 346), (18, 14, 6, 346), (18, 14, 7, 346), (18, 14, 8, 346),
   (18, 14, 9, 346), (18, 14, 10, 346), (18, 14, 11, 346), (18, 14, 12, 346), (18, 14, 13, 217),
   (18, 15, 0, 224), (18, 15, 1, 224), (18, 15, 2, 224), (18, 15, 3, 224), (18, 15, 4, 224),
   (18, 15, 5, 224), (18, 15, 6, 224), (18, 15, 7, 224), (18, 15, 8, 224), (18, 15, 9, 224),
   (18, 15, 10, 224), (18, 15, 11, 224), (18, 15, 12, 224), (18, 15, 13, 178), (18, 15, 14, 90),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 70), (18, 16, 11, 63), (18, 16, 12, 53), (18, 16, 13, 38), (18, 16, 14, 14)]

theorem tableRppW_18_45_16_pass :
    ∀ e ∈ tableRppW_18_45_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 47/16`, `M = 2048`. -/
def tableRppW_18_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1183), (18, 4, 1, 1183), (18, 4, 2, 1183), (18, 4, 3, 904),
   (18, 5, 0, 1184), (18, 5, 1, 1184), (18, 5, 2, 1184), (18, 5, 3, 1184), (18, 5, 4, 927),
   (18, 6, 0, 1155), (18, 6, 1, 1155), (18, 6, 2, 1155), (18, 6, 3, 1155), (18, 6, 4, 1155),
   (18, 6, 5, 928), (18, 7, 0, 1101), (18, 7, 1, 1101), (18, 7, 2, 1101), (18, 7, 3, 1101),
   (18, 7, 4, 1101), (18, 7, 5, 1101), (18, 7, 6, 899), (18, 8, 0, 1027), (18, 8, 1, 1027),
   (18, 8, 2, 1027), (18, 8, 3, 1027), (18, 8, 4, 1027), (18, 8, 5, 1027), (18, 8, 6, 1027),
   (18, 8, 7, 845), (18, 9, 0, 936), (18, 9, 1, 936), (18, 9, 2, 936), (18, 9, 3, 936),
   (18, 9, 4, 936), (18, 9, 5, 936), (18, 9, 6, 936), (18, 9, 7, 936), (18, 9, 8, 771),
   (18, 10, 0, 832), (18, 10, 1, 832), (18, 10, 2, 832), (18, 10, 3, 832), (18, 10, 4, 832),
   (18, 10, 5, 832), (18, 10, 6, 832), (18, 10, 7, 832), (18, 10, 8, 832), (18, 10, 9, 680),
   (18, 11, 0, 718), (18, 11, 1, 718), (18, 11, 2, 718), (18, 11, 3, 718), (18, 11, 4, 718),
   (18, 11, 5, 718), (18, 11, 6, 718), (18, 11, 7, 718), (18, 11, 8, 718), (18, 11, 9, 718),
   (18, 11, 10, 576), (18, 12, 0, 596), (18, 12, 1, 596), (18, 12, 2, 596), (18, 12, 3, 596),
   (18, 12, 4, 596), (18, 12, 5, 596), (18, 12, 6, 596), (18, 12, 7, 596), (18, 12, 8, 596),
   (18, 12, 9, 596), (18, 12, 10, 596), (18, 12, 11, 462), (18, 13, 0, 470), (18, 13, 1, 470),
   (18, 13, 2, 470), (18, 13, 3, 470), (18, 13, 4, 470), (18, 13, 5, 470), (18, 13, 6, 470),
   (18, 13, 7, 470), (18, 13, 8, 470), (18, 13, 9, 470), (18, 13, 10, 470), (18, 13, 11, 470),
   (18, 13, 12, 340), (18, 14, 0, 344), (18, 14, 1, 344), (18, 14, 2, 344), (18, 14, 3, 344),
   (18, 14, 4, 344), (18, 14, 5, 344), (18, 14, 6, 344), (18, 14, 7, 344), (18, 14, 8, 344),
   (18, 14, 9, 344), (18, 14, 10, 344), (18, 14, 11, 344), (18, 14, 12, 344), (18, 14, 13, 214),
   (18, 15, 0, 222), (18, 15, 1, 222), (18, 15, 2, 222), (18, 15, 3, 222), (18, 15, 4, 222),
   (18, 15, 5, 222), (18, 15, 6, 222), (18, 15, 7, 222), (18, 15, 8, 222), (18, 15, 9, 222),
   (18, 15, 10, 222), (18, 15, 11, 222), (18, 15, 12, 222), (18, 15, 13, 176), (18, 15, 14, 88),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 74),
   (18, 16, 10, 69), (18, 16, 11, 62), (18, 16, 12, 52), (18, 16, 13, 37), (18, 16, 14, 13)]

theorem tableRppW_18_47_16_pass :
    ∀ e ∈ tableRppW_18_47_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 49/16`, `M = 2048`. -/
def tableRppW_18_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1180), (18, 4, 1, 1180), (18, 4, 2, 1180), (18, 4, 3, 904),
   (18, 5, 0, 1180), (18, 5, 1, 1180), (18, 5, 2, 1180), (18, 5, 3, 1180), (18, 5, 4, 924),
   (18, 6, 0, 1151), (18, 6, 1, 1151), (18, 6, 2, 1151), (18, 6, 3, 1151), (18, 6, 4, 1151),
   (18, 6, 5, 924), (18, 7, 0, 1097), (18, 7, 1, 1097), (18, 7, 2, 1097), (18, 7, 3, 1097),
   (18, 7, 4, 1097), (18, 7, 5, 1097), (18, 7, 6, 895), (18, 8, 0, 1023), (18, 8, 1, 1023),
   (18, 8, 2, 1023), (18, 8, 3, 1023), (18, 8, 4, 1023), (18, 8, 5, 1023), (18, 8, 6, 1023),
   (18, 8, 7, 841), (18, 9, 0, 932), (18, 9, 1, 932), (18, 9, 2, 932), (18, 9, 3, 932),
   (18, 9, 4, 932), (18, 9, 5, 932), (18, 9, 6, 932), (18, 9, 7, 932), (18, 9, 8, 767),
   (18, 10, 0, 828), (18, 10, 1, 828), (18, 10, 2, 828), (18, 10, 3, 828), (18, 10, 4, 828),
   (18, 10, 5, 828), (18, 10, 6, 828), (18, 10, 7, 828), (18, 10, 8, 828), (18, 10, 9, 676),
   (18, 11, 0, 714), (18, 11, 1, 714), (18, 11, 2, 714), (18, 11, 3, 714), (18, 11, 4, 714),
   (18, 11, 5, 714), (18, 11, 6, 714), (18, 11, 7, 714), (18, 11, 8, 714), (18, 11, 9, 714),
   (18, 11, 10, 572), (18, 12, 0, 593), (18, 12, 1, 593), (18, 12, 2, 593), (18, 12, 3, 593),
   (18, 12, 4, 593), (18, 12, 5, 593), (18, 12, 6, 593), (18, 12, 7, 593), (18, 12, 8, 593),
   (18, 12, 9, 593), (18, 12, 10, 593), (18, 12, 11, 458), (18, 13, 0, 468), (18, 13, 1, 468),
   (18, 13, 2, 468), (18, 13, 3, 468), (18, 13, 4, 468), (18, 13, 5, 468), (18, 13, 6, 468),
   (18, 13, 7, 468), (18, 13, 8, 468), (18, 13, 9, 468), (18, 13, 10, 468), (18, 13, 11, 468),
   (18, 13, 12, 337), (18, 14, 0, 342), (18, 14, 1, 342), (18, 14, 2, 342), (18, 14, 3, 342),
   (18, 14, 4, 342), (18, 14, 5, 342), (18, 14, 6, 342), (18, 14, 7, 342), (18, 14, 8, 342),
   (18, 14, 9, 342), (18, 14, 10, 342), (18, 14, 11, 342), (18, 14, 12, 342), (18, 14, 13, 212),
   (18, 15, 0, 220), (18, 15, 1, 220), (18, 15, 2, 220), (18, 15, 3, 220), (18, 15, 4, 220),
   (18, 15, 5, 220), (18, 15, 6, 220), (18, 15, 7, 220), (18, 15, 8, 220), (18, 15, 9, 220),
   (18, 15, 10, 220), (18, 15, 11, 220), (18, 15, 12, 220), (18, 15, 13, 174), (18, 15, 14, 86),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 73),
   (18, 16, 10, 67), (18, 16, 11, 60), (18, 16, 12, 50), (18, 16, 13, 35), (18, 16, 14, 11)]

theorem tableRppW_18_49_16_pass :
    ∀ e ∈ tableRppW_18_49_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 25/8`, `M = 2048`. -/
def tableRppW_18_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1179), (18, 4, 1, 1179), (18, 4, 2, 1179), (18, 4, 3, 904),
   (18, 5, 0, 1178), (18, 5, 1, 1178), (18, 5, 2, 1178), (18, 5, 3, 1178), (18, 5, 4, 923),
   (18, 6, 0, 1149), (18, 6, 1, 1149), (18, 6, 2, 1149), (18, 6, 3, 1149), (18, 6, 4, 1149),
   (18, 6, 5, 922), (18, 7, 0, 1095), (18, 7, 1, 1095), (18, 7, 2, 1095), (18, 7, 3, 1095),
   (18, 7, 4, 1095), (18, 7, 5, 1095), (18, 7, 6, 893), (18, 8, 0, 1021), (18, 8, 1, 1021),
   (18, 8, 2, 1021), (18, 8, 3, 1021), (18, 8, 4, 1021), (18, 8, 5, 1021), (18, 8, 6, 1021),
   (18, 8, 7, 839), (18, 9, 0, 930), (18, 9, 1, 930), (18, 9, 2, 930), (18, 9, 3, 930),
   (18, 9, 4, 930), (18, 9, 5, 930), (18, 9, 6, 930), (18, 9, 7, 930), (18, 9, 8, 765),
   (18, 10, 0, 826), (18, 10, 1, 826), (18, 10, 2, 826), (18, 10, 3, 826), (18, 10, 4, 826),
   (18, 10, 5, 826), (18, 10, 6, 826), (18, 10, 7, 826), (18, 10, 8, 826), (18, 10, 9, 674),
   (18, 11, 0, 712), (18, 11, 1, 712), (18, 11, 2, 712), (18, 11, 3, 712), (18, 11, 4, 712),
   (18, 11, 5, 712), (18, 11, 6, 712), (18, 11, 7, 712), (18, 11, 8, 712), (18, 11, 9, 712),
   (18, 11, 10, 570), (18, 12, 0, 592), (18, 12, 1, 592), (18, 12, 2, 592), (18, 12, 3, 592),
   (18, 12, 4, 592), (18, 12, 5, 592), (18, 12, 6, 592), (18, 12, 7, 592), (18, 12, 8, 592),
   (18, 12, 9, 592), (18, 12, 10, 592), (18, 12, 11, 456), (18, 13, 0, 466), (18, 13, 1, 466),
   (18, 13, 2, 466), (18, 13, 3, 466), (18, 13, 4, 466), (18, 13, 5, 466), (18, 13, 6, 466),
   (18, 13, 7, 466), (18, 13, 8, 466), (18, 13, 9, 466), (18, 13, 10, 466), (18, 13, 11, 466),
   (18, 13, 12, 336), (18, 14, 0, 340), (18, 14, 1, 340), (18, 14, 2, 340), (18, 14, 3, 340),
   (18, 14, 4, 340), (18, 14, 5, 340), (18, 14, 6, 340), (18, 14, 7, 340), (18, 14, 8, 340),
   (18, 14, 9, 340), (18, 14, 10, 340), (18, 14, 11, 340), (18, 14, 12, 340), (18, 14, 13, 210),
   (18, 15, 0, 219), (18, 15, 1, 219), (18, 15, 2, 219), (18, 15, 3, 219), (18, 15, 4, 219),
   (18, 15, 5, 219), (18, 15, 6, 219), (18, 15, 7, 219), (18, 15, 8, 219), (18, 15, 9, 219),
   (18, 15, 10, 219), (18, 15, 11, 219), (18, 15, 12, 219), (18, 15, 13, 173), (18, 15, 14, 84),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 72),
   (18, 16, 10, 67), (18, 16, 11, 59), (18, 16, 12, 49), (18, 16, 13, 34), (18, 16, 14, 10)]

theorem tableRppW_18_25_8_pass :
    ∀ e ∈ tableRppW_18_25_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 51/16`, `M = 2048`. -/
def tableRppW_18_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1178), (18, 4, 1, 1178), (18, 4, 2, 1178), (18, 4, 3, 904),
   (18, 5, 0, 1176), (18, 5, 1, 1176), (18, 5, 2, 1176), (18, 5, 3, 1176), (18, 5, 4, 922),
   (18, 6, 0, 1147), (18, 6, 1, 1147), (18, 6, 2, 1147), (18, 6, 3, 1147), (18, 6, 4, 1147),
   (18, 6, 5, 920), (18, 7, 0, 1093), (18, 7, 1, 1093), (18, 7, 2, 1093), (18, 7, 3, 1093),
   (18, 7, 4, 1093), (18, 7, 5, 1093), (18, 7, 6, 891), (18, 8, 0, 1019), (18, 8, 1, 1019),
   (18, 8, 2, 1019), (18, 8, 3, 1019), (18, 8, 4, 1019), (18, 8, 5, 1019), (18, 8, 6, 1019),
   (18, 8, 7, 837), (18, 9, 0, 928), (18, 9, 1, 928), (18, 9, 2, 928), (18, 9, 3, 928),
   (18, 9, 4, 928), (18, 9, 5, 928), (18, 9, 6, 928), (18, 9, 7, 928), (18, 9, 8, 763),
   (18, 10, 0, 824), (18, 10, 1, 824), (18, 10, 2, 824), (18, 10, 3, 824), (18, 10, 4, 824),
   (18, 10, 5, 824), (18, 10, 6, 824), (18, 10, 7, 824), (18, 10, 8, 824), (18, 10, 9, 672),
   (18, 11, 0, 711), (18, 11, 1, 711), (18, 11, 2, 711), (18, 11, 3, 711), (18, 11, 4, 711),
   (18, 11, 5, 711), (18, 11, 6, 711), (18, 11, 7, 711), (18, 11, 8, 711), (18, 11, 9, 711),
   (18, 11, 10, 568), (18, 12, 0, 590), (18, 12, 1, 590), (18, 12, 2, 590), (18, 12, 3, 590),
   (18, 12, 4, 590), (18, 12, 5, 590), (18, 12, 6, 590), (18, 12, 7, 590), (18, 12, 8, 590),
   (18, 12, 9, 590), (18, 12, 10, 590), (18, 12, 11, 455), (18, 13, 0, 465), (18, 13, 1, 465),
   (18, 13, 2, 465), (18, 13, 3, 465), (18, 13, 4, 465), (18, 13, 5, 465), (18, 13, 6, 465),
   (18, 13, 7, 465), (18, 13, 8, 465), (18, 13, 9, 465), (18, 13, 10, 465), (18, 13, 11, 465),
   (18, 13, 12, 334), (18, 14, 0, 339), (18, 14, 1, 339), (18, 14, 2, 339), (18, 14, 3, 339),
   (18, 14, 4, 339), (18, 14, 5, 339), (18, 14, 6, 339), (18, 14, 7, 339), (18, 14, 8, 339),
   (18, 14, 9, 339), (18, 14, 10, 339), (18, 14, 11, 339), (18, 14, 12, 339), (18, 14, 13, 209),
   (18, 15, 0, 218), (18, 15, 1, 218), (18, 15, 2, 218), (18, 15, 3, 218), (18, 15, 4, 218),
   (18, 15, 5, 218), (18, 15, 6, 218), (18, 15, 7, 218), (18, 15, 8, 218), (18, 15, 9, 218),
   (18, 15, 10, 218), (18, 15, 11, 218), (18, 15, 12, 218), (18, 15, 13, 172), (18, 15, 14, 83),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 71),
   (18, 16, 10, 66), (18, 16, 11, 59), (18, 16, 12, 49), (18, 16, 13, 34), (18, 16, 14, 9)]

theorem tableRppW_18_51_16_pass :
    ∀ e ∈ tableRppW_18_51_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 13/4`, `M = 2048`. -/
def tableRppW_18_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1177), (18, 4, 1, 1177), (18, 4, 2, 1177), (18, 4, 3, 904),
   (18, 5, 0, 1174), (18, 5, 1, 1174), (18, 5, 2, 1174), (18, 5, 3, 1174), (18, 5, 4, 921),
   (18, 6, 0, 1145), (18, 6, 1, 1145), (18, 6, 2, 1145), (18, 6, 3, 1145), (18, 6, 4, 1145),
   (18, 6, 5, 918), (18, 7, 0, 1091), (18, 7, 1, 1091), (18, 7, 2, 1091), (18, 7, 3, 1091),
   (18, 7, 4, 1091), (18, 7, 5, 1091), (18, 7, 6, 889), (18, 8, 0, 1017), (18, 8, 1, 1017),
   (18, 8, 2, 1017), (18, 8, 3, 1017), (18, 8, 4, 1017), (18, 8, 5, 1017), (18, 8, 6, 1017),
   (18, 8, 7, 835), (18, 9, 0, 926), (18, 9, 1, 926), (18, 9, 2, 926), (18, 9, 3, 926),
   (18, 9, 4, 926), (18, 9, 5, 926), (18, 9, 6, 926), (18, 9, 7, 926), (18, 9, 8, 761),
   (18, 10, 0, 823), (18, 10, 1, 823), (18, 10, 2, 823), (18, 10, 3, 823), (18, 10, 4, 823),
   (18, 10, 5, 823), (18, 10, 6, 823), (18, 10, 7, 823), (18, 10, 8, 823), (18, 10, 9, 670),
   (18, 11, 0, 709), (18, 11, 1, 709), (18, 11, 2, 709), (18, 11, 3, 709), (18, 11, 4, 709),
   (18, 11, 5, 709), (18, 11, 6, 709), (18, 11, 7, 709), (18, 11, 8, 709), (18, 11, 9, 709),
   (18, 11, 10, 567), (18, 12, 0, 589), (18, 12, 1, 589), (18, 12, 2, 589), (18, 12, 3, 589),
   (18, 12, 4, 589), (18, 12, 5, 589), (18, 12, 6, 589), (18, 12, 7, 589), (18, 12, 8, 589),
   (18, 12, 9, 589), (18, 12, 10, 589), (18, 12, 11, 453), (18, 13, 0, 464), (18, 13, 1, 464),
   (18, 13, 2, 464), (18, 13, 3, 464), (18, 13, 4, 464), (18, 13, 5, 464), (18, 13, 6, 464),
   (18, 13, 7, 464), (18, 13, 8, 464), (18, 13, 9, 464), (18, 13, 10, 464), (18, 13, 11, 464),
   (18, 13, 12, 333), (18, 14, 0, 338), (18, 14, 1, 338), (18, 14, 2, 338), (18, 14, 3, 338),
   (18, 14, 4, 338), (18, 14, 5, 338), (18, 14, 6, 338), (18, 14, 7, 338), (18, 14, 8, 338),
   (18, 14, 9, 338), (18, 14, 10, 338), (18, 14, 11, 338), (18, 14, 12, 338), (18, 14, 13, 208),
   (18, 15, 0, 217), (18, 15, 1, 217), (18, 15, 2, 217), (18, 15, 3, 217), (18, 15, 4, 217),
   (18, 15, 5, 217), (18, 15, 6, 217), (18, 15, 7, 217), (18, 15, 8, 217), (18, 15, 9, 217),
   (18, 15, 10, 217), (18, 15, 11, 217), (18, 15, 12, 217), (18, 15, 13, 171), (18, 15, 14, 82),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 71),
   (18, 16, 10, 65), (18, 16, 11, 58), (18, 16, 12, 48), (18, 16, 13, 33), (18, 16, 14, 9)]

theorem tableRppW_18_13_4_pass :
    ∀ e ∈ tableRppW_18_13_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 53/16`, `M = 2048`. -/
def tableRppW_18_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1177), (18, 4, 1, 1177), (18, 4, 2, 1177), (18, 4, 3, 904),
   (18, 5, 0, 1172), (18, 5, 1, 1172), (18, 5, 2, 1172), (18, 5, 3, 1172), (18, 5, 4, 921),
   (18, 6, 0, 1143), (18, 6, 1, 1143), (18, 6, 2, 1143), (18, 6, 3, 1143), (18, 6, 4, 1143),
   (18, 6, 5, 916), (18, 7, 0, 1089), (18, 7, 1, 1089), (18, 7, 2, 1089), (18, 7, 3, 1089),
   (18, 7, 4, 1089), (18, 7, 5, 1089), (18, 7, 6, 887), (18, 8, 0, 1015), (18, 8, 1, 1015),
   (18, 8, 2, 1015), (18, 8, 3, 1015), (18, 8, 4, 1015), (18, 8, 5, 1015), (18, 8, 6, 1015),
   (18, 8, 7, 833), (18, 9, 0, 924), (18, 9, 1, 924), (18, 9, 2, 924), (18, 9, 3, 924),
   (18, 9, 4, 924), (18, 9, 5, 924), (18, 9, 6, 924), (18, 9, 7, 924), (18, 9, 8, 759),
   (18, 10, 0, 821), (18, 10, 1, 821), (18, 10, 2, 821), (18, 10, 3, 821), (18, 10, 4, 821),
   (18, 10, 5, 821), (18, 10, 6, 821), (18, 10, 7, 821), (18, 10, 8, 821), (18, 10, 9, 668),
   (18, 11, 0, 708), (18, 11, 1, 708), (18, 11, 2, 708), (18, 11, 3, 708), (18, 11, 4, 708),
   (18, 11, 5, 708), (18, 11, 6, 708), (18, 11, 7, 708), (18, 11, 8, 708), (18, 11, 9, 708),
   (18, 11, 10, 565), (18, 12, 0, 587), (18, 12, 1, 587), (18, 12, 2, 587), (18, 12, 3, 587),
   (18, 12, 4, 587), (18, 12, 5, 587), (18, 12, 6, 587), (18, 12, 7, 587), (18, 12, 8, 587),
   (18, 12, 9, 587), (18, 12, 10, 587), (18, 12, 11, 452), (18, 13, 0, 462), (18, 13, 1, 462),
   (18, 13, 2, 462), (18, 13, 3, 462), (18, 13, 4, 462), (18, 13, 5, 462), (18, 13, 6, 462),
   (18, 13, 7, 462), (18, 13, 8, 462), (18, 13, 9, 462), (18, 13, 10, 462), (18, 13, 11, 462),
   (18, 13, 12, 331), (18, 14, 0, 337), (18, 14, 1, 337), (18, 14, 2, 337), (18, 14, 3, 337),
   (18, 14, 4, 337), (18, 14, 5, 337), (18, 14, 6, 337), (18, 14, 7, 337), (18, 14, 8, 337),
   (18, 14, 9, 337), (18, 14, 10, 337), (18, 14, 11, 337), (18, 14, 12, 337), (18, 14, 13, 206),
   (18, 15, 0, 216), (18, 15, 1, 216), (18, 15, 2, 216), (18, 15, 3, 216), (18, 15, 4, 216),
   (18, 15, 5, 216), (18, 15, 6, 216), (18, 15, 7, 216), (18, 15, 8, 216), (18, 15, 9, 216),
   (18, 15, 10, 216), (18, 15, 11, 216), (18, 15, 12, 216), (18, 15, 13, 170), (18, 15, 14, 81),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 70),
   (18, 16, 10, 65), (18, 16, 11, 57), (18, 16, 12, 47), (18, 16, 13, 32), (18, 16, 14, 8)]

theorem tableRppW_18_53_16_pass :
    ∀ e ∈ tableRppW_18_53_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 27/8`, `M = 2048`. -/
def tableRppW_18_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1176), (18, 4, 1, 1176), (18, 4, 2, 1176), (18, 4, 3, 904),
   (18, 5, 0, 1170), (18, 5, 1, 1170), (18, 5, 2, 1170), (18, 5, 3, 1170), (18, 5, 4, 920),
   (18, 6, 0, 1141), (18, 6, 1, 1141), (18, 6, 2, 1141), (18, 6, 3, 1141), (18, 6, 4, 1141),
   (18, 6, 5, 914), (18, 7, 0, 1087), (18, 7, 1, 1087), (18, 7, 2, 1087), (18, 7, 3, 1087),
   (18, 7, 4, 1087), (18, 7, 5, 1087), (18, 7, 6, 885), (18, 8, 0, 1013), (18, 8, 1, 1013),
   (18, 8, 2, 1013), (18, 8, 3, 1013), (18, 8, 4, 1013), (18, 8, 5, 1013), (18, 8, 6, 1013),
   (18, 8, 7, 831), (18, 9, 0, 923), (18, 9, 1, 923), (18, 9, 2, 923), (18, 9, 3, 923),
   (18, 9, 4, 923), (18, 9, 5, 923), (18, 9, 6, 923), (18, 9, 7, 923), (18, 9, 8, 757),
   (18, 10, 0, 819), (18, 10, 1, 819), (18, 10, 2, 819), (18, 10, 3, 819), (18, 10, 4, 819),
   (18, 10, 5, 819), (18, 10, 6, 819), (18, 10, 7, 819), (18, 10, 8, 819), (18, 10, 9, 667),
   (18, 11, 0, 706), (18, 11, 1, 706), (18, 11, 2, 706), (18, 11, 3, 706), (18, 11, 4, 706),
   (18, 11, 5, 706), (18, 11, 6, 706), (18, 11, 7, 706), (18, 11, 8, 706), (18, 11, 9, 706),
   (18, 11, 10, 563), (18, 12, 0, 586), (18, 12, 1, 586), (18, 12, 2, 586), (18, 12, 3, 586),
   (18, 12, 4, 586), (18, 12, 5, 586), (18, 12, 6, 586), (18, 12, 7, 586), (18, 12, 8, 586),
   (18, 12, 9, 586), (18, 12, 10, 586), (18, 12, 11, 450), (18, 13, 0, 461), (18, 13, 1, 461),
   (18, 13, 2, 461), (18, 13, 3, 461), (18, 13, 4, 461), (18, 13, 5, 461), (18, 13, 6, 461),
   (18, 13, 7, 461), (18, 13, 8, 461), (18, 13, 9, 461), (18, 13, 10, 461), (18, 13, 11, 461),
   (18, 13, 12, 330), (18, 14, 0, 336), (18, 14, 1, 336), (18, 14, 2, 336), (18, 14, 3, 336),
   (18, 14, 4, 336), (18, 14, 5, 336), (18, 14, 6, 336), (18, 14, 7, 336), (18, 14, 8, 336),
   (18, 14, 9, 336), (18, 14, 10, 336), (18, 14, 11, 336), (18, 14, 12, 336), (18, 14, 13, 205),
   (18, 15, 0, 216), (18, 15, 1, 216), (18, 15, 2, 216), (18, 15, 3, 216), (18, 15, 4, 216),
   (18, 15, 5, 216), (18, 15, 6, 216), (18, 15, 7, 216), (18, 15, 8, 216), (18, 15, 9, 216),
   (18, 15, 10, 216), (18, 15, 11, 216), (18, 15, 12, 216), (18, 15, 13, 170), (18, 15, 14, 80),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 74), (18, 16, 9, 69),
   (18, 16, 10, 64), (18, 16, 11, 57), (18, 16, 12, 47), (18, 16, 13, 32), (18, 16, 14, 7)]

theorem tableRppW_18_27_8_pass :
    ∀ e ∈ tableRppW_18_27_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 55/16`, `M = 2048`. -/
def tableRppW_18_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1176), (18, 4, 1, 1176), (18, 4, 2, 1176), (18, 4, 3, 904),
   (18, 5, 0, 1168), (18, 5, 1, 1168), (18, 5, 2, 1168), (18, 5, 3, 1168), (18, 5, 4, 920),
   (18, 6, 0, 1140), (18, 6, 1, 1140), (18, 6, 2, 1140), (18, 6, 3, 1140), (18, 6, 4, 1140),
   (18, 6, 5, 912), (18, 7, 0, 1086), (18, 7, 1, 1086), (18, 7, 2, 1086), (18, 7, 3, 1086),
   (18, 7, 4, 1086), (18, 7, 5, 1086), (18, 7, 6, 884), (18, 8, 0, 1011), (18, 8, 1, 1011),
   (18, 8, 2, 1011), (18, 8, 3, 1011), (18, 8, 4, 1011), (18, 8, 5, 1011), (18, 8, 6, 1011),
   (18, 8, 7, 830), (18, 9, 0, 921), (18, 9, 1, 921), (18, 9, 2, 921), (18, 9, 3, 921),
   (18, 9, 4, 921), (18, 9, 5, 921), (18, 9, 6, 921), (18, 9, 7, 921), (18, 9, 8, 755),
   (18, 10, 0, 818), (18, 10, 1, 818), (18, 10, 2, 818), (18, 10, 3, 818), (18, 10, 4, 818),
   (18, 10, 5, 818), (18, 10, 6, 818), (18, 10, 7, 818), (18, 10, 8, 818), (18, 10, 9, 665),
   (18, 11, 0, 705), (18, 11, 1, 705), (18, 11, 2, 705), (18, 11, 3, 705), (18, 11, 4, 705),
   (18, 11, 5, 705), (18, 11, 6, 705), (18, 11, 7, 705), (18, 11, 8, 705), (18, 11, 9, 705),
   (18, 11, 10, 562), (18, 12, 0, 584), (18, 12, 1, 584), (18, 12, 2, 584), (18, 12, 3, 584),
   (18, 12, 4, 584), (18, 12, 5, 584), (18, 12, 6, 584), (18, 12, 7, 584), (18, 12, 8, 584),
   (18, 12, 9, 584), (18, 12, 10, 584), (18, 12, 11, 449), (18, 13, 0, 460), (18, 13, 1, 460),
   (18, 13, 2, 460), (18, 13, 3, 460), (18, 13, 4, 460), (18, 13, 5, 460), (18, 13, 6, 460),
   (18, 13, 7, 460), (18, 13, 8, 460), (18, 13, 9, 460), (18, 13, 10, 460), (18, 13, 11, 460),
   (18, 13, 12, 328), (18, 14, 0, 335), (18, 14, 1, 335), (18, 14, 2, 335), (18, 14, 3, 335),
   (18, 14, 4, 335), (18, 14, 5, 335), (18, 14, 6, 335), (18, 14, 7, 335), (18, 14, 8, 335),
   (18, 14, 9, 335), (18, 14, 10, 335), (18, 14, 11, 335), (18, 14, 12, 335), (18, 14, 13, 204),
   (18, 15, 0, 215), (18, 15, 1, 215), (18, 15, 2, 215), (18, 15, 3, 215), (18, 15, 4, 215),
   (18, 15, 5, 215), (18, 15, 6, 215), (18, 15, 7, 215), (18, 15, 8, 215), (18, 15, 9, 215),
   (18, 15, 10, 215), (18, 15, 11, 215), (18, 15, 12, 215), (18, 15, 13, 169), (18, 15, 14, 79),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 73), (18, 16, 9, 69),
   (18, 16, 10, 63), (18, 16, 11, 56), (18, 16, 12, 46), (18, 16, 13, 31), (18, 16, 14, 6)]

theorem tableRppW_18_55_16_pass :
    ∀ e ∈ tableRppW_18_55_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 57/16`, `M = 2048`. -/
def tableRppW_18_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1175), (18, 4, 1, 1175), (18, 4, 2, 1175), (18, 4, 3, 904),
   (18, 5, 0, 1165), (18, 5, 1, 1165), (18, 5, 2, 1165), (18, 5, 3, 1165), (18, 5, 4, 919),
   (18, 6, 0, 1136), (18, 6, 1, 1136), (18, 6, 2, 1136), (18, 6, 3, 1136), (18, 6, 4, 1136),
   (18, 6, 5, 909), (18, 7, 0, 1082), (18, 7, 1, 1082), (18, 7, 2, 1082), (18, 7, 3, 1082),
   (18, 7, 4, 1082), (18, 7, 5, 1082), (18, 7, 6, 880), (18, 8, 0, 1008), (18, 8, 1, 1008),
   (18, 8, 2, 1008), (18, 8, 3, 1008), (18, 8, 4, 1008), (18, 8, 5, 1008), (18, 8, 6, 1008),
   (18, 8, 7, 826), (18, 9, 0, 918), (18, 9, 1, 918), (18, 9, 2, 918), (18, 9, 3, 918),
   (18, 9, 4, 918), (18, 9, 5, 918), (18, 9, 6, 918), (18, 9, 7, 918), (18, 9, 8, 752),
   (18, 10, 0, 815), (18, 10, 1, 815), (18, 10, 2, 815), (18, 10, 3, 815), (18, 10, 4, 815),
   (18, 10, 5, 815), (18, 10, 6, 815), (18, 10, 7, 815), (18, 10, 8, 815), (18, 10, 9, 662),
   (18, 11, 0, 702), (18, 11, 1, 702), (18, 11, 2, 702), (18, 11, 3, 702), (18, 11, 4, 702),
   (18, 11, 5, 702), (18, 11, 6, 702), (18, 11, 7, 702), (18, 11, 8, 702), (18, 11, 9, 702),
   (18, 11, 10, 559), (18, 12, 0, 582), (18, 12, 1, 582), (18, 12, 2, 582), (18, 12, 3, 582),
   (18, 12, 4, 582), (18, 12, 5, 582), (18, 12, 6, 582), (18, 12, 7, 582), (18, 12, 8, 582),
   (18, 12, 9, 582), (18, 12, 10, 582), (18, 12, 11, 446), (18, 13, 0, 458), (18, 13, 1, 458),
   (18, 13, 2, 458), (18, 13, 3, 458), (18, 13, 4, 458), (18, 13, 5, 458), (18, 13, 6, 458),
   (18, 13, 7, 458), (18, 13, 8, 458), (18, 13, 9, 458), (18, 13, 10, 458), (18, 13, 11, 458),
   (18, 13, 12, 326), (18, 14, 0, 333), (18, 14, 1, 333), (18, 14, 2, 333), (18, 14, 3, 333),
   (18, 14, 4, 333), (18, 14, 5, 333), (18, 14, 6, 333), (18, 14, 7, 333), (18, 14, 8, 333),
   (18, 14, 9, 333), (18, 14, 10, 333), (18, 14, 11, 333), (18, 14, 12, 333), (18, 14, 13, 202),
   (18, 15, 0, 213), (18, 15, 1, 213), (18, 15, 2, 213), (18, 15, 3, 213), (18, 15, 4, 213),
   (18, 15, 5, 213), (18, 15, 6, 213), (18, 15, 7, 213), (18, 15, 8, 213), (18, 15, 9, 213),
   (18, 15, 10, 213), (18, 15, 11, 213), (18, 15, 12, 213), (18, 15, 13, 167), (18, 15, 14, 77),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 72), (18, 16, 9, 68),
   (18, 16, 10, 62), (18, 16, 11, 55), (18, 16, 12, 45), (18, 16, 13, 30), (18, 16, 14, 5)]

theorem tableRppW_18_57_16_pass :
    ∀ e ∈ tableRppW_18_57_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 15/4`, `M = 2048`. -/
def tableRppW_18_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1161), (18, 5, 1, 1161), (18, 5, 2, 1161), (18, 5, 3, 1161), (18, 5, 4, 918),
   (18, 6, 0, 1131), (18, 6, 1, 1131), (18, 6, 2, 1131), (18, 6, 3, 1131), (18, 6, 4, 1131),
   (18, 6, 5, 905), (18, 7, 0, 1077), (18, 7, 1, 1077), (18, 7, 2, 1077), (18, 7, 3, 1077),
   (18, 7, 4, 1077), (18, 7, 5, 1077), (18, 7, 6, 875), (18, 8, 0, 1003), (18, 8, 1, 1003),
   (18, 8, 2, 1003), (18, 8, 3, 1003), (18, 8, 4, 1003), (18, 8, 5, 1003), (18, 8, 6, 1003),
   (18, 8, 7, 821), (18, 9, 0, 913), (18, 9, 1, 913), (18, 9, 2, 913), (18, 9, 3, 913),
   (18, 9, 4, 913), (18, 9, 5, 913), (18, 9, 6, 913), (18, 9, 7, 913), (18, 9, 8, 747),
   (18, 10, 0, 810), (18, 10, 1, 810), (18, 10, 2, 810), (18, 10, 3, 810), (18, 10, 4, 810),
   (18, 10, 5, 810), (18, 10, 6, 810), (18, 10, 7, 810), (18, 10, 8, 810), (18, 10, 9, 657),
   (18, 11, 0, 698), (18, 11, 1, 698), (18, 11, 2, 698), (18, 11, 3, 698), (18, 11, 4, 698),
   (18, 11, 5, 698), (18, 11, 6, 698), (18, 11, 7, 698), (18, 11, 8, 698), (18, 11, 9, 698),
   (18, 11, 10, 554), (18, 12, 0, 578), (18, 12, 1, 578), (18, 12, 2, 578), (18, 12, 3, 578),
   (18, 12, 4, 578), (18, 12, 5, 578), (18, 12, 6, 578), (18, 12, 7, 578), (18, 12, 8, 578),
   (18, 12, 9, 578), (18, 12, 10, 578), (18, 12, 11, 442), (18, 13, 0, 455), (18, 13, 1, 455),
   (18, 13, 2, 455), (18, 13, 3, 455), (18, 13, 4, 455), (18, 13, 5, 455), (18, 13, 6, 455),
   (18, 13, 7, 455), (18, 13, 8, 455), (18, 13, 9, 455), (18, 13, 10, 455), (18, 13, 11, 455),
   (18, 13, 12, 322), (18, 14, 0, 331), (18, 14, 1, 331), (18, 14, 2, 331), (18, 14, 3, 331),
   (18, 14, 4, 331), (18, 14, 5, 331), (18, 14, 6, 331), (18, 14, 7, 331), (18, 14, 8, 331),
   (18, 14, 9, 331), (18, 14, 10, 331), (18, 14, 11, 331), (18, 14, 12, 331), (18, 14, 13, 199),
   (18, 15, 0, 211), (18, 15, 1, 211), (18, 15, 2, 211), (18, 15, 3, 211), (18, 15, 4, 211),
   (18, 15, 5, 211), (18, 15, 6, 211), (18, 15, 7, 211), (18, 15, 8, 211), (18, 15, 9, 211),
   (18, 15, 10, 211), (18, 15, 11, 211), (18, 15, 12, 211), (18, 15, 13, 165), (18, 15, 14, 75),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 71), (18, 16, 9, 66),
   (18, 16, 10, 61), (18, 16, 11, 53), (18, 16, 12, 43), (18, 16, 13, 28), (18, 16, 14, 3)]

theorem tableRppW_18_15_4_pass :
    ∀ e ∈ tableRppW_18_15_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 61/16`, `M = 2048`. -/
def tableRppW_18_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1160), (18, 5, 1, 1160), (18, 5, 2, 1160), (18, 5, 3, 1160), (18, 5, 4, 918),
   (18, 6, 0, 1129), (18, 6, 1, 1129), (18, 6, 2, 1129), (18, 6, 3, 1129), (18, 6, 4, 1129),
   (18, 6, 5, 904), (18, 7, 0, 1075), (18, 7, 1, 1075), (18, 7, 2, 1075), (18, 7, 3, 1075),
   (18, 7, 4, 1075), (18, 7, 5, 1075), (18, 7, 6, 873), (18, 8, 0, 1001), (18, 8, 1, 1001),
   (18, 8, 2, 1001), (18, 8, 3, 1001), (18, 8, 4, 1001), (18, 8, 5, 1001), (18, 8, 6, 1001),
   (18, 8, 7, 819), (18, 9, 0, 911), (18, 9, 1, 911), (18, 9, 2, 911), (18, 9, 3, 911),
   (18, 9, 4, 911), (18, 9, 5, 911), (18, 9, 6, 911), (18, 9, 7, 911), (18, 9, 8, 745),
   (18, 10, 0, 809), (18, 10, 1, 809), (18, 10, 2, 809), (18, 10, 3, 809), (18, 10, 4, 809),
   (18, 10, 5, 809), (18, 10, 6, 809), (18, 10, 7, 809), (18, 10, 8, 809), (18, 10, 9, 655),
   (18, 11, 0, 696), (18, 11, 1, 696), (18, 11, 2, 696), (18, 11, 3, 696), (18, 11, 4, 696),
   (18, 11, 5, 696), (18, 11, 6, 696), (18, 11, 7, 696), (18, 11, 8, 696), (18, 11, 9, 696),
   (18, 11, 10, 553), (18, 12, 0, 577), (18, 12, 1, 577), (18, 12, 2, 577), (18, 12, 3, 577),
   (18, 12, 4, 577), (18, 12, 5, 577), (18, 12, 6, 577), (18, 12, 7, 577), (18, 12, 8, 577),
   (18, 12, 9, 577), (18, 12, 10, 577), (18, 12, 11, 440), (18, 13, 0, 453), (18, 13, 1, 453),
   (18, 13, 2, 453), (18, 13, 3, 453), (18, 13, 4, 453), (18, 13, 5, 453), (18, 13, 6, 453),
   (18, 13, 7, 453), (18, 13, 8, 453), (18, 13, 9, 453), (18, 13, 10, 453), (18, 13, 11, 453),
   (18, 13, 12, 321), (18, 14, 0, 330), (18, 14, 1, 330), (18, 14, 2, 330), (18, 14, 3, 330),
   (18, 14, 4, 330), (18, 14, 5, 330), (18, 14, 6, 330), (18, 14, 7, 330), (18, 14, 8, 330),
   (18, 14, 9, 330), (18, 14, 10, 330), (18, 14, 11, 330), (18, 14, 12, 330), (18, 14, 13, 197),
   (18, 15, 0, 211), (18, 15, 1, 211), (18, 15, 2, 211), (18, 15, 3, 211), (18, 15, 4, 211),
   (18, 15, 5, 211), (18, 15, 6, 211), (18, 15, 7, 211), (18, 15, 8, 211), (18, 15, 9, 211),
   (18, 15, 10, 211), (18, 15, 11, 211), (18, 15, 12, 211), (18, 15, 13, 164), (18, 15, 14, 74),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 74), (18, 16, 8, 70), (18, 16, 9, 66),
   (18, 16, 10, 60), (18, 16, 11, 53), (18, 16, 12, 43), (18, 16, 13, 27), (18, 16, 14, 3)]

theorem tableRppW_18_61_16_pass :
    ∀ e ∈ tableRppW_18_61_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 31/8`, `M = 2048`. -/
def tableRppW_18_31_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1159), (18, 5, 1, 1159), (18, 5, 2, 1159), (18, 5, 3, 1159), (18, 5, 4, 918),
   (18, 6, 0, 1127), (18, 6, 1, 1127), (18, 6, 2, 1127), (18, 6, 3, 1127), (18, 6, 4, 1127),
   (18, 6, 5, 903), (18, 7, 0, 1074), (18, 7, 1, 1074), (18, 7, 2, 1074), (18, 7, 3, 1074),
   (18, 7, 4, 1074), (18, 7, 5, 1074), (18, 7, 6, 871), (18, 8, 0, 1000), (18, 8, 1, 1000),
   (18, 8, 2, 1000), (18, 8, 3, 1000), (18, 8, 4, 1000), (18, 8, 5, 1000), (18, 8, 6, 1000),
   (18, 8, 7, 818), (18, 9, 0, 910), (18, 9, 1, 910), (18, 9, 2, 910), (18, 9, 3, 910),
   (18, 9, 4, 910), (18, 9, 5, 910), (18, 9, 6, 910), (18, 9, 7, 910), (18, 9, 8, 744),
   (18, 10, 0, 807), (18, 10, 1, 807), (18, 10, 2, 807), (18, 10, 3, 807), (18, 10, 4, 807),
   (18, 10, 5, 807), (18, 10, 6, 807), (18, 10, 7, 807), (18, 10, 8, 807), (18, 10, 9, 654),
   (18, 11, 0, 695), (18, 11, 1, 695), (18, 11, 2, 695), (18, 11, 3, 695), (18, 11, 4, 695),
   (18, 11, 5, 695), (18, 11, 6, 695), (18, 11, 7, 695), (18, 11, 8, 695), (18, 11, 9, 695),
   (18, 11, 10, 551), (18, 12, 0, 576), (18, 12, 1, 576), (18, 12, 2, 576), (18, 12, 3, 576),
   (18, 12, 4, 576), (18, 12, 5, 576), (18, 12, 6, 576), (18, 12, 7, 576), (18, 12, 8, 576),
   (18, 12, 9, 576), (18, 12, 10, 576), (18, 12, 11, 439), (18, 13, 0, 452), (18, 13, 1, 452),
   (18, 13, 2, 452), (18, 13, 3, 452), (18, 13, 4, 452), (18, 13, 5, 452), (18, 13, 6, 452),
   (18, 13, 7, 452), (18, 13, 8, 452), (18, 13, 9, 452), (18, 13, 10, 452), (18, 13, 11, 452),
   (18, 13, 12, 320), (18, 14, 0, 329), (18, 14, 1, 329), (18, 14, 2, 329), (18, 14, 3, 329),
   (18, 14, 4, 329), (18, 14, 5, 329), (18, 14, 6, 329), (18, 14, 7, 329), (18, 14, 8, 329),
   (18, 14, 9, 329), (18, 14, 10, 329), (18, 14, 11, 329), (18, 14, 12, 329), (18, 14, 13, 196),
   (18, 15, 0, 210), (18, 15, 1, 210), (18, 15, 2, 210), (18, 15, 3, 210), (18, 15, 4, 210),
   (18, 15, 5, 210), (18, 15, 6, 210), (18, 15, 7, 210), (18, 15, 8, 210), (18, 15, 9, 210),
   (18, 15, 10, 210), (18, 15, 11, 210), (18, 15, 12, 210), (18, 15, 13, 163), (18, 15, 14, 73),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 73), (18, 16, 8, 70), (18, 16, 9, 65),
   (18, 16, 10, 60), (18, 16, 11, 52), (18, 16, 12, 42), (18, 16, 13, 27), (18, 16, 14, 2)]

theorem tableRppW_18_31_8_pass :
    ∀ e ∈ tableRppW_18_31_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 63/16`, `M = 2048`. -/
def tableRppW_18_63_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1158), (18, 5, 1, 1158), (18, 5, 2, 1158), (18, 5, 3, 1158), (18, 5, 4, 918),
   (18, 6, 0, 1126), (18, 6, 1, 1126), (18, 6, 2, 1126), (18, 6, 3, 1126), (18, 6, 4, 1126),
   (18, 6, 5, 902), (18, 7, 0, 1072), (18, 7, 1, 1072), (18, 7, 2, 1072), (18, 7, 3, 1072),
   (18, 7, 4, 1072), (18, 7, 5, 1072), (18, 7, 6, 870), (18, 8, 0, 998), (18, 8, 1, 998),
   (18, 8, 2, 998), (18, 8, 3, 998), (18, 8, 4, 998), (18, 8, 5, 998), (18, 8, 6, 998),
   (18, 8, 7, 816), (18, 9, 0, 908), (18, 9, 1, 908), (18, 9, 2, 908), (18, 9, 3, 908),
   (18, 9, 4, 908), (18, 9, 5, 908), (18, 9, 6, 908), (18, 9, 7, 908), (18, 9, 8, 742),
   (18, 10, 0, 806), (18, 10, 1, 806), (18, 10, 2, 806), (18, 10, 3, 806), (18, 10, 4, 806),
   (18, 10, 5, 806), (18, 10, 6, 806), (18, 10, 7, 806), (18, 10, 8, 806), (18, 10, 9, 652),
   (18, 11, 0, 694), (18, 11, 1, 694), (18, 11, 2, 694), (18, 11, 3, 694), (18, 11, 4, 694),
   (18, 11, 5, 694), (18, 11, 6, 694), (18, 11, 7, 694), (18, 11, 8, 694), (18, 11, 9, 694),
   (18, 11, 10, 550), (18, 12, 0, 575), (18, 12, 1, 575), (18, 12, 2, 575), (18, 12, 3, 575),
   (18, 12, 4, 575), (18, 12, 5, 575), (18, 12, 6, 575), (18, 12, 7, 575), (18, 12, 8, 575),
   (18, 12, 9, 575), (18, 12, 10, 575), (18, 12, 11, 438), (18, 13, 0, 451), (18, 13, 1, 451),
   (18, 13, 2, 451), (18, 13, 3, 451), (18, 13, 4, 451), (18, 13, 5, 451), (18, 13, 6, 451),
   (18, 13, 7, 451), (18, 13, 8, 451), (18, 13, 9, 451), (18, 13, 10, 451), (18, 13, 11, 451),
   (18, 13, 12, 319), (18, 14, 0, 328), (18, 14, 1, 328), (18, 14, 2, 328), (18, 14, 3, 328),
   (18, 14, 4, 328), (18, 14, 5, 328), (18, 14, 6, 328), (18, 14, 7, 328), (18, 14, 8, 328),
   (18, 14, 9, 328), (18, 14, 10, 328), (18, 14, 11, 328), (18, 14, 12, 328), (18, 14, 13, 195),
   (18, 15, 0, 209), (18, 15, 1, 209), (18, 15, 2, 209), (18, 15, 3, 209), (18, 15, 4, 209),
   (18, 15, 5, 209), (18, 15, 6, 209), (18, 15, 7, 209), (18, 15, 8, 209), (18, 15, 9, 209),
   (18, 15, 10, 209), (18, 15, 11, 209), (18, 15, 12, 209), (18, 15, 13, 163), (18, 15, 14, 72),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 74), (18, 16, 7, 73), (18, 16, 8, 69), (18, 16, 9, 65),
   (18, 16, 10, 59), (18, 16, 11, 52), (18, 16, 12, 42), (18, 16, 13, 26), (18, 16, 14, 2)]

theorem tableRppW_18_63_16_pass :
    ∀ e ∈ tableRppW_18_63_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((63 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 69/16`, `M = 2048`. -/
def tableRppW_18_69_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1155), (18, 5, 1, 1155), (18, 5, 2, 1155), (18, 5, 3, 1155), (18, 5, 4, 918),
   (18, 6, 0, 1116), (18, 6, 1, 1116), (18, 6, 2, 1116), (18, 6, 3, 1116), (18, 6, 4, 1116),
   (18, 6, 5, 899), (18, 7, 0, 1063), (18, 7, 1, 1063), (18, 7, 2, 1063), (18, 7, 3, 1063),
   (18, 7, 4, 1063), (18, 7, 5, 1063), (18, 7, 6, 860), (18, 8, 0, 989), (18, 8, 1, 989),
   (18, 8, 2, 989), (18, 8, 3, 989), (18, 8, 4, 989), (18, 8, 5, 989), (18, 8, 6, 989),
   (18, 8, 7, 807), (18, 9, 0, 900), (18, 9, 1, 900), (18, 9, 2, 900), (18, 9, 3, 900),
   (18, 9, 4, 900), (18, 9, 5, 900), (18, 9, 6, 900), (18, 9, 7, 900), (18, 9, 8, 733),
   (18, 10, 0, 798), (18, 10, 1, 798), (18, 10, 2, 798), (18, 10, 3, 798), (18, 10, 4, 798),
   (18, 10, 5, 798), (18, 10, 6, 798), (18, 10, 7, 798), (18, 10, 8, 798), (18, 10, 9, 644),
   (18, 11, 0, 687), (18, 11, 1, 687), (18, 11, 2, 687), (18, 11, 3, 687), (18, 11, 4, 687),
   (18, 11, 5, 687), (18, 11, 6, 687), (18, 11, 7, 687), (18, 11, 8, 687), (18, 11, 9, 687),
   (18, 11, 10, 542), (18, 12, 0, 568), (18, 12, 1, 568), (18, 12, 2, 568), (18, 12, 3, 568),
   (18, 12, 4, 568), (18, 12, 5, 568), (18, 12, 6, 568), (18, 12, 7, 568), (18, 12, 8, 568),
   (18, 12, 9, 568), (18, 12, 10, 568), (18, 12, 11, 431), (18, 13, 0, 446), (18, 13, 1, 446),
   (18, 13, 2, 446), (18, 13, 3, 446), (18, 13, 4, 446), (18, 13, 5, 446), (18, 13, 6, 446),
   (18, 13, 7, 446), (18, 13, 8, 446), (18, 13, 9, 446), (18, 13, 10, 446), (18, 13, 11, 446),
   (18, 13, 12, 312), (18, 14, 0, 323), (18, 14, 1, 323), (18, 14, 2, 323), (18, 14, 3, 323),
   (18, 14, 4, 323), (18, 14, 5, 323), (18, 14, 6, 323), (18, 14, 7, 323), (18, 14, 8, 323),
   (18, 14, 9, 323), (18, 14, 10, 323), (18, 14, 11, 323), (18, 14, 12, 323), (18, 14, 13, 190),
   (18, 15, 0, 206), (18, 15, 1, 206), (18, 15, 2, 206), (18, 15, 3, 206), (18, 15, 4, 206),
   (18, 15, 5, 206), (18, 15, 6, 206), (18, 15, 7, 206), (18, 15, 8, 206), (18, 15, 9, 206),
   (18, 15, 10, 206), (18, 15, 11, 206), (18, 15, 12, 206), (18, 15, 13, 159), (18, 15, 14, 67),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 74), (18, 16, 6, 73), (18, 16, 7, 70), (18, 16, 8, 67), (18, 16, 9, 62),
   (18, 16, 10, 57), (18, 16, 11, 49), (18, 16, 12, 39), (18, 16, 13, 24)]

theorem tableRppW_18_69_16_pass :
    ∀ e ∈ tableRppW_18_69_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 75/16`, `M = 2048`. -/
def tableRppW_18_75_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1154), (18, 5, 1, 1154), (18, 5, 2, 1154), (18, 5, 3, 1154), (18, 5, 4, 918),
   (18, 6, 0, 1111), (18, 6, 1, 1111), (18, 6, 2, 1111), (18, 6, 3, 1111), (18, 6, 4, 1111),
   (18, 6, 5, 898), (18, 7, 0, 1054), (18, 7, 1, 1054), (18, 7, 2, 1054), (18, 7, 3, 1054),
   (18, 7, 4, 1054), (18, 7, 5, 1054), (18, 7, 6, 855), (18, 8, 0, 981), (18, 8, 1, 981),
   (18, 8, 2, 981), (18, 8, 3, 981), (18, 8, 4, 981), (18, 8, 5, 981), (18, 8, 6, 981),
   (18, 8, 7, 798), (18, 9, 0, 892), (18, 9, 1, 892), (18, 9, 2, 892), (18, 9, 3, 892),
   (18, 9, 4, 892), (18, 9, 5, 892), (18, 9, 6, 892), (18, 9, 7, 892), (18, 9, 8, 725),
   (18, 10, 0, 791), (18, 10, 1, 791), (18, 10, 2, 791), (18, 10, 3, 791), (18, 10, 4, 791),
   (18, 10, 5, 791), (18, 10, 6, 791), (18, 10, 7, 791), (18, 10, 8, 791), (18, 10, 9, 636),
   (18, 11, 0, 680), (18, 11, 1, 680), (18, 11, 2, 680), (18, 11, 3, 680), (18, 11, 4, 680),
   (18, 11, 5, 680), (18, 11, 6, 680), (18, 11, 7, 680), (18, 11, 8, 680), (18, 11, 9, 680),
   (18, 11, 10, 535), (18, 12, 0, 562), (18, 12, 1, 562), (18, 12, 2, 562), (18, 12, 3, 562),
   (18, 12, 4, 562), (18, 12, 5, 562), (18, 12, 6, 562), (18, 12, 7, 562), (18, 12, 8, 562),
   (18, 12, 9, 562), (18, 12, 10, 562), (18, 12, 11, 424), (18, 13, 0, 441), (18, 13, 1, 441),
   (18, 13, 2, 441), (18, 13, 3, 441), (18, 13, 4, 441), (18, 13, 5, 441), (18, 13, 6, 441),
   (18, 13, 7, 441), (18, 13, 8, 441), (18, 13, 9, 441), (18, 13, 10, 441), (18, 13, 11, 441),
   (18, 13, 12, 306), (18, 14, 0, 319), (18, 14, 1, 319), (18, 14, 2, 319), (18, 14, 3, 319),
   (18, 14, 4, 319), (18, 14, 5, 319), (18, 14, 6, 319), (18, 14, 7, 319), (18, 14, 8, 319),
   (18, 14, 9, 319), (18, 14, 10, 319), (18, 14, 11, 319), (18, 14, 12, 319), (18, 14, 13, 185),
   (18, 15, 0, 203), (18, 15, 1, 203), (18, 15, 2, 203), (18, 15, 3, 203), (18, 15, 4, 203),
   (18, 15, 5, 203), (18, 15, 6, 203), (18, 15, 7, 203), (18, 15, 8, 203), (18, 15, 9, 203),
   (18, 15, 10, 203), (18, 15, 11, 203), (18, 15, 12, 203), (18, 15, 13, 155), (18, 15, 14, 63),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 74),
   (18, 16, 5, 73), (18, 16, 6, 71), (18, 16, 7, 68), (18, 16, 8, 64), (18, 16, 9, 60),
   (18, 16, 10, 54), (18, 16, 11, 47), (18, 16, 12, 36), (18, 16, 13, 21)]

theorem tableRppW_18_75_16_pass :
    ∀ e ∈ tableRppW_18_75_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((75 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 85/16`, `M = 2048`. -/
def tableRppW_18_85_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1154), (18, 5, 1, 1154), (18, 5, 2, 1154), (18, 5, 3, 1154), (18, 5, 4, 918),
   (18, 6, 0, 1109), (18, 6, 1, 1109), (18, 6, 2, 1109), (18, 6, 3, 1109), (18, 6, 4, 1109),
   (18, 6, 5, 898), (18, 7, 0, 1044), (18, 7, 1, 1044), (18, 7, 2, 1044), (18, 7, 3, 1044),
   (18, 7, 4, 1044), (18, 7, 5, 1044), (18, 7, 6, 853), (18, 8, 0, 969), (18, 8, 1, 969),
   (18, 8, 2, 969), (18, 8, 3, 969), (18, 8, 4, 969), (18, 8, 5, 969), (18, 8, 6, 969),
   (18, 8, 7, 788), (18, 9, 0, 881), (18, 9, 1, 881), (18, 9, 2, 881), (18, 9, 3, 881),
   (18, 9, 4, 881), (18, 9, 5, 881), (18, 9, 6, 881), (18, 9, 7, 881), (18, 9, 8, 713),
   (18, 10, 0, 781), (18, 10, 1, 781), (18, 10, 2, 781), (18, 10, 3, 781), (18, 10, 4, 781),
   (18, 10, 5, 781), (18, 10, 6, 781), (18, 10, 7, 781), (18, 10, 8, 781), (18, 10, 9, 625),
   (18, 11, 0, 671), (18, 11, 1, 671), (18, 11, 2, 671), (18, 11, 3, 671), (18, 11, 4, 671),
   (18, 11, 5, 671), (18, 11, 6, 671), (18, 11, 7, 671), (18, 11, 8, 671), (18, 11, 9, 671),
   (18, 11, 10, 525), (18, 12, 0, 554), (18, 12, 1, 554), (18, 12, 2, 554), (18, 12, 3, 554),
   (18, 12, 4, 554), (18, 12, 5, 554), (18, 12, 6, 554), (18, 12, 7, 554), (18, 12, 8, 554),
   (18, 12, 9, 554), (18, 12, 10, 554), (18, 12, 11, 415), (18, 13, 0, 434), (18, 13, 1, 434),
   (18, 13, 2, 434), (18, 13, 3, 434), (18, 13, 4, 434), (18, 13, 5, 434), (18, 13, 6, 434),
   (18, 13, 7, 434), (18, 13, 8, 434), (18, 13, 9, 434), (18, 13, 10, 434), (18, 13, 11, 434),
   (18, 13, 12, 298), (18, 14, 0, 314), (18, 14, 1, 314), (18, 14, 2, 314), (18, 14, 3, 314),
   (18, 14, 4, 314), (18, 14, 5, 314), (18, 14, 6, 314), (18, 14, 7, 314), (18, 14, 8, 314),
   (18, 14, 9, 314), (18, 14, 10, 314), (18, 14, 11, 314), (18, 14, 12, 314), (18, 14, 13, 178),
   (18, 15, 0, 199), (18, 15, 1, 199), (18, 15, 2, 199), (18, 15, 3, 199), (18, 15, 4, 199),
   (18, 15, 5, 199), (18, 15, 6, 199), (18, 15, 7, 199), (18, 15, 8, 199), (18, 15, 9, 199),
   (18, 15, 10, 199), (18, 15, 11, 199), (18, 15, 12, 199), (18, 15, 13, 151), (18, 15, 14, 58),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 74), (18, 16, 4, 72),
   (18, 16, 5, 70), (18, 16, 6, 68), (18, 16, 7, 65), (18, 16, 8, 61), (18, 16, 9, 57),
   (18, 16, 10, 51), (18, 16, 11, 44), (18, 16, 12, 33), (18, 16, 13, 17)]

theorem tableRppW_18_85_16_pass :
    ∀ e ∈ tableRppW_18_85_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((85 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 11/2`, `M = 2048`. -/
def tableRppW_18_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1154), (18, 5, 1, 1154), (18, 5, 2, 1154), (18, 5, 3, 1154), (18, 5, 4, 918),
   (18, 6, 0, 1109), (18, 6, 1, 1109), (18, 6, 2, 1109), (18, 6, 3, 1109), (18, 6, 4, 1109),
   (18, 6, 5, 898), (18, 7, 0, 1043), (18, 7, 1, 1043), (18, 7, 2, 1043), (18, 7, 3, 1043),
   (18, 7, 4, 1043), (18, 7, 5, 1043), (18, 7, 6, 853), (18, 8, 0, 966), (18, 8, 1, 966),
   (18, 8, 2, 966), (18, 8, 3, 966), (18, 8, 4, 966), (18, 8, 5, 966), (18, 8, 6, 966),
   (18, 8, 7, 787), (18, 9, 0, 878), (18, 9, 1, 878), (18, 9, 2, 878), (18, 9, 3, 878),
   (18, 9, 4, 878), (18, 9, 5, 878), (18, 9, 6, 878), (18, 9, 7, 878), (18, 9, 8, 710),
   (18, 10, 0, 778), (18, 10, 1, 778), (18, 10, 2, 778), (18, 10, 3, 778), (18, 10, 4, 778),
   (18, 10, 5, 778), (18, 10, 6, 778), (18, 10, 7, 778), (18, 10, 8, 778), (18, 10, 9, 622),
   (18, 11, 0, 668), (18, 11, 1, 668), (18, 11, 2, 668), (18, 11, 3, 668), (18, 11, 4, 668),
   (18, 11, 5, 668), (18, 11, 6, 668), (18, 11, 7, 668), (18, 11, 8, 668), (18, 11, 9, 668),
   (18, 11, 10, 522), (18, 12, 0, 552), (18, 12, 1, 552), (18, 12, 2, 552), (18, 12, 3, 552),
   (18, 12, 4, 552), (18, 12, 5, 552), (18, 12, 6, 552), (18, 12, 7, 552), (18, 12, 8, 552),
   (18, 12, 9, 552), (18, 12, 10, 552), (18, 12, 11, 412), (18, 13, 0, 432), (18, 13, 1, 432),
   (18, 13, 2, 432), (18, 13, 3, 432), (18, 13, 4, 432), (18, 13, 5, 432), (18, 13, 6, 432),
   (18, 13, 7, 432), (18, 13, 8, 432), (18, 13, 9, 432), (18, 13, 10, 432), (18, 13, 11, 432),
   (18, 13, 12, 296), (18, 14, 0, 312), (18, 14, 1, 312), (18, 14, 2, 312), (18, 14, 3, 312),
   (18, 14, 4, 312), (18, 14, 5, 312), (18, 14, 6, 312), (18, 14, 7, 312), (18, 14, 8, 312),
   (18, 14, 9, 312), (18, 14, 10, 312), (18, 14, 11, 312), (18, 14, 12, 312), (18, 14, 13, 176),
   (18, 15, 0, 197), (18, 15, 1, 197), (18, 15, 2, 197), (18, 15, 3, 197), (18, 15, 4, 197),
   (18, 15, 5, 197), (18, 15, 6, 197), (18, 15, 7, 197), (18, 15, 8, 197), (18, 15, 9, 197),
   (18, 15, 10, 197), (18, 15, 11, 197), (18, 15, 12, 197), (18, 15, 13, 149), (18, 15, 14, 56),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 74), (18, 16, 3, 73), (18, 16, 4, 72),
   (18, 16, 5, 70), (18, 16, 6, 67), (18, 16, 7, 64), (18, 16, 8, 60), (18, 16, 9, 56),
   (18, 16, 10, 50), (18, 16, 11, 43), (18, 16, 12, 32), (18, 16, 13, 17)]

theorem tableRppW_18_11_2_pass :
    ∀ e ∈ tableRppW_18_11_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 6/1`, `M = 2048`. -/
def tableRppW_18_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1154), (18, 5, 1, 1154), (18, 5, 2, 1154), (18, 5, 3, 1154), (18, 5, 4, 918),
   (18, 6, 0, 1109), (18, 6, 1, 1109), (18, 6, 2, 1109), (18, 6, 3, 1109), (18, 6, 4, 1109),
   (18, 6, 5, 898), (18, 7, 0, 1042), (18, 7, 1, 1042), (18, 7, 2, 1042), (18, 7, 3, 1042),
   (18, 7, 4, 1042), (18, 7, 5, 1042), (18, 7, 6, 853), (18, 8, 0, 961), (18, 8, 1, 961),
   (18, 8, 2, 961), (18, 8, 3, 961), (18, 8, 4, 961), (18, 8, 5, 961), (18, 8, 6, 961),
   (18, 8, 7, 786), (18, 9, 0, 871), (18, 9, 1, 871), (18, 9, 2, 871), (18, 9, 3, 871),
   (18, 9, 4, 871), (18, 9, 5, 871), (18, 9, 6, 871), (18, 9, 7, 871), (18, 9, 8, 705),
   (18, 10, 0, 771), (18, 10, 1, 771), (18, 10, 2, 771), (18, 10, 3, 771), (18, 10, 4, 771),
   (18, 10, 5, 771), (18, 10, 6, 771), (18, 10, 7, 771), (18, 10, 8, 771), (18, 10, 9, 615),
   (18, 11, 0, 662), (18, 11, 1, 662), (18, 11, 2, 662), (18, 11, 3, 662), (18, 11, 4, 662),
   (18, 11, 5, 662), (18, 11, 6, 662), (18, 11, 7, 662), (18, 11, 8, 662), (18, 11, 9, 662),
   (18, 11, 10, 515), (18, 12, 0, 546), (18, 12, 1, 546), (18, 12, 2, 546), (18, 12, 3, 546),
   (18, 12, 4, 546), (18, 12, 5, 546), (18, 12, 6, 546), (18, 12, 7, 546), (18, 12, 8, 546),
   (18, 12, 9, 546), (18, 12, 10, 546), (18, 12, 11, 406), (18, 13, 0, 427), (18, 13, 1, 427),
   (18, 13, 2, 427), (18, 13, 3, 427), (18, 13, 4, 427), (18, 13, 5, 427), (18, 13, 6, 427),
   (18, 13, 7, 427), (18, 13, 8, 427), (18, 13, 9, 427), (18, 13, 10, 427), (18, 13, 11, 427),
   (18, 13, 12, 290), (18, 14, 0, 308), (18, 14, 1, 308), (18, 14, 2, 308), (18, 14, 3, 308),
   (18, 14, 4, 308), (18, 14, 5, 308), (18, 14, 6, 308), (18, 14, 7, 308), (18, 14, 8, 308),
   (18, 14, 9, 308), (18, 14, 10, 308), (18, 14, 11, 308), (18, 14, 12, 308), (18, 14, 13, 171),
   (18, 15, 0, 195), (18, 15, 1, 195), (18, 15, 2, 195), (18, 15, 3, 195), (18, 15, 4, 195),
   (18, 15, 5, 195), (18, 15, 6, 195), (18, 15, 7, 195), (18, 15, 8, 195), (18, 15, 9, 195),
   (18, 15, 10, 195), (18, 15, 11, 195), (18, 15, 12, 195), (18, 15, 13, 146), (18, 15, 14, 52),
   (18, 16, 0, 71), (18, 16, 1, 74), (18, 16, 2, 73), (18, 16, 3, 72), (18, 16, 4, 70),
   (18, 16, 5, 68), (18, 16, 6, 65), (18, 16, 7, 62), (18, 16, 8, 59), (18, 16, 9, 54),
   (18, 16, 10, 48), (18, 16, 11, 41), (18, 16, 12, 30), (18, 16, 13, 14)]

theorem tableRppW_18_6_1_pass :
    ∀ e ∈ tableRppW_18_6_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 7/1`, `M = 2048`. -/
def tableRppW_18_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1154), (18, 5, 1, 1154), (18, 5, 2, 1154), (18, 5, 3, 1154), (18, 5, 4, 918),
   (18, 6, 0, 1109), (18, 6, 1, 1109), (18, 6, 2, 1109), (18, 6, 3, 1109), (18, 6, 4, 1109),
   (18, 6, 5, 898), (18, 7, 0, 1042), (18, 7, 1, 1042), (18, 7, 2, 1042), (18, 7, 3, 1042),
   (18, 7, 4, 1042), (18, 7, 5, 1042), (18, 7, 6, 853), (18, 8, 0, 960), (18, 8, 1, 960),
   (18, 8, 2, 960), (18, 8, 3, 960), (18, 8, 4, 960), (18, 8, 5, 960), (18, 8, 6, 960),
   (18, 8, 7, 786), (18, 9, 0, 865), (18, 9, 1, 865), (18, 9, 2, 865), (18, 9, 3, 865),
   (18, 9, 4, 865), (18, 9, 5, 865), (18, 9, 6, 865), (18, 9, 7, 865), (18, 9, 8, 704),
   (18, 10, 0, 761), (18, 10, 1, 761), (18, 10, 2, 761), (18, 10, 3, 761), (18, 10, 4, 761),
   (18, 10, 5, 761), (18, 10, 6, 761), (18, 10, 7, 761), (18, 10, 8, 761), (18, 10, 9, 609),
   (18, 11, 0, 651), (18, 11, 1, 651), (18, 11, 2, 651), (18, 11, 3, 651), (18, 11, 4, 651),
   (18, 11, 5, 651), (18, 11, 6, 651), (18, 11, 7, 651), (18, 11, 8, 651), (18, 11, 9, 651),
   (18, 11, 10, 505), (18, 12, 0, 537), (18, 12, 1, 537), (18, 12, 2, 537), (18, 12, 3, 537),
   (18, 12, 4, 537), (18, 12, 5, 537), (18, 12, 6, 537), (18, 12, 7, 537), (18, 12, 8, 537),
   (18, 12, 9, 537), (18, 12, 10, 537), (18, 12, 11, 395), (18, 13, 0, 420), (18, 13, 1, 420),
   (18, 13, 2, 420), (18, 13, 3, 420), (18, 13, 4, 420), (18, 13, 5, 420), (18, 13, 6, 420),
   (18, 13, 7, 420), (18, 13, 8, 420), (18, 13, 9, 420), (18, 13, 10, 420), (18, 13, 11, 420),
   (18, 13, 12, 281), (18, 14, 0, 302), (18, 14, 1, 302), (18, 14, 2, 302), (18, 14, 3, 302),
   (18, 14, 4, 302), (18, 14, 5, 302), (18, 14, 6, 302), (18, 14, 7, 302), (18, 14, 8, 302),
   (18, 14, 9, 302), (18, 14, 10, 302), (18, 14, 11, 302), (18, 14, 12, 302), (18, 14, 13, 164),
   (18, 15, 0, 190), (18, 15, 1, 190), (18, 15, 2, 190), (18, 15, 3, 190), (18, 15, 4, 190),
   (18, 15, 5, 190), (18, 15, 6, 190), (18, 15, 7, 190), (18, 15, 8, 190), (18, 15, 9, 190),
   (18, 15, 10, 190), (18, 15, 11, 190), (18, 15, 12, 190), (18, 15, 13, 141), (18, 15, 14, 46),
   (18, 16, 0, 71), (18, 16, 1, 72), (18, 16, 2, 70), (18, 16, 3, 69), (18, 16, 4, 67),
   (18, 16, 5, 65), (18, 16, 6, 62), (18, 16, 7, 59), (18, 16, 8, 55), (18, 16, 9, 51),
   (18, 16, 10, 45), (18, 16, 11, 37), (18, 16, 12, 27), (18, 16, 13, 11)]

theorem tableRppW_18_7_1_pass :
    ∀ e ∈ tableRppW_18_7_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 18`, `W_hi = 9/1`, `M = 2048`. -/
def tableRppW_18_9_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 438), (18, 2, 0, 1100), (18, 2, 1, 702), (18, 3, 0, 1160), (18, 3, 1, 1160),
   (18, 3, 2, 844), (18, 4, 0, 1174), (18, 4, 1, 1174), (18, 4, 2, 1174), (18, 4, 3, 904),
   (18, 5, 0, 1154), (18, 5, 1, 1154), (18, 5, 2, 1154), (18, 5, 3, 1154), (18, 5, 4, 918),
   (18, 6, 0, 1109), (18, 6, 1, 1109), (18, 6, 2, 1109), (18, 6, 3, 1109), (18, 6, 4, 1109),
   (18, 6, 5, 898), (18, 7, 0, 1042), (18, 7, 1, 1042), (18, 7, 2, 1042), (18, 7, 3, 1042),
   (18, 7, 4, 1042), (18, 7, 5, 1042), (18, 7, 6, 853), (18, 8, 0, 960), (18, 8, 1, 960),
   (18, 8, 2, 960), (18, 8, 3, 960), (18, 8, 4, 960), (18, 8, 5, 960), (18, 8, 6, 960),
   (18, 8, 7, 786), (18, 9, 0, 865), (18, 9, 1, 865), (18, 9, 2, 865), (18, 9, 3, 865),
   (18, 9, 4, 865), (18, 9, 5, 865), (18, 9, 6, 865), (18, 9, 7, 865), (18, 9, 8, 704),
   (18, 10, 0, 761), (18, 10, 1, 761), (18, 10, 2, 761), (18, 10, 3, 761), (18, 10, 4, 761),
   (18, 10, 5, 761), (18, 10, 6, 761), (18, 10, 7, 761), (18, 10, 8, 761), (18, 10, 9, 609),
   (18, 11, 0, 649), (18, 11, 1, 649), (18, 11, 2, 649), (18, 11, 3, 649), (18, 11, 4, 649),
   (18, 11, 5, 649), (18, 11, 6, 649), (18, 11, 7, 649), (18, 11, 8, 649), (18, 11, 9, 649),
   (18, 11, 10, 505), (18, 12, 0, 532), (18, 12, 1, 532), (18, 12, 2, 532), (18, 12, 3, 532),
   (18, 12, 4, 532), (18, 12, 5, 532), (18, 12, 6, 532), (18, 12, 7, 532), (18, 12, 8, 532),
   (18, 12, 9, 532), (18, 12, 10, 532), (18, 12, 11, 393), (18, 13, 0, 413), (18, 13, 1, 413),
   (18, 13, 2, 413), (18, 13, 3, 413), (18, 13, 4, 413), (18, 13, 5, 413), (18, 13, 6, 413),
   (18, 13, 7, 413), (18, 13, 8, 413), (18, 13, 9, 413), (18, 13, 10, 413), (18, 13, 11, 413),
   (18, 13, 12, 276), (18, 14, 0, 296), (18, 14, 1, 296), (18, 14, 2, 296), (18, 14, 3, 296),
   (18, 14, 4, 296), (18, 14, 5, 296), (18, 14, 6, 296), (18, 14, 7, 296), (18, 14, 8, 296),
   (18, 14, 9, 296), (18, 14, 10, 296), (18, 14, 11, 296), (18, 14, 12, 296), (18, 14, 13, 157),
   (18, 15, 0, 185), (18, 15, 1, 185), (18, 15, 2, 185), (18, 15, 3, 185), (18, 15, 4, 185),
   (18, 15, 5, 185), (18, 15, 6, 185), (18, 15, 7, 185), (18, 15, 8, 185), (18, 15, 9, 185),
   (18, 15, 10, 185), (18, 15, 11, 185), (18, 15, 12, 185), (18, 15, 13, 136), (18, 15, 14, 40),
   (18, 16, 0, 71), (18, 16, 1, 69), (18, 16, 2, 68), (18, 16, 3, 66), (18, 16, 4, 64),
   (18, 16, 5, 62), (18, 16, 6, 60), (18, 16, 7, 56), (18, 16, 8, 53), (18, 16, 9, 48),
   (18, 16, 10, 42), (18, 16, 11, 34), (18, 16, 12, 23), (18, 16, 13, 7)]

theorem tableRppW_18_9_1_pass :
    ∀ e ∈ tableRppW_18_9_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 18..18`, `M = 2048`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (18, (13 : ℚ) / 8, tableRppW_18_13_8),
  (18, (7 : ℚ) / 4, tableRppW_18_7_4),
  (18, (15 : ℚ) / 8, tableRppW_18_15_8),
  (18, (2 : ℚ), tableRppW_18_2_1),
  (18, (33 : ℚ) / 16, tableRppW_18_33_16),
  (18, (17 : ℚ) / 8, tableRppW_18_17_8),
  (18, (35 : ℚ) / 16, tableRppW_18_35_16),
  (18, (9 : ℚ) / 4, tableRppW_18_9_4),
  (18, (37 : ℚ) / 16, tableRppW_18_37_16),
  (18, (19 : ℚ) / 8, tableRppW_18_19_8),
  (18, (39 : ℚ) / 16, tableRppW_18_39_16),
  (18, (5 : ℚ) / 2, tableRppW_18_5_2),
  (18, (41 : ℚ) / 16, tableRppW_18_41_16),
  (18, (43 : ℚ) / 16, tableRppW_18_43_16),
  (18, (11 : ℚ) / 4, tableRppW_18_11_4),
  (18, (45 : ℚ) / 16, tableRppW_18_45_16),
  (18, (47 : ℚ) / 16, tableRppW_18_47_16),
  (18, (49 : ℚ) / 16, tableRppW_18_49_16),
  (18, (25 : ℚ) / 8, tableRppW_18_25_8),
  (18, (51 : ℚ) / 16, tableRppW_18_51_16),
  (18, (13 : ℚ) / 4, tableRppW_18_13_4),
  (18, (53 : ℚ) / 16, tableRppW_18_53_16),
  (18, (27 : ℚ) / 8, tableRppW_18_27_8),
  (18, (55 : ℚ) / 16, tableRppW_18_55_16),
  (18, (57 : ℚ) / 16, tableRppW_18_57_16),
  (18, (15 : ℚ) / 4, tableRppW_18_15_4),
  (18, (61 : ℚ) / 16, tableRppW_18_61_16),
  (18, (31 : ℚ) / 8, tableRppW_18_31_8),
  (18, (63 : ℚ) / 16, tableRppW_18_63_16),
  (18, (69 : ℚ) / 16, tableRppW_18_69_16),
  (18, (75 : ℚ) / 16, tableRppW_18_75_16),
  (18, (85 : ℚ) / 16, tableRppW_18_85_16),
  (18, (11 : ℚ) / 2, tableRppW_18_11_2),
  (18, (6 : ℚ), tableRppW_18_6_1),
  (18, (7 : ℚ), tableRppW_18_7_1),
  (18, (9 : ℚ), tableRppW_18_9_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 256 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_18_13_8_pass e he
  · exact tableRppW_18_7_4_pass e he
  · exact tableRppW_18_15_8_pass e he
  · exact tableRppW_18_2_1_pass e he
  · exact tableRppW_18_33_16_pass e he
  · exact tableRppW_18_17_8_pass e he
  · exact tableRppW_18_35_16_pass e he
  · exact tableRppW_18_9_4_pass e he
  · exact tableRppW_18_37_16_pass e he
  · exact tableRppW_18_19_8_pass e he
  · exact tableRppW_18_39_16_pass e he
  · exact tableRppW_18_5_2_pass e he
  · exact tableRppW_18_41_16_pass e he
  · exact tableRppW_18_43_16_pass e he
  · exact tableRppW_18_11_4_pass e he
  · exact tableRppW_18_45_16_pass e he
  · exact tableRppW_18_47_16_pass e he
  · exact tableRppW_18_49_16_pass e he
  · exact tableRppW_18_25_8_pass e he
  · exact tableRppW_18_51_16_pass e he
  · exact tableRppW_18_13_4_pass e he
  · exact tableRppW_18_53_16_pass e he
  · exact tableRppW_18_27_8_pass e he
  · exact tableRppW_18_55_16_pass e he
  · exact tableRppW_18_57_16_pass e he
  · exact tableRppW_18_15_4_pass e he
  · exact tableRppW_18_61_16_pass e he
  · exact tableRppW_18_31_8_pass e he
  · exact tableRppW_18_63_16_pass e he
  · exact tableRppW_18_69_16_pass e he
  · exact tableRppW_18_75_16_pass e he
  · exact tableRppW_18_85_16_pass e he
  · exact tableRppW_18_11_2_pass e he
  · exact tableRppW_18_6_1_pass e he
  · exact tableRppW_18_7_1_pass e he
  · exact tableRppW_18_9_1_pass e he

/-- Lookup maximal shift `a` for `(n, j, s, W_hi)` in `rppWSliceTables`. -/
def lookupRppWShift (n j s : ℕ) (W_hi : ℚ) : Option ℕ :=
  match rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with
  | none => none
  | some entry =>
    match entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => none
    | some e => some e.2.2.2

/-- Soundness of `lookupRppWShift`: any `some a` yields `RppAllOKWQ 256 2 n j s a 2048 W_hi`. -/
theorem rppAllOKWQ_of_lookup {n j s a : ℕ} {W_hi : ℚ}
    (h : lookupRppWShift n j s W_hi = some a) :
    RppAllOKWQ 256 2 n j s a 2048 W_hi := by
  unfold lookupRppWShift at h
  cases hfind1 : rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with
  | none => rw [hfind1] at h; dsimp only at h; cases h
  | some entry =>
    rw [hfind1] at h
    dsimp only at h
    have hentry_mem : entry ∈ rppWSliceTables := List.mem_of_find?_eq_some hfind1
    have hentry_pred := List.find?_some hfind1
    simp only [Bool.and_eq_true, beq_iff_eq] at hentry_pred
    cases hfind2 : entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => rw [hfind2] at h; dsimp only at h; cases h
    | some e =>
      rw [hfind2] at h
      dsimp only at h
      simp only [Option.some.injEq] at h
      have he_mem : e ∈ entry.2.2 := List.mem_of_find?_eq_some hfind2
      have he_pred := List.find?_some hfind2
      simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
      have hok := rppAllOKWQ_table_sound entry hentry_mem e he_mem
      rw [← hentry_pred.2, ← he_pred.1.1, ← he_pred.1.2, ← he_pred.2, ← h]
      exact hok

/-- Specialization of `rppAllOKWQ_of_lookup` at `s = 0`. -/
theorem rppAllOKWQ_s0_of_lookup {n j a : ℕ} {W_hi : ℚ}
    (h : lookupRppWShift n j 0 W_hi = some a) :
    RppAllOKWQ 256 2 n j 0 a 2048 W_hi :=
  rppAllOKWQ_of_lookup h

end LonelyRunner.BudgetTablesW18
