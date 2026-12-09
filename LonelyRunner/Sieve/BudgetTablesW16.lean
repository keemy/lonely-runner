module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 16..16`, `Q = 256`, `ρmin = 2`, `M = 2048`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 256 2 n j s a 2048 W_hi` shifts across `n = 16..16` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQD` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW16

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 16`) -/

def certRowsW_16_25_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1050), (16, 3, 1, 1050)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c0_pass :
    ∀ e ∈ certRowsW_16_25_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1071), (16, 4, 1, 1071), (16, 4, 2, 1071), (16, 4, 3, 794)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c1_pass :
    ∀ e ∈ certRowsW_16_25_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1054), (16, 5, 1, 1054), (16, 5, 2, 1054), (16, 5, 3, 1054), (16, 5, 4, 815)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c2_pass :
    ∀ e ∈ certRowsW_16_25_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 1007), (16, 6, 1, 1007), (16, 6, 2, 1007), (16, 6, 3, 1007), (16, 6, 4, 1007),
   (16, 6, 5, 798)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c3_pass :
    ∀ e ∈ certRowsW_16_25_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 936), (16, 7, 1, 936), (16, 7, 2, 936), (16, 7, 3, 936), (16, 7, 4, 936),
   (16, 7, 5, 936), (16, 7, 6, 751)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c4_pass :
    ∀ e ∈ certRowsW_16_25_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 847), (16, 8, 1, 847), (16, 8, 2, 847), (16, 8, 3, 847), (16, 8, 4, 847),
   (16, 8, 5, 847), (16, 8, 6, 847), (16, 8, 7, 680)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c5_pass :
    ∀ e ∈ certRowsW_16_25_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 743), (16, 9, 1, 743), (16, 9, 2, 743), (16, 9, 3, 743), (16, 9, 4, 743),
   (16, 9, 5, 743), (16, 9, 6, 743), (16, 9, 7, 743), (16, 9, 8, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c6_pass :
    ∀ e ∈ certRowsW_16_25_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 628), (16, 10, 1, 628), (16, 10, 2, 628), (16, 10, 3, 628), (16, 10, 4, 628),
   (16, 10, 5, 628), (16, 10, 6, 628), (16, 10, 7, 628), (16, 10, 8, 628), (16, 10, 9, 487)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c7_pass :
    ∀ e ∈ certRowsW_16_25_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 505), (16, 11, 1, 505), (16, 11, 2, 505), (16, 11, 3, 505), (16, 11, 4, 505),
   (16, 11, 5, 505), (16, 11, 6, 505), (16, 11, 7, 505), (16, 11, 8, 505), (16, 11, 9, 505),
   (16, 11, 10, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c8_pass :
    ∀ e ∈ certRowsW_16_25_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 379), (16, 12, 1, 379), (16, 12, 2, 379), (16, 12, 3, 379), (16, 12, 4, 379),
   (16, 12, 5, 379), (16, 12, 6, 379), (16, 12, 7, 379), (16, 12, 8, 379), (16, 12, 9, 379),
   (16, 12, 10, 379), (16, 12, 11, 249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c9_pass :
    ∀ e ∈ certRowsW_16_25_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 253), (16, 13, 1, 253), (16, 13, 2, 253), (16, 13, 3, 253), (16, 13, 4, 253),
   (16, 13, 5, 253), (16, 13, 6, 253), (16, 13, 7, 253), (16, 13, 8, 253), (16, 13, 9, 253),
   (16, 13, 10, 253), (16, 13, 11, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c10_pass :
    ∀ e ∈ certRowsW_16_25_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 123)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c11_pass :
    ∀ e ∈ certRowsW_16_25_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 11, 65), (16, 14, 12, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c12_pass :
    ∀ e ∈ certRowsW_16_25_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1047), (16, 3, 1, 1047)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c0_pass :
    ∀ e ∈ certRowsW_16_13_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1068), (16, 4, 1, 1068), (16, 4, 2, 1068), (16, 4, 3, 791)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c1_pass :
    ∀ e ∈ certRowsW_16_13_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1051), (16, 5, 1, 1051), (16, 5, 2, 1051), (16, 5, 3, 1051), (16, 5, 4, 812)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c2_pass :
    ∀ e ∈ certRowsW_16_13_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 1004), (16, 6, 1, 1004), (16, 6, 2, 1004), (16, 6, 3, 1004), (16, 6, 4, 1004),
   (16, 6, 5, 795)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c3_pass :
    ∀ e ∈ certRowsW_16_13_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 933), (16, 7, 1, 933), (16, 7, 2, 933), (16, 7, 3, 933), (16, 7, 4, 933),
   (16, 7, 5, 933), (16, 7, 6, 748)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c4_pass :
    ∀ e ∈ certRowsW_16_13_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 844), (16, 8, 1, 844), (16, 8, 2, 844), (16, 8, 3, 844), (16, 8, 4, 844),
   (16, 8, 5, 844), (16, 8, 6, 844), (16, 8, 7, 677)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c5_pass :
    ∀ e ∈ certRowsW_16_13_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 740), (16, 9, 1, 740), (16, 9, 2, 740), (16, 9, 3, 740), (16, 9, 4, 740),
   (16, 9, 5, 740), (16, 9, 6, 740), (16, 9, 7, 740), (16, 9, 8, 588)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c6_pass :
    ∀ e ∈ certRowsW_16_13_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 625), (16, 10, 1, 625), (16, 10, 2, 625), (16, 10, 3, 625), (16, 10, 4, 625),
   (16, 10, 5, 625), (16, 10, 6, 625), (16, 10, 7, 625), (16, 10, 8, 625), (16, 10, 9, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c7_pass :
    ∀ e ∈ certRowsW_16_13_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 503), (16, 11, 1, 503), (16, 11, 2, 503), (16, 11, 3, 503), (16, 11, 4, 503),
   (16, 11, 5, 503), (16, 11, 6, 503), (16, 11, 7, 503), (16, 11, 8, 503), (16, 11, 9, 503),
   (16, 11, 10, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c8_pass :
    ∀ e ∈ certRowsW_16_13_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 376), (16, 12, 1, 376), (16, 12, 2, 376), (16, 12, 3, 376), (16, 12, 4, 376),
   (16, 12, 5, 376), (16, 12, 6, 376), (16, 12, 7, 376), (16, 12, 8, 376), (16, 12, 9, 376),
   (16, 12, 10, 376), (16, 12, 11, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c9_pass :
    ∀ e ∈ certRowsW_16_13_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 251), (16, 13, 1, 251), (16, 13, 2, 251), (16, 13, 3, 251), (16, 13, 4, 251),
   (16, 13, 5, 251), (16, 13, 6, 251), (16, 13, 7, 251), (16, 13, 8, 251), (16, 13, 9, 251),
   (16, 13, 10, 251), (16, 13, 11, 207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c10_pass :
    ∀ e ∈ certRowsW_16_13_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c11_pass :
    ∀ e ∈ certRowsW_16_13_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 77), (16, 14, 11, 64), (16, 14, 12, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c12_pass :
    ∀ e ∈ certRowsW_16_13_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_27_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 2, 0, 986)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c0_pass :
    ∀ e ∈ certRowsW_16_27_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1045), (16, 3, 1, 1045), (16, 3, 2, 730)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c1_pass :
    ∀ e ∈ certRowsW_16_27_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1065), (16, 4, 1, 1065), (16, 4, 2, 1065), (16, 4, 3, 789)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c2_pass :
    ∀ e ∈ certRowsW_16_27_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1048), (16, 5, 1, 1048), (16, 5, 2, 1048), (16, 5, 3, 1048), (16, 5, 4, 809)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c3_pass :
    ∀ e ∈ certRowsW_16_27_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 1001), (16, 6, 1, 1001), (16, 6, 2, 1001), (16, 6, 3, 1001), (16, 6, 4, 1001),
   (16, 6, 5, 792)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c4_pass :
    ∀ e ∈ certRowsW_16_27_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 930), (16, 7, 1, 930), (16, 7, 2, 930), (16, 7, 3, 930), (16, 7, 4, 930),
   (16, 7, 5, 930), (16, 7, 6, 745)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c5_pass :
    ∀ e ∈ certRowsW_16_27_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 841), (16, 8, 1, 841), (16, 8, 2, 841), (16, 8, 3, 841), (16, 8, 4, 841),
   (16, 8, 5, 841), (16, 8, 6, 841), (16, 8, 7, 674)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c6_pass :
    ∀ e ∈ certRowsW_16_27_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 737), (16, 9, 1, 737), (16, 9, 2, 737), (16, 9, 3, 737), (16, 9, 4, 737),
   (16, 9, 5, 737), (16, 9, 6, 737), (16, 9, 7, 737), (16, 9, 8, 585)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c7_pass :
    ∀ e ∈ certRowsW_16_27_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 622), (16, 10, 1, 622), (16, 10, 2, 622), (16, 10, 3, 622), (16, 10, 4, 622),
   (16, 10, 5, 622), (16, 10, 6, 622), (16, 10, 7, 622), (16, 10, 8, 622), (16, 10, 9, 481)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c8_pass :
    ∀ e ∈ certRowsW_16_27_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 500), (16, 11, 1, 500), (16, 11, 2, 500), (16, 11, 3, 500), (16, 11, 4, 500),
   (16, 11, 5, 500), (16, 11, 6, 500), (16, 11, 7, 500), (16, 11, 8, 500), (16, 11, 9, 500),
   (16, 11, 10, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c9_pass :
    ∀ e ∈ certRowsW_16_27_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 374), (16, 12, 1, 374), (16, 12, 2, 374), (16, 12, 3, 374), (16, 12, 4, 374),
   (16, 12, 5, 374), (16, 12, 6, 374), (16, 12, 7, 374), (16, 12, 8, 374), (16, 12, 9, 374),
   (16, 12, 10, 374), (16, 12, 11, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c10_pass :
    ∀ e ∈ certRowsW_16_27_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 249), (16, 13, 1, 249), (16, 13, 2, 249), (16, 13, 3, 249), (16, 13, 4, 249),
   (16, 13, 5, 249), (16, 13, 6, 249), (16, 13, 7, 249), (16, 13, 8, 249), (16, 13, 9, 249),
   (16, 13, 10, 249), (16, 13, 11, 205)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c11_pass :
    ∀ e ∈ certRowsW_16_27_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c12_pass :
    ∀ e ∈ certRowsW_16_27_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 76), (16, 14, 11, 62), (16, 14, 12, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c13_pass :
    ∀ e ∈ certRowsW_16_27_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1042), (16, 3, 1, 1042)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c0_pass :
    ∀ e ∈ certRowsW_16_7_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1063), (16, 4, 1, 1063), (16, 4, 2, 1063), (16, 4, 3, 786)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c1_pass :
    ∀ e ∈ certRowsW_16_7_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1045), (16, 5, 1, 1045), (16, 5, 2, 1045), (16, 5, 3, 1045), (16, 5, 4, 807)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c2_pass :
    ∀ e ∈ certRowsW_16_7_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 998), (16, 6, 1, 998), (16, 6, 2, 998), (16, 6, 3, 998), (16, 6, 4, 998),
   (16, 6, 5, 789)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c3_pass :
    ∀ e ∈ certRowsW_16_7_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 927), (16, 7, 1, 927), (16, 7, 2, 927), (16, 7, 3, 927), (16, 7, 4, 927),
   (16, 7, 5, 927), (16, 7, 6, 742)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c4_pass :
    ∀ e ∈ certRowsW_16_7_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 838), (16, 8, 1, 838), (16, 8, 2, 838), (16, 8, 3, 838), (16, 8, 4, 838),
   (16, 8, 5, 838), (16, 8, 6, 838), (16, 8, 7, 671)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c5_pass :
    ∀ e ∈ certRowsW_16_7_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 734), (16, 9, 1, 734), (16, 9, 2, 734), (16, 9, 3, 734), (16, 9, 4, 734),
   (16, 9, 5, 734), (16, 9, 6, 734), (16, 9, 7, 734), (16, 9, 8, 582)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c6_pass :
    ∀ e ∈ certRowsW_16_7_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 620), (16, 10, 1, 620), (16, 10, 2, 620), (16, 10, 3, 620), (16, 10, 4, 620),
   (16, 10, 5, 620), (16, 10, 6, 620), (16, 10, 7, 620), (16, 10, 8, 620), (16, 10, 9, 478)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c7_pass :
    ∀ e ∈ certRowsW_16_7_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 498), (16, 11, 1, 498), (16, 11, 2, 498), (16, 11, 3, 498), (16, 11, 4, 498),
   (16, 11, 5, 498), (16, 11, 6, 498), (16, 11, 7, 498), (16, 11, 8, 498), (16, 11, 9, 498),
   (16, 11, 10, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c8_pass :
    ∀ e ∈ certRowsW_16_7_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 372), (16, 12, 1, 372), (16, 12, 2, 372), (16, 12, 3, 372), (16, 12, 4, 372),
   (16, 12, 5, 372), (16, 12, 6, 372), (16, 12, 7, 372), (16, 12, 8, 372), (16, 12, 9, 372),
   (16, 12, 10, 372), (16, 12, 11, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c9_pass :
    ∀ e ∈ certRowsW_16_7_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 247), (16, 13, 1, 247), (16, 13, 2, 247), (16, 13, 3, 247), (16, 13, 4, 247),
   (16, 13, 5, 247), (16, 13, 6, 247), (16, 13, 7, 247), (16, 13, 8, 247), (16, 13, 9, 247),
   (16, 13, 10, 247), (16, 13, 11, 203)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c10_pass :
    ∀ e ∈ certRowsW_16_7_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c11_pass :
    ∀ e ∈ certRowsW_16_7_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 74), (16, 14, 11, 60), (16, 14, 12, 37)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c12_pass :
    ∀ e ∈ certRowsW_16_7_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_29_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1039), (16, 3, 1, 1039)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c0_pass :
    ∀ e ∈ certRowsW_16_29_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1060), (16, 4, 1, 1060), (16, 4, 2, 1060), (16, 4, 3, 783)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c1_pass :
    ∀ e ∈ certRowsW_16_29_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1042), (16, 5, 1, 1042), (16, 5, 2, 1042), (16, 5, 3, 1042), (16, 5, 4, 804)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c2_pass :
    ∀ e ∈ certRowsW_16_29_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 995), (16, 6, 1, 995), (16, 6, 2, 995), (16, 6, 3, 995), (16, 6, 4, 995),
   (16, 6, 5, 786)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c3_pass :
    ∀ e ∈ certRowsW_16_29_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 924), (16, 7, 1, 924), (16, 7, 2, 924), (16, 7, 3, 924), (16, 7, 4, 924),
   (16, 7, 5, 924), (16, 7, 6, 739)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c4_pass :
    ∀ e ∈ certRowsW_16_29_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 835), (16, 8, 1, 835), (16, 8, 2, 835), (16, 8, 3, 835), (16, 8, 4, 835),
   (16, 8, 5, 835), (16, 8, 6, 835), (16, 8, 7, 668)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c5_pass :
    ∀ e ∈ certRowsW_16_29_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 732), (16, 9, 1, 732), (16, 9, 2, 732), (16, 9, 3, 732), (16, 9, 4, 732),
   (16, 9, 5, 732), (16, 9, 6, 732), (16, 9, 7, 732), (16, 9, 8, 579)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c6_pass :
    ∀ e ∈ certRowsW_16_29_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 617), (16, 10, 1, 617), (16, 10, 2, 617), (16, 10, 3, 617), (16, 10, 4, 617),
   (16, 10, 5, 617), (16, 10, 6, 617), (16, 10, 7, 617), (16, 10, 8, 617), (16, 10, 9, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c7_pass :
    ∀ e ∈ certRowsW_16_29_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 495), (16, 11, 1, 495), (16, 11, 2, 495), (16, 11, 3, 495), (16, 11, 4, 495),
   (16, 11, 5, 495), (16, 11, 6, 495), (16, 11, 7, 495), (16, 11, 8, 495), (16, 11, 9, 495),
   (16, 11, 10, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c8_pass :
    ∀ e ∈ certRowsW_16_29_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 370), (16, 12, 1, 370), (16, 12, 2, 370), (16, 12, 3, 370), (16, 12, 4, 370),
   (16, 12, 5, 370), (16, 12, 6, 370), (16, 12, 7, 370), (16, 12, 8, 370), (16, 12, 9, 370),
   (16, 12, 10, 370), (16, 12, 11, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c9_pass :
    ∀ e ∈ certRowsW_16_29_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 246), (16, 13, 1, 246), (16, 13, 2, 246), (16, 13, 3, 246), (16, 13, 4, 246),
   (16, 13, 5, 246), (16, 13, 6, 246), (16, 13, 7, 246), (16, 13, 8, 246), (16, 13, 9, 246),
   (16, 13, 10, 246), (16, 13, 11, 201)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c10_pass :
    ∀ e ∈ certRowsW_16_29_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c11_pass :
    ∀ e ∈ certRowsW_16_29_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_29_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 73), (16, 14, 11, 59), (16, 14, 12, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_16_c12_pass :
    ∀ e ∈ certRowsW_16_29_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_16_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_16_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1037), (16, 3, 1, 1037)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c0_pass :
    ∀ e ∈ certRowsW_16_15_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1057), (16, 4, 1, 1057), (16, 4, 2, 1057), (16, 4, 3, 781)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c1_pass :
    ∀ e ∈ certRowsW_16_15_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1040), (16, 5, 1, 1040), (16, 5, 2, 1040), (16, 5, 3, 1040), (16, 5, 4, 801)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c2_pass :
    ∀ e ∈ certRowsW_16_15_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 992), (16, 6, 1, 992), (16, 6, 2, 992), (16, 6, 3, 992), (16, 6, 4, 992),
   (16, 6, 5, 784)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c3_pass :
    ∀ e ∈ certRowsW_16_15_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 922), (16, 7, 1, 922), (16, 7, 2, 922), (16, 7, 3, 922), (16, 7, 4, 922),
   (16, 7, 5, 922), (16, 7, 6, 736)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c4_pass :
    ∀ e ∈ certRowsW_16_15_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 833), (16, 8, 1, 833), (16, 8, 2, 833), (16, 8, 3, 833), (16, 8, 4, 833),
   (16, 8, 5, 833), (16, 8, 6, 833), (16, 8, 7, 666)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c5_pass :
    ∀ e ∈ certRowsW_16_15_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 729), (16, 9, 1, 729), (16, 9, 2, 729), (16, 9, 3, 729), (16, 9, 4, 729),
   (16, 9, 5, 729), (16, 9, 6, 729), (16, 9, 7, 729), (16, 9, 8, 577)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c6_pass :
    ∀ e ∈ certRowsW_16_15_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 615), (16, 10, 1, 615), (16, 10, 2, 615), (16, 10, 3, 615), (16, 10, 4, 615),
   (16, 10, 5, 615), (16, 10, 6, 615), (16, 10, 7, 615), (16, 10, 8, 615), (16, 10, 9, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c7_pass :
    ∀ e ∈ certRowsW_16_15_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 493), (16, 11, 1, 493), (16, 11, 2, 493), (16, 11, 3, 493), (16, 11, 4, 493),
   (16, 11, 5, 493), (16, 11, 6, 493), (16, 11, 7, 493), (16, 11, 8, 493), (16, 11, 9, 493),
   (16, 11, 10, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c8_pass :
    ∀ e ∈ certRowsW_16_15_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 368), (16, 12, 1, 368), (16, 12, 2, 368), (16, 12, 3, 368), (16, 12, 4, 368),
   (16, 12, 5, 368), (16, 12, 6, 368), (16, 12, 7, 368), (16, 12, 8, 368), (16, 12, 9, 368),
   (16, 12, 10, 368), (16, 12, 11, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c9_pass :
    ∀ e ∈ certRowsW_16_15_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 244), (16, 13, 1, 244), (16, 13, 2, 244), (16, 13, 3, 244), (16, 13, 4, 244),
   (16, 13, 5, 244), (16, 13, 6, 244), (16, 13, 7, 244), (16, 13, 8, 244), (16, 13, 9, 244),
   (16, 13, 10, 244), (16, 13, 11, 199)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c10_pass :
    ∀ e ∈ certRowsW_16_15_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c11_pass :
    ∀ e ∈ certRowsW_16_15_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 71), (16, 14, 11, 57), (16, 14, 12, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c12_pass :
    ∀ e ∈ certRowsW_16_15_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_31_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1034), (16, 3, 1, 1034)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c0_pass :
    ∀ e ∈ certRowsW_16_31_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1055), (16, 4, 1, 1055), (16, 4, 2, 1055), (16, 4, 3, 778)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c1_pass :
    ∀ e ∈ certRowsW_16_31_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1037), (16, 5, 1, 1037), (16, 5, 2, 1037), (16, 5, 3, 1037), (16, 5, 4, 799)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c2_pass :
    ∀ e ∈ certRowsW_16_31_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 990), (16, 6, 1, 990), (16, 6, 2, 990), (16, 6, 3, 990), (16, 6, 4, 990),
   (16, 6, 5, 781)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c3_pass :
    ∀ e ∈ certRowsW_16_31_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 919), (16, 7, 1, 919), (16, 7, 2, 919), (16, 7, 3, 919), (16, 7, 4, 919),
   (16, 7, 5, 919), (16, 7, 6, 734)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c4_pass :
    ∀ e ∈ certRowsW_16_31_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 830), (16, 8, 1, 830), (16, 8, 2, 830), (16, 8, 3, 830), (16, 8, 4, 830),
   (16, 8, 5, 830), (16, 8, 6, 830), (16, 8, 7, 663)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c5_pass :
    ∀ e ∈ certRowsW_16_31_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 726), (16, 9, 1, 726), (16, 9, 2, 726), (16, 9, 3, 726), (16, 9, 4, 726),
   (16, 9, 5, 726), (16, 9, 6, 726), (16, 9, 7, 726), (16, 9, 8, 574)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c6_pass :
    ∀ e ∈ certRowsW_16_31_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 612), (16, 10, 1, 612), (16, 10, 2, 612), (16, 10, 3, 612), (16, 10, 4, 612),
   (16, 10, 5, 612), (16, 10, 6, 612), (16, 10, 7, 612), (16, 10, 8, 612), (16, 10, 9, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c7_pass :
    ∀ e ∈ certRowsW_16_31_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 491), (16, 11, 1, 491), (16, 11, 2, 491), (16, 11, 3, 491), (16, 11, 4, 491),
   (16, 11, 5, 491), (16, 11, 6, 491), (16, 11, 7, 491), (16, 11, 8, 491), (16, 11, 9, 491),
   (16, 11, 10, 356)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c8_pass :
    ∀ e ∈ certRowsW_16_31_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 366), (16, 12, 1, 366), (16, 12, 2, 366), (16, 12, 3, 366), (16, 12, 4, 366),
   (16, 12, 5, 366), (16, 12, 6, 366), (16, 12, 7, 366), (16, 12, 8, 366), (16, 12, 9, 366),
   (16, 12, 10, 366), (16, 12, 11, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c9_pass :
    ∀ e ∈ certRowsW_16_31_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 242), (16, 13, 1, 242), (16, 13, 2, 242), (16, 13, 3, 242), (16, 13, 4, 242),
   (16, 13, 5, 242), (16, 13, 6, 242), (16, 13, 7, 242), (16, 13, 8, 242), (16, 13, 9, 242),
   (16, 13, 10, 242), (16, 13, 11, 197)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c10_pass :
    ∀ e ∈ certRowsW_16_31_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c11_pass :
    ∀ e ∈ certRowsW_16_31_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_31_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 70), (16, 14, 11, 56), (16, 14, 12, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_31_16_c12_pass :
    ∀ e ∈ certRowsW_16_31_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_31_16_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1030), (16, 3, 1, 1030)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c0_pass :
    ∀ e ∈ certRowsW_16_33_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1050), (16, 4, 1, 1050), (16, 4, 2, 1050), (16, 4, 3, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c1_pass :
    ∀ e ∈ certRowsW_16_33_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1032), (16, 5, 1, 1032), (16, 5, 2, 1032), (16, 5, 3, 1032), (16, 5, 4, 794)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c2_pass :
    ∀ e ∈ certRowsW_16_33_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 984), (16, 6, 1, 984), (16, 6, 2, 984), (16, 6, 3, 984), (16, 6, 4, 984),
   (16, 6, 5, 776)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c3_pass :
    ∀ e ∈ certRowsW_16_33_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 914), (16, 7, 1, 914), (16, 7, 2, 914), (16, 7, 3, 914), (16, 7, 4, 914),
   (16, 7, 5, 914), (16, 7, 6, 728)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c4_pass :
    ∀ e ∈ certRowsW_16_33_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 825), (16, 8, 1, 825), (16, 8, 2, 825), (16, 8, 3, 825), (16, 8, 4, 825),
   (16, 8, 5, 825), (16, 8, 6, 825), (16, 8, 7, 658)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c5_pass :
    ∀ e ∈ certRowsW_16_33_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 722), (16, 9, 1, 722), (16, 9, 2, 722), (16, 9, 3, 722), (16, 9, 4, 722),
   (16, 9, 5, 722), (16, 9, 6, 722), (16, 9, 7, 722), (16, 9, 8, 569)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c6_pass :
    ∀ e ∈ certRowsW_16_33_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 608), (16, 10, 1, 608), (16, 10, 2, 608), (16, 10, 3, 608), (16, 10, 4, 608),
   (16, 10, 5, 608), (16, 10, 6, 608), (16, 10, 7, 608), (16, 10, 8, 608), (16, 10, 9, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c7_pass :
    ∀ e ∈ certRowsW_16_33_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 486), (16, 11, 1, 486), (16, 11, 2, 486), (16, 11, 3, 486), (16, 11, 4, 486),
   (16, 11, 5, 486), (16, 11, 6, 486), (16, 11, 7, 486), (16, 11, 8, 486), (16, 11, 9, 486),
   (16, 11, 10, 352)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c8_pass :
    ∀ e ∈ certRowsW_16_33_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 362), (16, 12, 1, 362), (16, 12, 2, 362), (16, 12, 3, 362), (16, 12, 4, 362),
   (16, 12, 5, 362), (16, 12, 6, 362), (16, 12, 7, 362), (16, 12, 8, 362), (16, 12, 9, 362),
   (16, 12, 10, 362), (16, 12, 11, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c9_pass :
    ∀ e ∈ certRowsW_16_33_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 239), (16, 13, 1, 239), (16, 13, 2, 239), (16, 13, 3, 239), (16, 13, 4, 239),
   (16, 13, 5, 239), (16, 13, 6, 239), (16, 13, 7, 239), (16, 13, 8, 239), (16, 13, 9, 239),
   (16, 13, 10, 239), (16, 13, 11, 194)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c10_pass :
    ∀ e ∈ certRowsW_16_33_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c11_pass :
    ∀ e ∈ certRowsW_16_33_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_33_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 9, 77), (16, 14, 10, 67), (16, 14, 11, 53), (16, 14, 12, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_33_16_c12_pass :
    ∀ e ∈ certRowsW_16_33_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_33_16_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1026), (16, 3, 1, 1026)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c0_pass :
    ∀ e ∈ certRowsW_16_35_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c0 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1045), (16, 4, 1, 1045), (16, 4, 2, 1045), (16, 4, 3, 770)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c1_pass :
    ∀ e ∈ certRowsW_16_35_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c1 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1027), (16, 5, 1, 1027), (16, 5, 2, 1027), (16, 5, 3, 1027), (16, 5, 4, 789)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c2_pass :
    ∀ e ∈ certRowsW_16_35_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c2 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 979), (16, 6, 1, 979), (16, 6, 2, 979), (16, 6, 3, 979), (16, 6, 4, 979),
   (16, 6, 5, 771)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c3_pass :
    ∀ e ∈ certRowsW_16_35_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c3 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 909), (16, 7, 1, 909), (16, 7, 2, 909), (16, 7, 3, 909), (16, 7, 4, 909),
   (16, 7, 5, 909), (16, 7, 6, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c4_pass :
    ∀ e ∈ certRowsW_16_35_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c4 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 820), (16, 8, 1, 820), (16, 8, 2, 820), (16, 8, 3, 820), (16, 8, 4, 820),
   (16, 8, 5, 820), (16, 8, 6, 820), (16, 8, 7, 653)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c5_pass :
    ∀ e ∈ certRowsW_16_35_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c5 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 717), (16, 9, 1, 717), (16, 9, 2, 717), (16, 9, 3, 717), (16, 9, 4, 717),
   (16, 9, 5, 717), (16, 9, 6, 717), (16, 9, 7, 717), (16, 9, 8, 564)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c6_pass :
    ∀ e ∈ certRowsW_16_35_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c6 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 603), (16, 10, 1, 603), (16, 10, 2, 603), (16, 10, 3, 603), (16, 10, 4, 603),
   (16, 10, 5, 603), (16, 10, 6, 603), (16, 10, 7, 603), (16, 10, 8, 603), (16, 10, 9, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c7_pass :
    ∀ e ∈ certRowsW_16_35_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c7 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 482), (16, 11, 1, 482), (16, 11, 2, 482), (16, 11, 3, 482), (16, 11, 4, 482),
   (16, 11, 5, 482), (16, 11, 6, 482), (16, 11, 7, 482), (16, 11, 8, 482), (16, 11, 9, 482),
   (16, 11, 10, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c8_pass :
    ∀ e ∈ certRowsW_16_35_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c8 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 358), (16, 12, 1, 358), (16, 12, 2, 358), (16, 12, 3, 358), (16, 12, 4, 358),
   (16, 12, 5, 358), (16, 12, 6, 358), (16, 12, 7, 358), (16, 12, 8, 358), (16, 12, 9, 358),
   (16, 12, 10, 358), (16, 12, 11, 226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c9_pass :
    ∀ e ∈ certRowsW_16_35_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c9 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 236), (16, 13, 1, 236), (16, 13, 2, 236), (16, 13, 3, 236), (16, 13, 4, 236),
   (16, 13, 5, 236), (16, 13, 6, 236), (16, 13, 7, 236), (16, 13, 8, 236), (16, 13, 9, 236),
   (16, 13, 10, 236), (16, 13, 11, 191)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c10_pass :
    ∀ e ∈ certRowsW_16_35_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c10 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c11_pass :
    ∀ e ∈ certRowsW_16_35_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c11 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_35_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 9, 75), (16, 14, 10, 65), (16, 14, 11, 50), (16, 14, 12, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_35_16_c12_pass :
    ∀ e ∈ certRowsW_16_35_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_35_16_c12 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_16_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1023), (16, 3, 1, 1023)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c0_pass :
    ∀ e ∈ certRowsW_16_19_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1038), (16, 4, 1, 1038), (16, 4, 2, 1038), (16, 4, 3, 767)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c1_pass :
    ∀ e ∈ certRowsW_16_19_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1020), (16, 5, 1, 1020), (16, 5, 2, 1020), (16, 5, 3, 1020), (16, 5, 4, 782)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c2_pass :
    ∀ e ∈ certRowsW_16_19_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 972), (16, 6, 1, 972), (16, 6, 2, 972), (16, 6, 3, 972), (16, 6, 4, 972),
   (16, 6, 5, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c3_pass :
    ∀ e ∈ certRowsW_16_19_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 902), (16, 7, 1, 902), (16, 7, 2, 902), (16, 7, 3, 902), (16, 7, 4, 902),
   (16, 7, 5, 902), (16, 7, 6, 716)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c4_pass :
    ∀ e ∈ certRowsW_16_19_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 813), (16, 8, 1, 813), (16, 8, 2, 813), (16, 8, 3, 813), (16, 8, 4, 813),
   (16, 8, 5, 813), (16, 8, 6, 813), (16, 8, 7, 646)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c5_pass :
    ∀ e ∈ certRowsW_16_19_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 710), (16, 9, 1, 710), (16, 9, 2, 710), (16, 9, 3, 710), (16, 9, 4, 710),
   (16, 9, 5, 710), (16, 9, 6, 710), (16, 9, 7, 710), (16, 9, 8, 557)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c6_pass :
    ∀ e ∈ certRowsW_16_19_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 597), (16, 10, 1, 597), (16, 10, 2, 597), (16, 10, 3, 597), (16, 10, 4, 597),
   (16, 10, 5, 597), (16, 10, 6, 597), (16, 10, 7, 597), (16, 10, 8, 597), (16, 10, 9, 454)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c7_pass :
    ∀ e ∈ certRowsW_16_19_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 477), (16, 11, 1, 477), (16, 11, 2, 477), (16, 11, 3, 477), (16, 11, 4, 477),
   (16, 11, 5, 477), (16, 11, 6, 477), (16, 11, 7, 477), (16, 11, 8, 477), (16, 11, 9, 477),
   (16, 11, 10, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c8_pass :
    ∀ e ∈ certRowsW_16_19_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 354), (16, 12, 1, 354), (16, 12, 2, 354), (16, 12, 3, 354), (16, 12, 4, 354),
   (16, 12, 5, 354), (16, 12, 6, 354), (16, 12, 7, 354), (16, 12, 8, 354), (16, 12, 9, 354),
   (16, 12, 10, 354), (16, 12, 11, 221)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c9_pass :
    ∀ e ∈ certRowsW_16_19_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 232), (16, 13, 1, 232), (16, 13, 2, 232), (16, 13, 3, 232), (16, 13, 4, 232),
   (16, 13, 5, 232), (16, 13, 6, 232), (16, 13, 7, 232), (16, 13, 8, 232), (16, 13, 9, 232),
   (16, 13, 10, 232), (16, 13, 11, 187)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c10_pass :
    ∀ e ∈ certRowsW_16_19_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c11_pass :
    ∀ e ∈ certRowsW_16_19_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_19_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 8, 77), (16, 14, 9, 71), (16, 14, 10, 62), (16, 14, 11, 47), (16, 14, 12, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_19_8_c12_pass :
    ∀ e ∈ certRowsW_16_19_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_41_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1021), (16, 3, 1, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c0_pass :
    ∀ e ∈ certRowsW_16_41_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c0 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1031), (16, 4, 1, 1031), (16, 4, 2, 1031), (16, 4, 3, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c1_pass :
    ∀ e ∈ certRowsW_16_41_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c1 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1013), (16, 5, 1, 1013), (16, 5, 2, 1013), (16, 5, 3, 1013), (16, 5, 4, 775)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c2_pass :
    ∀ e ∈ certRowsW_16_41_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c2 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 966), (16, 6, 1, 966), (16, 6, 2, 966), (16, 6, 3, 966), (16, 6, 4, 966),
   (16, 6, 5, 757)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c3_pass :
    ∀ e ∈ certRowsW_16_41_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c3 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 895), (16, 7, 1, 895), (16, 7, 2, 895), (16, 7, 3, 895), (16, 7, 4, 895),
   (16, 7, 5, 895), (16, 7, 6, 710)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c4_pass :
    ∀ e ∈ certRowsW_16_41_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c4 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 807), (16, 8, 1, 807), (16, 8, 2, 807), (16, 8, 3, 807), (16, 8, 4, 807),
   (16, 8, 5, 807), (16, 8, 6, 807), (16, 8, 7, 639)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c5_pass :
    ∀ e ∈ certRowsW_16_41_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c5 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 704), (16, 9, 1, 704), (16, 9, 2, 704), (16, 9, 3, 704), (16, 9, 4, 704),
   (16, 9, 5, 704), (16, 9, 6, 704), (16, 9, 7, 704), (16, 9, 8, 551)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c6_pass :
    ∀ e ∈ certRowsW_16_41_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c6 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 592), (16, 10, 1, 592), (16, 10, 2, 592), (16, 10, 3, 592), (16, 10, 4, 592),
   (16, 10, 5, 592), (16, 10, 6, 592), (16, 10, 7, 592), (16, 10, 8, 592), (16, 10, 9, 448)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c7_pass :
    ∀ e ∈ certRowsW_16_41_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c7 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 472), (16, 11, 1, 472), (16, 11, 2, 472), (16, 11, 3, 472), (16, 11, 4, 472),
   (16, 11, 5, 472), (16, 11, 6, 472), (16, 11, 7, 472), (16, 11, 8, 472), (16, 11, 9, 472),
   (16, 11, 10, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c8_pass :
    ∀ e ∈ certRowsW_16_41_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c8 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 349), (16, 12, 1, 349), (16, 12, 2, 349), (16, 12, 3, 349), (16, 12, 4, 349),
   (16, 12, 5, 349), (16, 12, 6, 349), (16, 12, 7, 349), (16, 12, 8, 349), (16, 12, 9, 349),
   (16, 12, 10, 349), (16, 12, 11, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c9_pass :
    ∀ e ∈ certRowsW_16_41_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c9 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 229), (16, 13, 1, 229), (16, 13, 2, 229), (16, 13, 3, 229), (16, 13, 4, 229),
   (16, 13, 5, 229), (16, 13, 6, 229), (16, 13, 7, 229), (16, 13, 8, 229), (16, 13, 9, 229),
   (16, 13, 10, 229), (16, 13, 11, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c10_pass :
    ∀ e ∈ certRowsW_16_41_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c10 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 93)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c11_pass :
    ∀ e ∈ certRowsW_16_41_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c11 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 8, 76), (16, 14, 9, 69), (16, 14, 10, 59), (16, 14, 11, 44), (16, 14, 12, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c12_pass :
    ∀ e ∈ certRowsW_16_41_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c12 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1027), (16, 4, 1, 1027), (16, 4, 2, 1027)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c0_pass :
    ∀ e ∈ certRowsW_16_43_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1009), (16, 5, 1, 1009), (16, 5, 2, 1009), (16, 5, 3, 1009), (16, 5, 4, 771)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c1_pass :
    ∀ e ∈ certRowsW_16_43_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 961), (16, 6, 1, 961), (16, 6, 2, 961), (16, 6, 3, 961), (16, 6, 4, 961),
   (16, 6, 5, 753)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c2_pass :
    ∀ e ∈ certRowsW_16_43_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 891), (16, 7, 1, 891), (16, 7, 2, 891), (16, 7, 3, 891), (16, 7, 4, 891),
   (16, 7, 5, 891), (16, 7, 6, 705)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c3_pass :
    ∀ e ∈ certRowsW_16_43_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 803), (16, 8, 1, 803), (16, 8, 2, 803), (16, 8, 3, 803), (16, 8, 4, 803),
   (16, 8, 5, 803), (16, 8, 6, 803), (16, 8, 7, 635)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c4_pass :
    ∀ e ∈ certRowsW_16_43_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 701), (16, 9, 1, 701), (16, 9, 2, 701), (16, 9, 3, 701), (16, 9, 4, 701),
   (16, 9, 5, 701), (16, 9, 6, 701), (16, 9, 7, 701), (16, 9, 8, 547)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c5_pass :
    ∀ e ∈ certRowsW_16_43_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 588), (16, 10, 1, 588), (16, 10, 2, 588), (16, 10, 3, 588), (16, 10, 4, 588),
   (16, 10, 5, 588), (16, 10, 6, 588), (16, 10, 7, 588), (16, 10, 8, 588), (16, 10, 9, 445)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c6_pass :
    ∀ e ∈ certRowsW_16_43_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 469), (16, 11, 1, 469), (16, 11, 2, 469), (16, 11, 3, 469), (16, 11, 4, 469),
   (16, 11, 5, 469), (16, 11, 6, 469), (16, 11, 7, 469), (16, 11, 8, 469), (16, 11, 9, 469),
   (16, 11, 10, 332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c7_pass :
    ∀ e ∈ certRowsW_16_43_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 346), (16, 12, 1, 346), (16, 12, 2, 346), (16, 12, 3, 346), (16, 12, 4, 346),
   (16, 12, 5, 346), (16, 12, 6, 346), (16, 12, 7, 346), (16, 12, 8, 346), (16, 12, 9, 346),
   (16, 12, 10, 346), (16, 12, 11, 213)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c8_pass :
    ∀ e ∈ certRowsW_16_43_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c8 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 226), (16, 13, 1, 226), (16, 13, 2, 226), (16, 13, 3, 226), (16, 13, 4, 226),
   (16, 13, 5, 226), (16, 13, 6, 226), (16, 13, 7, 226), (16, 13, 8, 226), (16, 13, 9, 226),
   (16, 13, 10, 226), (16, 13, 11, 180)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c9_pass :
    ∀ e ∈ certRowsW_16_43_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c9 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c10_pass :
    ∀ e ∈ certRowsW_16_43_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c10 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_43_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 8, 74), (16, 14, 9, 67), (16, 14, 10, 57), (16, 14, 11, 42), (16, 14, 12, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_43_16_c11_pass :
    ∀ e ∈ certRowsW_16_43_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_43_16_c11 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1020), (16, 3, 1, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c0_pass :
    ∀ e ∈ certRowsW_16_45_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1023), (16, 4, 1, 1023), (16, 4, 2, 1023), (16, 4, 3, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c1_pass :
    ∀ e ∈ certRowsW_16_45_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1005), (16, 5, 1, 1005), (16, 5, 2, 1005), (16, 5, 3, 1005), (16, 5, 4, 767)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c2_pass :
    ∀ e ∈ certRowsW_16_45_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 957), (16, 6, 1, 957), (16, 6, 2, 957), (16, 6, 3, 957), (16, 6, 4, 957),
   (16, 6, 5, 749)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c3_pass :
    ∀ e ∈ certRowsW_16_45_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 887), (16, 7, 1, 887), (16, 7, 2, 887), (16, 7, 3, 887), (16, 7, 4, 887),
   (16, 7, 5, 887), (16, 7, 6, 701)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c4_pass :
    ∀ e ∈ certRowsW_16_45_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 799), (16, 8, 1, 799), (16, 8, 2, 799), (16, 8, 3, 799), (16, 8, 4, 799),
   (16, 8, 5, 799), (16, 8, 6, 799), (16, 8, 7, 631)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c5_pass :
    ∀ e ∈ certRowsW_16_45_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 697), (16, 9, 1, 697), (16, 9, 2, 697), (16, 9, 3, 697), (16, 9, 4, 697),
   (16, 9, 5, 697), (16, 9, 6, 697), (16, 9, 7, 697), (16, 9, 8, 543)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c6_pass :
    ∀ e ∈ certRowsW_16_45_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 585), (16, 10, 1, 585), (16, 10, 2, 585), (16, 10, 3, 585), (16, 10, 4, 585),
   (16, 10, 5, 585), (16, 10, 6, 585), (16, 10, 7, 585), (16, 10, 8, 585), (16, 10, 9, 441)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c7_pass :
    ∀ e ∈ certRowsW_16_45_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 466), (16, 11, 1, 466), (16, 11, 2, 466), (16, 11, 3, 466), (16, 11, 4, 466),
   (16, 11, 5, 466), (16, 11, 6, 466), (16, 11, 7, 466), (16, 11, 8, 466), (16, 11, 9, 466),
   (16, 11, 10, 329)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c8_pass :
    ∀ e ∈ certRowsW_16_45_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 344), (16, 12, 1, 344), (16, 12, 2, 344), (16, 12, 3, 344), (16, 12, 4, 344),
   (16, 12, 5, 344), (16, 12, 6, 344), (16, 12, 7, 344), (16, 12, 8, 344), (16, 12, 9, 344),
   (16, 12, 10, 344), (16, 12, 11, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c9_pass :
    ∀ e ∈ certRowsW_16_45_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 224), (16, 13, 1, 224), (16, 13, 2, 224), (16, 13, 3, 224), (16, 13, 4, 224),
   (16, 13, 5, 224), (16, 13, 6, 224), (16, 13, 7, 224), (16, 13, 8, 224), (16, 13, 9, 224),
   (16, 13, 10, 224), (16, 13, 11, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c10_pass :
    ∀ e ∈ certRowsW_16_45_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c10 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c11_pass :
    ∀ e ∈ certRowsW_16_45_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c11 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 9, 65), (16, 14, 10, 55), (16, 14, 11, 40), (16, 14, 12, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c12_pass :
    ∀ e ∈ certRowsW_16_45_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c12 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1021), (16, 4, 1, 1021), (16, 4, 2, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c0_pass :
    ∀ e ∈ certRowsW_16_23_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1003), (16, 5, 1, 1003), (16, 5, 2, 1003), (16, 5, 3, 1003), (16, 5, 4, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c1_pass :
    ∀ e ∈ certRowsW_16_23_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 955), (16, 6, 1, 955), (16, 6, 2, 955), (16, 6, 3, 955), (16, 6, 4, 955),
   (16, 6, 5, 747)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c2_pass :
    ∀ e ∈ certRowsW_16_23_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 885), (16, 7, 1, 885), (16, 7, 2, 885), (16, 7, 3, 885), (16, 7, 4, 885),
   (16, 7, 5, 885), (16, 7, 6, 699)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c3_pass :
    ∀ e ∈ certRowsW_16_23_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 797), (16, 8, 1, 797), (16, 8, 2, 797), (16, 8, 3, 797), (16, 8, 4, 797),
   (16, 8, 5, 797), (16, 8, 6, 797), (16, 8, 7, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c4_pass :
    ∀ e ∈ certRowsW_16_23_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 695), (16, 9, 1, 695), (16, 9, 2, 695), (16, 9, 3, 695), (16, 9, 4, 695),
   (16, 9, 5, 695), (16, 9, 6, 695), (16, 9, 7, 695), (16, 9, 8, 541)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c5_pass :
    ∀ e ∈ certRowsW_16_23_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 583), (16, 10, 1, 583), (16, 10, 2, 583), (16, 10, 3, 583), (16, 10, 4, 583),
   (16, 10, 5, 583), (16, 10, 6, 583), (16, 10, 7, 583), (16, 10, 8, 583), (16, 10, 9, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c6_pass :
    ∀ e ∈ certRowsW_16_23_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 464), (16, 11, 1, 464), (16, 11, 2, 464), (16, 11, 3, 464), (16, 11, 4, 464),
   (16, 11, 5, 464), (16, 11, 6, 464), (16, 11, 7, 464), (16, 11, 8, 464), (16, 11, 9, 464),
   (16, 11, 10, 327)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c7_pass :
    ∀ e ∈ certRowsW_16_23_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 343), (16, 12, 1, 343), (16, 12, 2, 343), (16, 12, 3, 343), (16, 12, 4, 343),
   (16, 12, 5, 343), (16, 12, 6, 343), (16, 12, 7, 343), (16, 12, 8, 343), (16, 12, 9, 343),
   (16, 12, 10, 343), (16, 12, 11, 208)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c8_pass :
    ∀ e ∈ certRowsW_16_23_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 223), (16, 13, 1, 223), (16, 13, 2, 223), (16, 13, 3, 223), (16, 13, 4, 223),
   (16, 13, 5, 223), (16, 13, 6, 223), (16, 13, 7, 223), (16, 13, 8, 223), (16, 13, 9, 223),
   (16, 13, 10, 223), (16, 13, 11, 177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c9_pass :
    ∀ e ∈ certRowsW_16_23_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c10_pass :
    ∀ e ∈ certRowsW_16_23_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 7, 77), (16, 14, 8, 72), (16, 14, 12, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c11_pass :
    ∀ e ∈ certRowsW_16_23_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1020), (16, 4, 1, 1020), (16, 4, 2, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c0_pass :
    ∀ e ∈ certRowsW_16_47_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 1001), (16, 5, 1, 1001), (16, 5, 2, 1001), (16, 5, 3, 1001), (16, 5, 4, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c1_pass :
    ∀ e ∈ certRowsW_16_47_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 953), (16, 6, 1, 953), (16, 6, 2, 953), (16, 6, 3, 953), (16, 6, 4, 953),
   (16, 6, 5, 745)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c2_pass :
    ∀ e ∈ certRowsW_16_47_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 883), (16, 7, 1, 883), (16, 7, 2, 883), (16, 7, 3, 883), (16, 7, 4, 883),
   (16, 7, 5, 883), (16, 7, 6, 697)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c3_pass :
    ∀ e ∈ certRowsW_16_47_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 795), (16, 8, 1, 795), (16, 8, 2, 795), (16, 8, 3, 795), (16, 8, 4, 795),
   (16, 8, 5, 795), (16, 8, 6, 795), (16, 8, 7, 627)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c4_pass :
    ∀ e ∈ certRowsW_16_47_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 694), (16, 9, 1, 694), (16, 9, 2, 694), (16, 9, 3, 694), (16, 9, 4, 694),
   (16, 9, 5, 694), (16, 9, 6, 694), (16, 9, 7, 694), (16, 9, 8, 539)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c5_pass :
    ∀ e ∈ certRowsW_16_47_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 582), (16, 10, 1, 582), (16, 10, 2, 582), (16, 10, 3, 582), (16, 10, 4, 582),
   (16, 10, 5, 582), (16, 10, 6, 582), (16, 10, 7, 582), (16, 10, 8, 582), (16, 10, 9, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c6_pass :
    ∀ e ∈ certRowsW_16_47_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 463), (16, 11, 1, 463), (16, 11, 2, 463), (16, 11, 3, 463), (16, 11, 4, 463),
   (16, 11, 5, 463), (16, 11, 6, 463), (16, 11, 7, 463), (16, 11, 8, 463), (16, 11, 9, 463),
   (16, 11, 10, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c7_pass :
    ∀ e ∈ certRowsW_16_47_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c7 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 341), (16, 12, 1, 341), (16, 12, 2, 341), (16, 12, 3, 341), (16, 12, 4, 341),
   (16, 12, 5, 341), (16, 12, 6, 341), (16, 12, 7, 341), (16, 12, 8, 341), (16, 12, 9, 341),
   (16, 12, 10, 341), (16, 12, 11, 207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c8_pass :
    ∀ e ∈ certRowsW_16_47_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c8 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 11, 176), (16, 13, 12, 85)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c9_pass :
    ∀ e ∈ certRowsW_16_47_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c9 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 8, 71), (16, 14, 9, 64), (16, 14, 10, 54), (16, 14, 11, 39), (16, 14, 12, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c10_pass :
    ∀ e ∈ certRowsW_16_47_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c10 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1018), (16, 4, 1, 1018), (16, 4, 2, 1018)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c0_pass :
    ∀ e ∈ certRowsW_16_3_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 999), (16, 5, 1, 999), (16, 5, 2, 999), (16, 5, 3, 999), (16, 5, 4, 762)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c1_pass :
    ∀ e ∈ certRowsW_16_3_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 951), (16, 6, 1, 951), (16, 6, 2, 951), (16, 6, 3, 951), (16, 6, 4, 951),
   (16, 6, 5, 743)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c2_pass :
    ∀ e ∈ certRowsW_16_3_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 881), (16, 7, 1, 881), (16, 7, 2, 881), (16, 7, 3, 881), (16, 7, 4, 881),
   (16, 7, 5, 881), (16, 7, 6, 695)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c3_pass :
    ∀ e ∈ certRowsW_16_3_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 794), (16, 8, 1, 794), (16, 8, 2, 794), (16, 8, 3, 794), (16, 8, 4, 794),
   (16, 8, 5, 794), (16, 8, 6, 794), (16, 8, 7, 625)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c4_pass :
    ∀ e ∈ certRowsW_16_3_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 692), (16, 9, 1, 692), (16, 9, 2, 692), (16, 9, 3, 692), (16, 9, 4, 692),
   (16, 9, 5, 692), (16, 9, 6, 692), (16, 9, 7, 692), (16, 9, 8, 538)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c5_pass :
    ∀ e ∈ certRowsW_16_3_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 580), (16, 10, 1, 580), (16, 10, 2, 580), (16, 10, 3, 580), (16, 10, 4, 580),
   (16, 10, 5, 580), (16, 10, 6, 580), (16, 10, 7, 580), (16, 10, 8, 580), (16, 10, 9, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c6_pass :
    ∀ e ∈ certRowsW_16_3_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 461), (16, 11, 1, 461), (16, 11, 2, 461), (16, 11, 3, 461), (16, 11, 4, 461),
   (16, 11, 5, 461), (16, 11, 6, 461), (16, 11, 7, 461), (16, 11, 8, 461), (16, 11, 9, 461),
   (16, 11, 10, 324)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c7_pass :
    ∀ e ∈ certRowsW_16_3_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 340), (16, 12, 1, 340), (16, 12, 2, 340), (16, 12, 3, 340), (16, 12, 4, 340),
   (16, 12, 5, 340), (16, 12, 6, 340), (16, 12, 7, 340), (16, 12, 8, 340), (16, 12, 9, 340),
   (16, 12, 10, 340), (16, 12, 11, 205)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c8_pass :
    ∀ e ∈ certRowsW_16_3_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 222), (16, 13, 1, 222), (16, 13, 2, 222), (16, 13, 3, 222), (16, 13, 4, 222),
   (16, 13, 5, 222), (16, 13, 6, 222), (16, 13, 7, 222), (16, 13, 8, 222), (16, 13, 9, 222),
   (16, 13, 10, 222), (16, 13, 11, 175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c9_pass :
    ∀ e ∈ certRowsW_16_3_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c10_pass :
    ∀ e ∈ certRowsW_16_3_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 7, 76), (16, 14, 8, 70), (16, 14, 9, 63), (16, 14, 10, 53), (16, 14, 11, 38)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c11_pass :
    ∀ e ∈ certRowsW_16_3_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1017), (16, 4, 1, 1017), (16, 4, 2, 1017)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c0_pass :
    ∀ e ∈ certRowsW_16_49_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 997), (16, 5, 1, 997), (16, 5, 2, 997), (16, 5, 3, 997), (16, 5, 4, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c1_pass :
    ∀ e ∈ certRowsW_16_49_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 949), (16, 6, 1, 949), (16, 6, 2, 949), (16, 6, 3, 949), (16, 6, 4, 949),
   (16, 6, 5, 741)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c2_pass :
    ∀ e ∈ certRowsW_16_49_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 880), (16, 7, 1, 880), (16, 7, 2, 880), (16, 7, 3, 880), (16, 7, 4, 880),
   (16, 7, 5, 880), (16, 7, 6, 693)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c3_pass :
    ∀ e ∈ certRowsW_16_49_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 792), (16, 8, 1, 792), (16, 8, 2, 792), (16, 8, 3, 792), (16, 8, 4, 792),
   (16, 8, 5, 792), (16, 8, 6, 792), (16, 8, 7, 624)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c4_pass :
    ∀ e ∈ certRowsW_16_49_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 690), (16, 9, 1, 690), (16, 9, 2, 690), (16, 9, 3, 690), (16, 9, 4, 690),
   (16, 9, 5, 690), (16, 9, 6, 690), (16, 9, 7, 690), (16, 9, 8, 536)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c5_pass :
    ∀ e ∈ certRowsW_16_49_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 579), (16, 10, 1, 579), (16, 10, 2, 579), (16, 10, 3, 579), (16, 10, 4, 579),
   (16, 10, 5, 579), (16, 10, 6, 579), (16, 10, 7, 579), (16, 10, 8, 579), (16, 10, 9, 434)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c6_pass :
    ∀ e ∈ certRowsW_16_49_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 460), (16, 11, 1, 460), (16, 11, 2, 460), (16, 11, 3, 460), (16, 11, 4, 460),
   (16, 11, 5, 460), (16, 11, 6, 460), (16, 11, 7, 460), (16, 11, 8, 460), (16, 11, 9, 460),
   (16, 11, 10, 323)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c7_pass :
    ∀ e ∈ certRowsW_16_49_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 339), (16, 12, 1, 339), (16, 12, 2, 339), (16, 12, 3, 339), (16, 12, 4, 339),
   (16, 12, 5, 339), (16, 12, 6, 339), (16, 12, 7, 339), (16, 12, 8, 339), (16, 12, 9, 339),
   (16, 12, 10, 339), (16, 12, 11, 204)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c8_pass :
    ∀ e ∈ certRowsW_16_49_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 221), (16, 13, 1, 221), (16, 13, 2, 221), (16, 13, 3, 221), (16, 13, 4, 221),
   (16, 13, 5, 221), (16, 13, 6, 221), (16, 13, 7, 221), (16, 13, 8, 221), (16, 13, 9, 221),
   (16, 13, 10, 221), (16, 13, 11, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c9_pass :
    ∀ e ∈ certRowsW_16_49_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 83)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c10_pass :
    ∀ e ∈ certRowsW_16_49_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c10 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 7, 75), (16, 14, 9, 62), (16, 14, 10, 52), (16, 14, 11, 37), (16, 14, 12, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c11_pass :
    ∀ e ∈ certRowsW_16_49_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c11 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1016), (16, 4, 1, 1016), (16, 4, 2, 1016)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c0_pass :
    ∀ e ∈ certRowsW_16_25_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 995), (16, 5, 1, 995), (16, 5, 2, 995), (16, 5, 3, 995), (16, 5, 4, 760)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c1_pass :
    ∀ e ∈ certRowsW_16_25_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 948), (16, 6, 1, 948), (16, 6, 2, 948), (16, 6, 3, 948), (16, 6, 4, 948),
   (16, 6, 5, 739)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c2_pass :
    ∀ e ∈ certRowsW_16_25_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 878), (16, 7, 1, 878), (16, 7, 2, 878), (16, 7, 3, 878), (16, 7, 4, 878),
   (16, 7, 5, 878), (16, 7, 6, 692)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c3_pass :
    ∀ e ∈ certRowsW_16_25_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 790), (16, 8, 1, 790), (16, 8, 2, 790), (16, 8, 3, 790), (16, 8, 4, 790),
   (16, 8, 5, 790), (16, 8, 6, 790), (16, 8, 7, 622)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c4_pass :
    ∀ e ∈ certRowsW_16_25_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 689), (16, 9, 1, 689), (16, 9, 2, 689), (16, 9, 3, 689), (16, 9, 4, 689),
   (16, 9, 5, 689), (16, 9, 6, 689), (16, 9, 7, 689), (16, 9, 8, 534)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c5_pass :
    ∀ e ∈ certRowsW_16_25_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 577), (16, 10, 1, 577), (16, 10, 2, 577), (16, 10, 3, 577), (16, 10, 4, 577),
   (16, 10, 5, 577), (16, 10, 6, 577), (16, 10, 7, 577), (16, 10, 8, 577), (16, 10, 9, 433)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c6_pass :
    ∀ e ∈ certRowsW_16_25_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 459), (16, 11, 1, 459), (16, 11, 2, 459), (16, 11, 3, 459), (16, 11, 4, 459),
   (16, 11, 5, 459), (16, 11, 6, 459), (16, 11, 7, 459), (16, 11, 8, 459), (16, 11, 9, 459),
   (16, 11, 10, 321)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c7_pass :
    ∀ e ∈ certRowsW_16_25_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 338), (16, 12, 1, 338), (16, 12, 2, 338), (16, 12, 3, 338), (16, 12, 4, 338),
   (16, 12, 5, 338), (16, 12, 6, 338), (16, 12, 7, 338), (16, 12, 8, 338), (16, 12, 9, 338),
   (16, 12, 10, 338), (16, 12, 11, 203)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c8_pass :
    ∀ e ∈ certRowsW_16_25_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 220), (16, 13, 1, 220), (16, 13, 2, 220), (16, 13, 3, 220), (16, 13, 4, 220),
   (16, 13, 5, 220), (16, 13, 6, 220), (16, 13, 7, 220), (16, 13, 8, 220), (16, 13, 9, 220),
   (16, 13, 10, 220), (16, 13, 11, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c9_pass :
    ∀ e ∈ certRowsW_16_25_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 82)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c10_pass :
    ∀ e ∈ certRowsW_16_25_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 7, 74), (16, 14, 8, 69), (16, 14, 9, 61), (16, 14, 10, 51), (16, 14, 11, 36),
   (16, 14, 12, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c11_pass :
    ∀ e ∈ certRowsW_16_25_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1015), (16, 4, 1, 1015), (16, 4, 2, 1015)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c0_pass :
    ∀ e ∈ certRowsW_16_13_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 991), (16, 5, 1, 991), (16, 5, 2, 991), (16, 5, 3, 991), (16, 5, 4, 759)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c1_pass :
    ∀ e ∈ certRowsW_16_13_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 944), (16, 6, 1, 944), (16, 6, 2, 944), (16, 6, 3, 944), (16, 6, 4, 944),
   (16, 6, 5, 735)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c2_pass :
    ∀ e ∈ certRowsW_16_13_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 874), (16, 7, 1, 874), (16, 7, 2, 874), (16, 7, 3, 874), (16, 7, 4, 874),
   (16, 7, 5, 874), (16, 7, 6, 688)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c3_pass :
    ∀ e ∈ certRowsW_16_13_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 787), (16, 8, 1, 787), (16, 8, 2, 787), (16, 8, 3, 787), (16, 8, 4, 787),
   (16, 8, 5, 787), (16, 8, 6, 787), (16, 8, 7, 618)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c4_pass :
    ∀ e ∈ certRowsW_16_13_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 686), (16, 9, 1, 686), (16, 9, 2, 686), (16, 9, 3, 686), (16, 9, 4, 686),
   (16, 9, 5, 686), (16, 9, 6, 686), (16, 9, 7, 686), (16, 9, 8, 531)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c5_pass :
    ∀ e ∈ certRowsW_16_13_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 574), (16, 10, 1, 574), (16, 10, 2, 574), (16, 10, 3, 574), (16, 10, 4, 574),
   (16, 10, 5, 574), (16, 10, 6, 574), (16, 10, 7, 574), (16, 10, 8, 574), (16, 10, 9, 430)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c6_pass :
    ∀ e ∈ certRowsW_16_13_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 456), (16, 11, 1, 456), (16, 11, 2, 456), (16, 11, 3, 456), (16, 11, 4, 456),
   (16, 11, 5, 456), (16, 11, 6, 456), (16, 11, 7, 456), (16, 11, 8, 456), (16, 11, 9, 456),
   (16, 11, 10, 318)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c7_pass :
    ∀ e ∈ certRowsW_16_13_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 336), (16, 12, 1, 336), (16, 12, 2, 336), (16, 12, 3, 336), (16, 12, 4, 336),
   (16, 12, 5, 336), (16, 12, 6, 336), (16, 12, 7, 336), (16, 12, 8, 336), (16, 12, 9, 336),
   (16, 12, 10, 336), (16, 12, 11, 200)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c8_pass :
    ∀ e ∈ certRowsW_16_13_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 218), (16, 13, 1, 218), (16, 13, 2, 218), (16, 13, 3, 218), (16, 13, 4, 218),
   (16, 13, 5, 218), (16, 13, 6, 218), (16, 13, 7, 218), (16, 13, 8, 218), (16, 13, 9, 218),
   (16, 13, 10, 218), (16, 13, 11, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c9_pass :
    ∀ e ∈ certRowsW_16_13_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 80)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c10_pass :
    ∀ e ∈ certRowsW_16_13_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 6, 77), (16, 14, 7, 73), (16, 14, 8, 67), (16, 14, 9, 60), (16, 14, 10, 50),
   (16, 14, 11, 35), (16, 14, 12, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c11_pass :
    ∀ e ∈ certRowsW_16_13_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1013), (16, 4, 1, 1013), (16, 4, 2, 1013)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c0_pass :
    ∀ e ∈ certRowsW_16_7_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 984), (16, 5, 1, 984), (16, 5, 2, 984), (16, 5, 3, 984), (16, 5, 4, 757)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c1_pass :
    ∀ e ∈ certRowsW_16_7_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 937), (16, 6, 1, 937), (16, 6, 2, 937), (16, 6, 3, 937), (16, 6, 4, 937),
   (16, 6, 5, 728)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c2_pass :
    ∀ e ∈ certRowsW_16_7_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 868), (16, 7, 1, 868), (16, 7, 2, 868), (16, 7, 3, 868), (16, 7, 4, 868),
   (16, 7, 5, 868), (16, 7, 6, 681)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c3_pass :
    ∀ e ∈ certRowsW_16_7_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 781), (16, 8, 1, 781), (16, 8, 2, 781), (16, 8, 3, 781), (16, 8, 4, 781),
   (16, 8, 5, 781), (16, 8, 6, 781), (16, 8, 7, 612)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c4_pass :
    ∀ e ∈ certRowsW_16_7_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 680), (16, 9, 1, 680), (16, 9, 2, 680), (16, 9, 3, 680), (16, 9, 4, 680),
   (16, 9, 5, 680), (16, 9, 6, 680), (16, 9, 7, 680), (16, 9, 8, 525)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c5_pass :
    ∀ e ∈ certRowsW_16_7_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 569), (16, 10, 1, 569), (16, 10, 2, 569), (16, 10, 3, 569), (16, 10, 4, 569),
   (16, 10, 5, 569), (16, 10, 6, 569), (16, 10, 7, 569), (16, 10, 8, 569), (16, 10, 9, 424)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c6_pass :
    ∀ e ∈ certRowsW_16_7_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 452), (16, 11, 1, 452), (16, 11, 2, 452), (16, 11, 3, 452), (16, 11, 4, 452),
   (16, 11, 5, 452), (16, 11, 6, 452), (16, 11, 7, 452), (16, 11, 8, 452), (16, 11, 9, 452),
   (16, 11, 10, 313)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c7_pass :
    ∀ e ∈ certRowsW_16_7_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 332), (16, 12, 1, 332), (16, 12, 2, 332), (16, 12, 3, 332), (16, 12, 4, 332),
   (16, 12, 5, 332), (16, 12, 6, 332), (16, 12, 7, 332), (16, 12, 8, 332), (16, 12, 9, 332),
   (16, 12, 10, 332), (16, 12, 11, 196)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c8_pass :
    ∀ e ∈ certRowsW_16_7_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 215), (16, 13, 1, 215), (16, 13, 2, 215), (16, 13, 3, 215), (16, 13, 4, 215),
   (16, 13, 5, 215), (16, 13, 6, 215), (16, 13, 7, 215), (16, 13, 8, 215), (16, 13, 9, 215),
   (16, 13, 10, 215), (16, 13, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c9_pass :
    ∀ e ∈ certRowsW_16_7_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 76)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c10_pass :
    ∀ e ∈ certRowsW_16_7_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 7, 71), (16, 14, 9, 58), (16, 14, 10, 48), (16, 14, 12, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_2_c11_pass :
    ∀ e ∈ certRowsW_16_7_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_57_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 983), (16, 5, 1, 983), (16, 5, 2, 983), (16, 5, 3, 983)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c0_pass :
    ∀ e ∈ certRowsW_16_57_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c0 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 936), (16, 6, 1, 936), (16, 6, 2, 936), (16, 6, 3, 936), (16, 6, 4, 936),
   (16, 6, 5, 727)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c1_pass :
    ∀ e ∈ certRowsW_16_57_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c1 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 866), (16, 7, 1, 866), (16, 7, 2, 866), (16, 7, 3, 866), (16, 7, 4, 866),
   (16, 7, 5, 866), (16, 7, 6, 680)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c2_pass :
    ∀ e ∈ certRowsW_16_57_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c2 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 779), (16, 8, 1, 779), (16, 8, 2, 779), (16, 8, 3, 779), (16, 8, 4, 779),
   (16, 8, 5, 779), (16, 8, 6, 779), (16, 8, 7, 610)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c3_pass :
    ∀ e ∈ certRowsW_16_57_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c3 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 678), (16, 9, 1, 678), (16, 9, 2, 678), (16, 9, 3, 678), (16, 9, 4, 678),
   (16, 9, 5, 678), (16, 9, 6, 678), (16, 9, 7, 678), (16, 9, 8, 523)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c4_pass :
    ∀ e ∈ certRowsW_16_57_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c4 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 568), (16, 10, 1, 568), (16, 10, 2, 568), (16, 10, 3, 568), (16, 10, 4, 568),
   (16, 10, 5, 568), (16, 10, 6, 568), (16, 10, 7, 568), (16, 10, 8, 568), (16, 10, 9, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c5_pass :
    ∀ e ∈ certRowsW_16_57_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c5 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 451), (16, 11, 1, 451), (16, 11, 2, 451), (16, 11, 3, 451), (16, 11, 4, 451),
   (16, 11, 5, 451), (16, 11, 6, 451), (16, 11, 7, 451), (16, 11, 8, 451), (16, 11, 9, 451),
   (16, 11, 10, 312)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c6_pass :
    ∀ e ∈ certRowsW_16_57_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c6 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 331), (16, 12, 1, 331), (16, 12, 2, 331), (16, 12, 3, 331), (16, 12, 4, 331),
   (16, 12, 5, 331), (16, 12, 6, 331), (16, 12, 7, 331), (16, 12, 8, 331), (16, 12, 9, 331),
   (16, 12, 10, 331), (16, 12, 11, 195)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c7_pass :
    ∀ e ∈ certRowsW_16_57_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c7 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 214), (16, 13, 1, 214), (16, 13, 2, 214), (16, 13, 3, 214), (16, 13, 4, 214),
   (16, 13, 5, 214), (16, 13, 6, 214), (16, 13, 7, 214), (16, 13, 8, 214), (16, 13, 9, 214),
   (16, 13, 10, 214), (16, 13, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c8_pass :
    ∀ e ∈ certRowsW_16_57_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c8 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 75)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c9_pass :
    ∀ e ∈ certRowsW_16_57_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c9 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_57_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 75), (16, 14, 7, 70), (16, 14, 8, 65),
   (16, 14, 9, 57), (16, 14, 10, 47), (16, 14, 11, 32), (16, 14, 12, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_57_16_c10_pass :
    ∀ e ∈ certRowsW_16_57_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_57_16_c10 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 918), (16, 6, 1, 918), (16, 6, 2, 918), (16, 6, 3, 918), (16, 6, 4, 918)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c0_pass :
    ∀ e ∈ certRowsW_16_69_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c0 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 849), (16, 7, 1, 849), (16, 7, 2, 849), (16, 7, 3, 849), (16, 7, 4, 849),
   (16, 7, 5, 849), (16, 7, 6, 662)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c1_pass :
    ∀ e ∈ certRowsW_16_69_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c1 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 763), (16, 8, 1, 763), (16, 8, 2, 763), (16, 8, 3, 763), (16, 8, 4, 763),
   (16, 8, 5, 763), (16, 8, 6, 763), (16, 8, 7, 593)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c2_pass :
    ∀ e ∈ certRowsW_16_69_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c2 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 664), (16, 9, 1, 664), (16, 9, 2, 664), (16, 9, 3, 664), (16, 9, 4, 664),
   (16, 9, 5, 664), (16, 9, 6, 664), (16, 9, 7, 664), (16, 9, 8, 507)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c3_pass :
    ∀ e ∈ certRowsW_16_69_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c3 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 555), (16, 10, 1, 555), (16, 10, 2, 555), (16, 10, 3, 555), (16, 10, 4, 555),
   (16, 10, 5, 555), (16, 10, 6, 555), (16, 10, 7, 555), (16, 10, 8, 555), (16, 10, 9, 408)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c4_pass :
    ∀ e ∈ certRowsW_16_69_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c4 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 439), (16, 11, 1, 439), (16, 11, 2, 439), (16, 11, 3, 439), (16, 11, 4, 439),
   (16, 11, 5, 439), (16, 11, 6, 439), (16, 11, 7, 439), (16, 11, 8, 439), (16, 11, 9, 439),
   (16, 11, 10, 299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c5_pass :
    ∀ e ∈ certRowsW_16_69_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c5 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 321), (16, 12, 1, 321), (16, 12, 2, 321), (16, 12, 3, 321), (16, 12, 4, 321),
   (16, 12, 5, 321), (16, 12, 6, 321), (16, 12, 7, 321), (16, 12, 8, 321), (16, 12, 9, 321),
   (16, 12, 10, 321), (16, 12, 11, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c6_pass :
    ∀ e ∈ certRowsW_16_69_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c6 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 207), (16, 13, 1, 207), (16, 13, 2, 207), (16, 13, 3, 207), (16, 13, 4, 207),
   (16, 13, 5, 207), (16, 13, 6, 207), (16, 13, 7, 207), (16, 13, 8, 207), (16, 13, 9, 207),
   (16, 13, 10, 207), (16, 13, 11, 159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c7_pass :
    ∀ e ∈ certRowsW_16_69_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c7 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 65)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c8_pass :
    ∀ e ∈ certRowsW_16_69_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c8 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_69_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 3, 77), (16, 14, 4, 76), (16, 14, 5, 73), (16, 14, 6, 69), (16, 14, 7, 65),
   (16, 14, 8, 59), (16, 14, 9, 52), (16, 14, 10, 41), (16, 14, 11, 26), (16, 14, 12, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_69_16_c9_pass :
    ∀ e ∈ certRowsW_16_69_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_69_16_c9 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 914), (16, 6, 1, 914), (16, 6, 2, 914), (16, 6, 3, 914), (16, 6, 4, 914)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c0_pass :
    ∀ e ∈ certRowsW_16_77_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c0 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 840), (16, 7, 1, 840), (16, 7, 2, 840), (16, 7, 3, 840), (16, 7, 4, 840),
   (16, 7, 5, 840), (16, 7, 6, 658)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c1_pass :
    ∀ e ∈ certRowsW_16_77_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c1 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 754), (16, 8, 1, 754), (16, 8, 2, 754), (16, 8, 3, 754), (16, 8, 4, 754),
   (16, 8, 5, 754), (16, 8, 6, 754), (16, 8, 7, 584)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c2_pass :
    ∀ e ∈ certRowsW_16_77_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c2 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 656), (16, 9, 1, 656), (16, 9, 2, 656), (16, 9, 3, 656), (16, 9, 4, 656),
   (16, 9, 5, 656), (16, 9, 6, 656), (16, 9, 7, 656), (16, 9, 8, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c3_pass :
    ∀ e ∈ certRowsW_16_77_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c3 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 547), (16, 10, 1, 547), (16, 10, 2, 547), (16, 10, 3, 547), (16, 10, 4, 547),
   (16, 10, 5, 547), (16, 10, 6, 547), (16, 10, 7, 547), (16, 10, 8, 547), (16, 10, 9, 400)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c4_pass :
    ∀ e ∈ certRowsW_16_77_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c4 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 433), (16, 11, 1, 433), (16, 11, 2, 433), (16, 11, 3, 433), (16, 11, 4, 433),
   (16, 11, 5, 433), (16, 11, 6, 433), (16, 11, 7, 433), (16, 11, 8, 433), (16, 11, 9, 433),
   (16, 11, 10, 291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c5_pass :
    ∀ e ∈ certRowsW_16_77_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c5 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 316), (16, 12, 1, 316), (16, 12, 2, 316), (16, 12, 3, 316), (16, 12, 4, 316),
   (16, 12, 5, 316), (16, 12, 6, 316), (16, 12, 7, 316), (16, 12, 8, 316), (16, 12, 9, 316),
   (16, 12, 10, 316), (16, 12, 11, 177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c6_pass :
    ∀ e ∈ certRowsW_16_77_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c6 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 203), (16, 13, 1, 203), (16, 13, 2, 203), (16, 13, 3, 203), (16, 13, 4, 203),
   (16, 13, 5, 203), (16, 13, 6, 203), (16, 13, 7, 203), (16, 13, 8, 203), (16, 13, 9, 203),
   (16, 13, 10, 203), (16, 13, 11, 155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c7_pass :
    ∀ e ∈ certRowsW_16_77_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c7 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 60)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c8_pass :
    ∀ e ∈ certRowsW_16_77_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c8 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_77_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 75), (16, 14, 4, 73), (16, 14, 5, 70),
   (16, 14, 6, 66), (16, 14, 7, 62), (16, 14, 8, 56), (16, 14, 9, 49), (16, 14, 10, 38),
   (16, 14, 11, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_77_16_c9_pass :
    ∀ e ∈ certRowsW_16_77_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_77_16_c9 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_16_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 744), (16, 8, 1, 744), (16, 8, 2, 744), (16, 8, 3, 744), (16, 8, 4, 744),
   (16, 8, 5, 744), (16, 8, 6, 744)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_11_2_c0_pass :
    ∀ e ∈ certRowsW_16_11_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 646), (16, 9, 1, 646), (16, 9, 2, 646), (16, 9, 3, 646), (16, 9, 4, 646),
   (16, 9, 5, 646), (16, 9, 6, 646), (16, 9, 7, 646), (16, 9, 8, 488)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_11_2_c1_pass :
    ∀ e ∈ certRowsW_16_11_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 539), (16, 10, 1, 539), (16, 10, 2, 539), (16, 10, 3, 539), (16, 10, 4, 539),
   (16, 10, 5, 539), (16, 10, 6, 539), (16, 10, 7, 539), (16, 10, 8, 539), (16, 10, 9, 390)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_11_2_c2_pass :
    ∀ e ∈ certRowsW_16_11_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 426), (16, 11, 1, 426), (16, 11, 2, 426), (16, 11, 3, 426), (16, 11, 4, 426),
   (16, 11, 5, 426), (16, 11, 6, 426), (16, 11, 7, 426), (16, 11, 8, 426), (16, 11, 9, 426),
   (16, 11, 10, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_11_2_c3_pass :
    ∀ e ∈ certRowsW_16_11_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 310), (16, 12, 1, 310), (16, 12, 2, 310), (16, 12, 3, 310), (16, 12, 4, 310),
   (16, 12, 5, 310), (16, 12, 6, 310), (16, 12, 7, 310), (16, 12, 8, 310), (16, 12, 9, 310),
   (16, 12, 10, 310), (16, 12, 11, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_11_2_c4_pass :
    ∀ e ∈ certRowsW_16_11_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 199), (16, 13, 1, 199), (16, 13, 2, 199), (16, 13, 3, 199), (16, 13, 4, 199),
   (16, 13, 5, 199), (16, 13, 6, 199), (16, 13, 7, 199), (16, 13, 8, 199), (16, 13, 9, 199),
   (16, 13, 10, 199), (16, 13, 11, 150)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_11_2_c5_pass :
    ∀ e ∈ certRowsW_16_11_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 54)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_11_2_c6_pass :
    ∀ e ∈ certRowsW_16_11_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 1, 76), (16, 14, 2, 74), (16, 14, 3, 72), (16, 14, 4, 70), (16, 14, 5, 67),
   (16, 14, 6, 63), (16, 14, 7, 59), (16, 14, 8, 53), (16, 14, 9, 45), (16, 14, 10, 35),
   (16, 14, 11, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_11_2_c7_pass :
    ∀ e ∈ certRowsW_16_11_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_8_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c0_pass :
    ∀ e ∈ certRowsW_16_8_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 2, 0, 985), (16, 2, 1, 622)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c1_pass :
    ∀ e ∈ certRowsW_16_8_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 1019), (16, 3, 1, 1019), (16, 3, 2, 729)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c2_pass :
    ∀ e ∈ certRowsW_16_8_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 1012), (16, 4, 1, 1012), (16, 4, 2, 1012), (16, 4, 3, 763)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c3_pass :
    ∀ e ∈ certRowsW_16_8_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 974), (16, 5, 1, 974), (16, 5, 2, 974), (16, 5, 3, 974), (16, 5, 4, 756)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c4_pass :
    ∀ e ∈ certRowsW_16_8_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 913), (16, 6, 1, 913), (16, 6, 2, 913), (16, 6, 3, 913), (16, 6, 4, 913),
   (16, 6, 5, 718)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c5_pass :
    ∀ e ∈ certRowsW_16_8_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 834), (16, 7, 1, 834), (16, 7, 2, 834), (16, 7, 3, 834), (16, 7, 4, 834),
   (16, 7, 5, 834), (16, 7, 6, 657)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c6_pass :
    ∀ e ∈ certRowsW_16_8_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 741), (16, 8, 1, 741), (16, 8, 2, 741), (16, 8, 3, 741), (16, 8, 4, 741),
   (16, 8, 5, 741), (16, 8, 6, 741), (16, 8, 7, 578)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c7_pass :
    ∀ e ∈ certRowsW_16_8_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c7 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 638), (16, 9, 1, 638), (16, 9, 2, 638), (16, 9, 3, 638), (16, 9, 4, 638),
   (16, 9, 5, 638), (16, 9, 6, 638), (16, 9, 7, 638), (16, 9, 8, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c8_pass :
    ∀ e ∈ certRowsW_16_8_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c8 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 528), (16, 10, 1, 528), (16, 10, 2, 528), (16, 10, 3, 528), (16, 10, 4, 528),
   (16, 10, 5, 528), (16, 10, 6, 528), (16, 10, 7, 528), (16, 10, 8, 528), (16, 10, 9, 382)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c9_pass :
    ∀ e ∈ certRowsW_16_8_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c9 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 414), (16, 11, 1, 414), (16, 11, 2, 414), (16, 11, 3, 414), (16, 11, 4, 414),
   (16, 11, 5, 414), (16, 11, 6, 414), (16, 11, 7, 414), (16, 11, 8, 414), (16, 11, 9, 414),
   (16, 11, 10, 272)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c10_pass :
    ∀ e ∈ certRowsW_16_8_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c10 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 299), (16, 12, 1, 299), (16, 12, 2, 299), (16, 12, 3, 299), (16, 12, 4, 299),
   (16, 12, 5, 299), (16, 12, 6, 299), (16, 12, 7, 299), (16, 12, 8, 299), (16, 12, 9, 299),
   (16, 12, 10, 299), (16, 12, 11, 158)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c11_pass :
    ∀ e ∈ certRowsW_16_8_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c11 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 190), (16, 13, 1, 190), (16, 13, 2, 190), (16, 13, 3, 190), (16, 13, 4, 190),
   (16, 13, 5, 190), (16, 13, 6, 190), (16, 13, 7, 190), (16, 13, 8, 190), (16, 13, 9, 190),
   (16, 13, 10, 190), (16, 13, 11, 141)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c12_pass :
    ∀ e ∈ certRowsW_16_8_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c12 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c13_pass :
    ∀ e ∈ certRowsW_16_8_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c13 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 0, 73), (16, 14, 1, 72), (16, 14, 2, 70), (16, 14, 3, 68), (16, 14, 4, 65),
   (16, 14, 5, 62), (16, 14, 6, 58), (16, 14, 7, 53), (16, 14, 8, 47), (16, 14, 9, 39),
   (16, 14, 10, 28), (16, 14, 11, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c14_pass :
    ∀ e ∈ certRowsW_16_8_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c14 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certTableW_16_g0 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((25 : ℚ) / 16, certRowsW_16_25_16_c0),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c1),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c2),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c3),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c4),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c5),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c6),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c7),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c8),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c9),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c10),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c11),
  ((25 : ℚ) / 16, certRowsW_16_25_16_c12),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c2),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c3),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c4),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c5),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c6),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c7),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c8),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c9),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c10),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c11),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c12),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c0),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c1),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c2),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c3),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c4),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c5)
]

theorem certTableW_16_g0_pass :
    ∀ p ∈ certTableW_16_g0, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_25_16_c0_pass e he
  · exact certRowsW_16_25_16_c1_pass e he
  · exact certRowsW_16_25_16_c2_pass e he
  · exact certRowsW_16_25_16_c3_pass e he
  · exact certRowsW_16_25_16_c4_pass e he
  · exact certRowsW_16_25_16_c5_pass e he
  · exact certRowsW_16_25_16_c6_pass e he
  · exact certRowsW_16_25_16_c7_pass e he
  · exact certRowsW_16_25_16_c8_pass e he
  · exact certRowsW_16_25_16_c9_pass e he
  · exact certRowsW_16_25_16_c10_pass e he
  · exact certRowsW_16_25_16_c11_pass e he
  · exact certRowsW_16_25_16_c12_pass e he
  · exact certRowsW_16_13_8_c0_pass e he
  · exact certRowsW_16_13_8_c1_pass e he
  · exact certRowsW_16_13_8_c2_pass e he
  · exact certRowsW_16_13_8_c3_pass e he
  · exact certRowsW_16_13_8_c4_pass e he
  · exact certRowsW_16_13_8_c5_pass e he
  · exact certRowsW_16_13_8_c6_pass e he
  · exact certRowsW_16_13_8_c7_pass e he
  · exact certRowsW_16_13_8_c8_pass e he
  · exact certRowsW_16_13_8_c9_pass e he
  · exact certRowsW_16_13_8_c10_pass e he
  · exact certRowsW_16_13_8_c11_pass e he
  · exact certRowsW_16_13_8_c12_pass e he
  · exact certRowsW_16_27_16_c0_pass e he
  · exact certRowsW_16_27_16_c1_pass e he
  · exact certRowsW_16_27_16_c2_pass e he
  · exact certRowsW_16_27_16_c3_pass e he
  · exact certRowsW_16_27_16_c4_pass e he
  · exact certRowsW_16_27_16_c5_pass e he

def certTableW_16_g1 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((27 : ℚ) / 16, certRowsW_16_27_16_c6),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c7),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c8),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c9),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c10),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c11),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c12),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c13),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c0),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c1),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c2),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c3),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c4),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c5),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c6),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c7),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c8),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c9),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c10),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c11),
  ((7 : ℚ) / 4, certRowsW_16_7_4_c12),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c0),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c1),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c2),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c3),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c4),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c5),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c6),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c7),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c8),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c9),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c10)
]

theorem certTableW_16_g1_pass :
    ∀ p ∈ certTableW_16_g1, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_27_16_c6_pass e he
  · exact certRowsW_16_27_16_c7_pass e he
  · exact certRowsW_16_27_16_c8_pass e he
  · exact certRowsW_16_27_16_c9_pass e he
  · exact certRowsW_16_27_16_c10_pass e he
  · exact certRowsW_16_27_16_c11_pass e he
  · exact certRowsW_16_27_16_c12_pass e he
  · exact certRowsW_16_27_16_c13_pass e he
  · exact certRowsW_16_7_4_c0_pass e he
  · exact certRowsW_16_7_4_c1_pass e he
  · exact certRowsW_16_7_4_c2_pass e he
  · exact certRowsW_16_7_4_c3_pass e he
  · exact certRowsW_16_7_4_c4_pass e he
  · exact certRowsW_16_7_4_c5_pass e he
  · exact certRowsW_16_7_4_c6_pass e he
  · exact certRowsW_16_7_4_c7_pass e he
  · exact certRowsW_16_7_4_c8_pass e he
  · exact certRowsW_16_7_4_c9_pass e he
  · exact certRowsW_16_7_4_c10_pass e he
  · exact certRowsW_16_7_4_c11_pass e he
  · exact certRowsW_16_7_4_c12_pass e he
  · exact certRowsW_16_29_16_c0_pass e he
  · exact certRowsW_16_29_16_c1_pass e he
  · exact certRowsW_16_29_16_c2_pass e he
  · exact certRowsW_16_29_16_c3_pass e he
  · exact certRowsW_16_29_16_c4_pass e he
  · exact certRowsW_16_29_16_c5_pass e he
  · exact certRowsW_16_29_16_c6_pass e he
  · exact certRowsW_16_29_16_c7_pass e he
  · exact certRowsW_16_29_16_c8_pass e he
  · exact certRowsW_16_29_16_c9_pass e he
  · exact certRowsW_16_29_16_c10_pass e he

def certTableW_16_g2 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((29 : ℚ) / 16, certRowsW_16_29_16_c11),
  ((29 : ℚ) / 16, certRowsW_16_29_16_c12),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c2),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c3),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c4),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c5),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c6),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c7),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c8),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c9),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c10),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c11),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c12),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c0),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c1),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c2),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c3),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c4),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c5),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c6),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c7),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c8),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c9),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c10),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c11),
  ((31 : ℚ) / 16, certRowsW_16_31_16_c12),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c0),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c1),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c2),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c3)
]

theorem certTableW_16_g2_pass :
    ∀ p ∈ certTableW_16_g2, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_29_16_c11_pass e he
  · exact certRowsW_16_29_16_c12_pass e he
  · exact certRowsW_16_15_8_c0_pass e he
  · exact certRowsW_16_15_8_c1_pass e he
  · exact certRowsW_16_15_8_c2_pass e he
  · exact certRowsW_16_15_8_c3_pass e he
  · exact certRowsW_16_15_8_c4_pass e he
  · exact certRowsW_16_15_8_c5_pass e he
  · exact certRowsW_16_15_8_c6_pass e he
  · exact certRowsW_16_15_8_c7_pass e he
  · exact certRowsW_16_15_8_c8_pass e he
  · exact certRowsW_16_15_8_c9_pass e he
  · exact certRowsW_16_15_8_c10_pass e he
  · exact certRowsW_16_15_8_c11_pass e he
  · exact certRowsW_16_15_8_c12_pass e he
  · exact certRowsW_16_31_16_c0_pass e he
  · exact certRowsW_16_31_16_c1_pass e he
  · exact certRowsW_16_31_16_c2_pass e he
  · exact certRowsW_16_31_16_c3_pass e he
  · exact certRowsW_16_31_16_c4_pass e he
  · exact certRowsW_16_31_16_c5_pass e he
  · exact certRowsW_16_31_16_c6_pass e he
  · exact certRowsW_16_31_16_c7_pass e he
  · exact certRowsW_16_31_16_c8_pass e he
  · exact certRowsW_16_31_16_c9_pass e he
  · exact certRowsW_16_31_16_c10_pass e he
  · exact certRowsW_16_31_16_c11_pass e he
  · exact certRowsW_16_31_16_c12_pass e he
  · exact certRowsW_16_33_16_c0_pass e he
  · exact certRowsW_16_33_16_c1_pass e he
  · exact certRowsW_16_33_16_c2_pass e he
  · exact certRowsW_16_33_16_c3_pass e he

def certTableW_16_g3 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((33 : ℚ) / 16, certRowsW_16_33_16_c4),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c5),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c6),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c7),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c8),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c9),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c10),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c11),
  ((33 : ℚ) / 16, certRowsW_16_33_16_c12),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c0),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c1),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c2),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c3),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c4),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c5),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c6),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c7),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c8),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c9),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c10),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c11),
  ((35 : ℚ) / 16, certRowsW_16_35_16_c12),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c1),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c2),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c3),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c4),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c5),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c6),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c7),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c8),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c9)
]

theorem certTableW_16_g3_pass :
    ∀ p ∈ certTableW_16_g3, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_33_16_c4_pass e he
  · exact certRowsW_16_33_16_c5_pass e he
  · exact certRowsW_16_33_16_c6_pass e he
  · exact certRowsW_16_33_16_c7_pass e he
  · exact certRowsW_16_33_16_c8_pass e he
  · exact certRowsW_16_33_16_c9_pass e he
  · exact certRowsW_16_33_16_c10_pass e he
  · exact certRowsW_16_33_16_c11_pass e he
  · exact certRowsW_16_33_16_c12_pass e he
  · exact certRowsW_16_35_16_c0_pass e he
  · exact certRowsW_16_35_16_c1_pass e he
  · exact certRowsW_16_35_16_c2_pass e he
  · exact certRowsW_16_35_16_c3_pass e he
  · exact certRowsW_16_35_16_c4_pass e he
  · exact certRowsW_16_35_16_c5_pass e he
  · exact certRowsW_16_35_16_c6_pass e he
  · exact certRowsW_16_35_16_c7_pass e he
  · exact certRowsW_16_35_16_c8_pass e he
  · exact certRowsW_16_35_16_c9_pass e he
  · exact certRowsW_16_35_16_c10_pass e he
  · exact certRowsW_16_35_16_c11_pass e he
  · exact certRowsW_16_35_16_c12_pass e he
  · exact certRowsW_16_19_8_c0_pass e he
  · exact certRowsW_16_19_8_c1_pass e he
  · exact certRowsW_16_19_8_c2_pass e he
  · exact certRowsW_16_19_8_c3_pass e he
  · exact certRowsW_16_19_8_c4_pass e he
  · exact certRowsW_16_19_8_c5_pass e he
  · exact certRowsW_16_19_8_c6_pass e he
  · exact certRowsW_16_19_8_c7_pass e he
  · exact certRowsW_16_19_8_c8_pass e he
  · exact certRowsW_16_19_8_c9_pass e he

def certTableW_16_g4 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((19 : ℚ) / 8, certRowsW_16_19_8_c10),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c11),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c12),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c0),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c1),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c2),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c3),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c4),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c5),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c6),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c7),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c8),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c9),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c10),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c11),
  ((41 : ℚ) / 16, certRowsW_16_41_16_c12),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c3),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c4),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c5),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c6),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c7),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c8),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c9),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c10),
  ((43 : ℚ) / 16, certRowsW_16_43_16_c11),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c3)
]

theorem certTableW_16_g4_pass :
    ∀ p ∈ certTableW_16_g4, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_19_8_c10_pass e he
  · exact certRowsW_16_19_8_c11_pass e he
  · exact certRowsW_16_19_8_c12_pass e he
  · exact certRowsW_16_41_16_c0_pass e he
  · exact certRowsW_16_41_16_c1_pass e he
  · exact certRowsW_16_41_16_c2_pass e he
  · exact certRowsW_16_41_16_c3_pass e he
  · exact certRowsW_16_41_16_c4_pass e he
  · exact certRowsW_16_41_16_c5_pass e he
  · exact certRowsW_16_41_16_c6_pass e he
  · exact certRowsW_16_41_16_c7_pass e he
  · exact certRowsW_16_41_16_c8_pass e he
  · exact certRowsW_16_41_16_c9_pass e he
  · exact certRowsW_16_41_16_c10_pass e he
  · exact certRowsW_16_41_16_c11_pass e he
  · exact certRowsW_16_41_16_c12_pass e he
  · exact certRowsW_16_43_16_c0_pass e he
  · exact certRowsW_16_43_16_c1_pass e he
  · exact certRowsW_16_43_16_c2_pass e he
  · exact certRowsW_16_43_16_c3_pass e he
  · exact certRowsW_16_43_16_c4_pass e he
  · exact certRowsW_16_43_16_c5_pass e he
  · exact certRowsW_16_43_16_c6_pass e he
  · exact certRowsW_16_43_16_c7_pass e he
  · exact certRowsW_16_43_16_c8_pass e he
  · exact certRowsW_16_43_16_c9_pass e he
  · exact certRowsW_16_43_16_c10_pass e he
  · exact certRowsW_16_43_16_c11_pass e he
  · exact certRowsW_16_45_16_c0_pass e he
  · exact certRowsW_16_45_16_c1_pass e he
  · exact certRowsW_16_45_16_c2_pass e he
  · exact certRowsW_16_45_16_c3_pass e he

def certTableW_16_g5 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((45 : ℚ) / 16, certRowsW_16_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c8),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c9),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c10),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c11),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c12),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c1),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c2),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c3),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c4),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c5),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c6),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c7),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c8),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c9),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c10),
  ((23 : ℚ) / 8, certRowsW_16_23_8_c11),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c0),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c1),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c2),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c3),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c4),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c5),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c6),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c7),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c8),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c9),
  ((47 : ℚ) / 16, certRowsW_16_47_16_c10)
]

theorem certTableW_16_g5_pass :
    ∀ p ∈ certTableW_16_g5, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_45_16_c4_pass e he
  · exact certRowsW_16_45_16_c5_pass e he
  · exact certRowsW_16_45_16_c6_pass e he
  · exact certRowsW_16_45_16_c7_pass e he
  · exact certRowsW_16_45_16_c8_pass e he
  · exact certRowsW_16_45_16_c9_pass e he
  · exact certRowsW_16_45_16_c10_pass e he
  · exact certRowsW_16_45_16_c11_pass e he
  · exact certRowsW_16_45_16_c12_pass e he
  · exact certRowsW_16_23_8_c0_pass e he
  · exact certRowsW_16_23_8_c1_pass e he
  · exact certRowsW_16_23_8_c2_pass e he
  · exact certRowsW_16_23_8_c3_pass e he
  · exact certRowsW_16_23_8_c4_pass e he
  · exact certRowsW_16_23_8_c5_pass e he
  · exact certRowsW_16_23_8_c6_pass e he
  · exact certRowsW_16_23_8_c7_pass e he
  · exact certRowsW_16_23_8_c8_pass e he
  · exact certRowsW_16_23_8_c9_pass e he
  · exact certRowsW_16_23_8_c10_pass e he
  · exact certRowsW_16_23_8_c11_pass e he
  · exact certRowsW_16_47_16_c0_pass e he
  · exact certRowsW_16_47_16_c1_pass e he
  · exact certRowsW_16_47_16_c2_pass e he
  · exact certRowsW_16_47_16_c3_pass e he
  · exact certRowsW_16_47_16_c4_pass e he
  · exact certRowsW_16_47_16_c5_pass e he
  · exact certRowsW_16_47_16_c6_pass e he
  · exact certRowsW_16_47_16_c7_pass e he
  · exact certRowsW_16_47_16_c8_pass e he
  · exact certRowsW_16_47_16_c9_pass e he
  · exact certRowsW_16_47_16_c10_pass e he

def certTableW_16_g6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((3 : ℚ), certRowsW_16_3_1_c0),
  ((3 : ℚ), certRowsW_16_3_1_c1),
  ((3 : ℚ), certRowsW_16_3_1_c2),
  ((3 : ℚ), certRowsW_16_3_1_c3),
  ((3 : ℚ), certRowsW_16_3_1_c4),
  ((3 : ℚ), certRowsW_16_3_1_c5),
  ((3 : ℚ), certRowsW_16_3_1_c6),
  ((3 : ℚ), certRowsW_16_3_1_c7),
  ((3 : ℚ), certRowsW_16_3_1_c8),
  ((3 : ℚ), certRowsW_16_3_1_c9),
  ((3 : ℚ), certRowsW_16_3_1_c10),
  ((3 : ℚ), certRowsW_16_3_1_c11),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c0),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c1),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c2),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c3),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c4),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c5),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c6),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c7),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c8),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c9),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c10),
  ((49 : ℚ) / 16, certRowsW_16_49_16_c11),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c0),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c1),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c2),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c3),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c4),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c5),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c6),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c7)
]

theorem certTableW_16_g6_pass :
    ∀ p ∈ certTableW_16_g6, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_3_1_c0_pass e he
  · exact certRowsW_16_3_1_c1_pass e he
  · exact certRowsW_16_3_1_c2_pass e he
  · exact certRowsW_16_3_1_c3_pass e he
  · exact certRowsW_16_3_1_c4_pass e he
  · exact certRowsW_16_3_1_c5_pass e he
  · exact certRowsW_16_3_1_c6_pass e he
  · exact certRowsW_16_3_1_c7_pass e he
  · exact certRowsW_16_3_1_c8_pass e he
  · exact certRowsW_16_3_1_c9_pass e he
  · exact certRowsW_16_3_1_c10_pass e he
  · exact certRowsW_16_3_1_c11_pass e he
  · exact certRowsW_16_49_16_c0_pass e he
  · exact certRowsW_16_49_16_c1_pass e he
  · exact certRowsW_16_49_16_c2_pass e he
  · exact certRowsW_16_49_16_c3_pass e he
  · exact certRowsW_16_49_16_c4_pass e he
  · exact certRowsW_16_49_16_c5_pass e he
  · exact certRowsW_16_49_16_c6_pass e he
  · exact certRowsW_16_49_16_c7_pass e he
  · exact certRowsW_16_49_16_c8_pass e he
  · exact certRowsW_16_49_16_c9_pass e he
  · exact certRowsW_16_49_16_c10_pass e he
  · exact certRowsW_16_49_16_c11_pass e he
  · exact certRowsW_16_25_8_c0_pass e he
  · exact certRowsW_16_25_8_c1_pass e he
  · exact certRowsW_16_25_8_c2_pass e he
  · exact certRowsW_16_25_8_c3_pass e he
  · exact certRowsW_16_25_8_c4_pass e he
  · exact certRowsW_16_25_8_c5_pass e he
  · exact certRowsW_16_25_8_c6_pass e he
  · exact certRowsW_16_25_8_c7_pass e he

def certTableW_16_g7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((25 : ℚ) / 8, certRowsW_16_25_8_c8),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c9),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c10),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c11),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c1),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c2),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c3),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c4),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c5),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c6),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c7),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c8),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c9),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c10),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c11),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c0),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c1),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c2),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c3),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c4),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c5),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c6),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c7),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c8),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c9),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c10),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c11),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c0),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c1),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c2),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c3)
]

theorem certTableW_16_g7_pass :
    ∀ p ∈ certTableW_16_g7, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_25_8_c8_pass e he
  · exact certRowsW_16_25_8_c9_pass e he
  · exact certRowsW_16_25_8_c10_pass e he
  · exact certRowsW_16_25_8_c11_pass e he
  · exact certRowsW_16_13_4_c0_pass e he
  · exact certRowsW_16_13_4_c1_pass e he
  · exact certRowsW_16_13_4_c2_pass e he
  · exact certRowsW_16_13_4_c3_pass e he
  · exact certRowsW_16_13_4_c4_pass e he
  · exact certRowsW_16_13_4_c5_pass e he
  · exact certRowsW_16_13_4_c6_pass e he
  · exact certRowsW_16_13_4_c7_pass e he
  · exact certRowsW_16_13_4_c8_pass e he
  · exact certRowsW_16_13_4_c9_pass e he
  · exact certRowsW_16_13_4_c10_pass e he
  · exact certRowsW_16_13_4_c11_pass e he
  · exact certRowsW_16_7_2_c0_pass e he
  · exact certRowsW_16_7_2_c1_pass e he
  · exact certRowsW_16_7_2_c2_pass e he
  · exact certRowsW_16_7_2_c3_pass e he
  · exact certRowsW_16_7_2_c4_pass e he
  · exact certRowsW_16_7_2_c5_pass e he
  · exact certRowsW_16_7_2_c6_pass e he
  · exact certRowsW_16_7_2_c7_pass e he
  · exact certRowsW_16_7_2_c8_pass e he
  · exact certRowsW_16_7_2_c9_pass e he
  · exact certRowsW_16_7_2_c10_pass e he
  · exact certRowsW_16_7_2_c11_pass e he
  · exact certRowsW_16_57_16_c0_pass e he
  · exact certRowsW_16_57_16_c1_pass e he
  · exact certRowsW_16_57_16_c2_pass e he
  · exact certRowsW_16_57_16_c3_pass e he

def certTableW_16_g8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((57 : ℚ) / 16, certRowsW_16_57_16_c4),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c5),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c6),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c7),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c8),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c9),
  ((57 : ℚ) / 16, certRowsW_16_57_16_c10),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c0),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c1),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c2),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c3),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c4),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c5),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c6),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c7),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c8),
  ((69 : ℚ) / 16, certRowsW_16_69_16_c9),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c0),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c1),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c2),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c3),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c4),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c5),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c6),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c7),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c8),
  ((77 : ℚ) / 16, certRowsW_16_77_16_c9),
  ((11 : ℚ) / 2, certRowsW_16_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_16_11_2_c1),
  ((11 : ℚ) / 2, certRowsW_16_11_2_c2),
  ((11 : ℚ) / 2, certRowsW_16_11_2_c3),
  ((11 : ℚ) / 2, certRowsW_16_11_2_c4)
]

theorem certTableW_16_g8_pass :
    ∀ p ∈ certTableW_16_g8, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_57_16_c4_pass e he
  · exact certRowsW_16_57_16_c5_pass e he
  · exact certRowsW_16_57_16_c6_pass e he
  · exact certRowsW_16_57_16_c7_pass e he
  · exact certRowsW_16_57_16_c8_pass e he
  · exact certRowsW_16_57_16_c9_pass e he
  · exact certRowsW_16_57_16_c10_pass e he
  · exact certRowsW_16_69_16_c0_pass e he
  · exact certRowsW_16_69_16_c1_pass e he
  · exact certRowsW_16_69_16_c2_pass e he
  · exact certRowsW_16_69_16_c3_pass e he
  · exact certRowsW_16_69_16_c4_pass e he
  · exact certRowsW_16_69_16_c5_pass e he
  · exact certRowsW_16_69_16_c6_pass e he
  · exact certRowsW_16_69_16_c7_pass e he
  · exact certRowsW_16_69_16_c8_pass e he
  · exact certRowsW_16_69_16_c9_pass e he
  · exact certRowsW_16_77_16_c0_pass e he
  · exact certRowsW_16_77_16_c1_pass e he
  · exact certRowsW_16_77_16_c2_pass e he
  · exact certRowsW_16_77_16_c3_pass e he
  · exact certRowsW_16_77_16_c4_pass e he
  · exact certRowsW_16_77_16_c5_pass e he
  · exact certRowsW_16_77_16_c6_pass e he
  · exact certRowsW_16_77_16_c7_pass e he
  · exact certRowsW_16_77_16_c8_pass e he
  · exact certRowsW_16_77_16_c9_pass e he
  · exact certRowsW_16_11_2_c0_pass e he
  · exact certRowsW_16_11_2_c1_pass e he
  · exact certRowsW_16_11_2_c2_pass e he
  · exact certRowsW_16_11_2_c3_pass e he
  · exact certRowsW_16_11_2_c4_pass e he

def certTableW_16_g9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((11 : ℚ) / 2, certRowsW_16_11_2_c5),
  ((11 : ℚ) / 2, certRowsW_16_11_2_c6),
  ((11 : ℚ) / 2, certRowsW_16_11_2_c7),
  ((8 : ℚ), certRowsW_16_8_1_c0),
  ((8 : ℚ), certRowsW_16_8_1_c1),
  ((8 : ℚ), certRowsW_16_8_1_c2),
  ((8 : ℚ), certRowsW_16_8_1_c3),
  ((8 : ℚ), certRowsW_16_8_1_c4),
  ((8 : ℚ), certRowsW_16_8_1_c5),
  ((8 : ℚ), certRowsW_16_8_1_c6),
  ((8 : ℚ), certRowsW_16_8_1_c7),
  ((8 : ℚ), certRowsW_16_8_1_c8),
  ((8 : ℚ), certRowsW_16_8_1_c9),
  ((8 : ℚ), certRowsW_16_8_1_c10),
  ((8 : ℚ), certRowsW_16_8_1_c11),
  ((8 : ℚ), certRowsW_16_8_1_c12),
  ((8 : ℚ), certRowsW_16_8_1_c13),
  ((8 : ℚ), certRowsW_16_8_1_c14)
]

theorem certTableW_16_g9_pass :
    ∀ p ∈ certTableW_16_g9, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_16_g9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_11_2_c5_pass e he
  · exact certRowsW_16_11_2_c6_pass e he
  · exact certRowsW_16_11_2_c7_pass e he
  · exact certRowsW_16_8_1_c0_pass e he
  · exact certRowsW_16_8_1_c1_pass e he
  · exact certRowsW_16_8_1_c2_pass e he
  · exact certRowsW_16_8_1_c3_pass e he
  · exact certRowsW_16_8_1_c4_pass e he
  · exact certRowsW_16_8_1_c5_pass e he
  · exact certRowsW_16_8_1_c6_pass e he
  · exact certRowsW_16_8_1_c7_pass e he
  · exact certRowsW_16_8_1_c8_pass e he
  · exact certRowsW_16_8_1_c9_pass e he
  · exact certRowsW_16_8_1_c10_pass e he
  · exact certRowsW_16_8_1_c11_pass e he
  · exact certRowsW_16_8_1_c12_pass e he
  · exact certRowsW_16_8_1_c13_pass e he
  · exact certRowsW_16_8_1_c14_pass e he

def certTableW_16 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) :=
  certTableW_16_g0 ++ (certTableW_16_g1 ++ (certTableW_16_g2 ++ (certTableW_16_g3 ++ (certTableW_16_g4 ++ (certTableW_16_g5 ++ (certTableW_16_g6 ++ (certTableW_16_g7 ++ (certTableW_16_g8 ++ (certTableW_16_g9)))))))))

theorem certTableW_16_pass :
    ∀ p ∈ certTableW_16, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  unfold certTableW_16 at hp
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g0_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g1_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g2_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g3_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g4_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g5_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g6_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g7_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_16_g8_pass p hp_g e he
  exact certTableW_16_g9_pass p hp e he

/-! ## Per-Slice Tables (`n = 16`) -/

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 25/16`, `M = 2048`. -/
def tableRppW_16_25_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 986), (16, 2, 1, 622), (16, 3, 0, 1050), (16, 3, 1, 1050),
   (16, 3, 2, 730), (16, 4, 0, 1071), (16, 4, 1, 1071), (16, 4, 2, 1071), (16, 4, 3, 794),
   (16, 5, 0, 1054), (16, 5, 1, 1054), (16, 5, 2, 1054), (16, 5, 3, 1054), (16, 5, 4, 815),
   (16, 6, 0, 1007), (16, 6, 1, 1007), (16, 6, 2, 1007), (16, 6, 3, 1007), (16, 6, 4, 1007),
   (16, 6, 5, 798), (16, 7, 0, 936), (16, 7, 1, 936), (16, 7, 2, 936), (16, 7, 3, 936),
   (16, 7, 4, 936), (16, 7, 5, 936), (16, 7, 6, 751), (16, 8, 0, 847), (16, 8, 1, 847),
   (16, 8, 2, 847), (16, 8, 3, 847), (16, 8, 4, 847), (16, 8, 5, 847), (16, 8, 6, 847),
   (16, 8, 7, 680), (16, 9, 0, 743), (16, 9, 1, 743), (16, 9, 2, 743), (16, 9, 3, 743),
   (16, 9, 4, 743), (16, 9, 5, 743), (16, 9, 6, 743), (16, 9, 7, 743), (16, 9, 8, 591),
   (16, 10, 0, 628), (16, 10, 1, 628), (16, 10, 2, 628), (16, 10, 3, 628), (16, 10, 4, 628),
   (16, 10, 5, 628), (16, 10, 6, 628), (16, 10, 7, 628), (16, 10, 8, 628), (16, 10, 9, 487),
   (16, 11, 0, 505), (16, 11, 1, 505), (16, 11, 2, 505), (16, 11, 3, 505), (16, 11, 4, 505),
   (16, 11, 5, 505), (16, 11, 6, 505), (16, 11, 7, 505), (16, 11, 8, 505), (16, 11, 9, 505),
   (16, 11, 10, 372), (16, 12, 0, 379), (16, 12, 1, 379), (16, 12, 2, 379), (16, 12, 3, 379),
   (16, 12, 4, 379), (16, 12, 5, 379), (16, 12, 6, 379), (16, 12, 7, 379), (16, 12, 8, 379),
   (16, 12, 9, 379), (16, 12, 10, 379), (16, 12, 11, 249), (16, 13, 0, 253), (16, 13, 1, 253),
   (16, 13, 2, 253), (16, 13, 3, 253), (16, 13, 4, 253), (16, 13, 5, 253), (16, 13, 6, 253),
   (16, 13, 7, 253), (16, 13, 8, 253), (16, 13, 9, 253), (16, 13, 10, 253), (16, 13, 11, 209),
   (16, 13, 12, 123), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 77), (16, 14, 10, 77), (16, 14, 11, 65), (16, 14, 12, 42)]

theorem tableRppW_16_25_16_pass :
    ∀ e ∈ tableRppW_16_25_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 13/8`, `M = 2048`. -/
def tableRppW_16_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 986), (16, 2, 1, 622), (16, 3, 0, 1047), (16, 3, 1, 1047),
   (16, 3, 2, 730), (16, 4, 0, 1068), (16, 4, 1, 1068), (16, 4, 2, 1068), (16, 4, 3, 791),
   (16, 5, 0, 1051), (16, 5, 1, 1051), (16, 5, 2, 1051), (16, 5, 3, 1051), (16, 5, 4, 812),
   (16, 6, 0, 1004), (16, 6, 1, 1004), (16, 6, 2, 1004), (16, 6, 3, 1004), (16, 6, 4, 1004),
   (16, 6, 5, 795), (16, 7, 0, 933), (16, 7, 1, 933), (16, 7, 2, 933), (16, 7, 3, 933),
   (16, 7, 4, 933), (16, 7, 5, 933), (16, 7, 6, 748), (16, 8, 0, 844), (16, 8, 1, 844),
   (16, 8, 2, 844), (16, 8, 3, 844), (16, 8, 4, 844), (16, 8, 5, 844), (16, 8, 6, 844),
   (16, 8, 7, 677), (16, 9, 0, 740), (16, 9, 1, 740), (16, 9, 2, 740), (16, 9, 3, 740),
   (16, 9, 4, 740), (16, 9, 5, 740), (16, 9, 6, 740), (16, 9, 7, 740), (16, 9, 8, 588),
   (16, 10, 0, 625), (16, 10, 1, 625), (16, 10, 2, 625), (16, 10, 3, 625), (16, 10, 4, 625),
   (16, 10, 5, 625), (16, 10, 6, 625), (16, 10, 7, 625), (16, 10, 8, 625), (16, 10, 9, 484),
   (16, 11, 0, 503), (16, 11, 1, 503), (16, 11, 2, 503), (16, 11, 3, 503), (16, 11, 4, 503),
   (16, 11, 5, 503), (16, 11, 6, 503), (16, 11, 7, 503), (16, 11, 8, 503), (16, 11, 9, 503),
   (16, 11, 10, 369), (16, 12, 0, 376), (16, 12, 1, 376), (16, 12, 2, 376), (16, 12, 3, 376),
   (16, 12, 4, 376), (16, 12, 5, 376), (16, 12, 6, 376), (16, 12, 7, 376), (16, 12, 8, 376),
   (16, 12, 9, 376), (16, 12, 10, 376), (16, 12, 11, 247), (16, 13, 0, 251), (16, 13, 1, 251),
   (16, 13, 2, 251), (16, 13, 3, 251), (16, 13, 4, 251), (16, 13, 5, 251), (16, 13, 6, 251),
   (16, 13, 7, 251), (16, 13, 8, 251), (16, 13, 9, 251), (16, 13, 10, 251), (16, 13, 11, 207),
   (16, 13, 12, 120), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 77), (16, 14, 10, 77), (16, 14, 11, 64), (16, 14, 12, 40)]

theorem tableRppW_16_13_8_pass :
    ∀ e ∈ tableRppW_16_13_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 27/16`, `M = 2048`. -/
def tableRppW_16_27_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 986), (16, 2, 1, 622), (16, 3, 0, 1045), (16, 3, 1, 1045),
   (16, 3, 2, 730), (16, 4, 0, 1065), (16, 4, 1, 1065), (16, 4, 2, 1065), (16, 4, 3, 789),
   (16, 5, 0, 1048), (16, 5, 1, 1048), (16, 5, 2, 1048), (16, 5, 3, 1048), (16, 5, 4, 809),
   (16, 6, 0, 1001), (16, 6, 1, 1001), (16, 6, 2, 1001), (16, 6, 3, 1001), (16, 6, 4, 1001),
   (16, 6, 5, 792), (16, 7, 0, 930), (16, 7, 1, 930), (16, 7, 2, 930), (16, 7, 3, 930),
   (16, 7, 4, 930), (16, 7, 5, 930), (16, 7, 6, 745), (16, 8, 0, 841), (16, 8, 1, 841),
   (16, 8, 2, 841), (16, 8, 3, 841), (16, 8, 4, 841), (16, 8, 5, 841), (16, 8, 6, 841),
   (16, 8, 7, 674), (16, 9, 0, 737), (16, 9, 1, 737), (16, 9, 2, 737), (16, 9, 3, 737),
   (16, 9, 4, 737), (16, 9, 5, 737), (16, 9, 6, 737), (16, 9, 7, 737), (16, 9, 8, 585),
   (16, 10, 0, 622), (16, 10, 1, 622), (16, 10, 2, 622), (16, 10, 3, 622), (16, 10, 4, 622),
   (16, 10, 5, 622), (16, 10, 6, 622), (16, 10, 7, 622), (16, 10, 8, 622), (16, 10, 9, 481),
   (16, 11, 0, 500), (16, 11, 1, 500), (16, 11, 2, 500), (16, 11, 3, 500), (16, 11, 4, 500),
   (16, 11, 5, 500), (16, 11, 6, 500), (16, 11, 7, 500), (16, 11, 8, 500), (16, 11, 9, 500),
   (16, 11, 10, 366), (16, 12, 0, 374), (16, 12, 1, 374), (16, 12, 2, 374), (16, 12, 3, 374),
   (16, 12, 4, 374), (16, 12, 5, 374), (16, 12, 6, 374), (16, 12, 7, 374), (16, 12, 8, 374),
   (16, 12, 9, 374), (16, 12, 10, 374), (16, 12, 11, 244), (16, 13, 0, 249), (16, 13, 1, 249),
   (16, 13, 2, 249), (16, 13, 3, 249), (16, 13, 4, 249), (16, 13, 5, 249), (16, 13, 6, 249),
   (16, 13, 7, 249), (16, 13, 8, 249), (16, 13, 9, 249), (16, 13, 10, 249), (16, 13, 11, 205),
   (16, 13, 12, 118), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 77), (16, 14, 10, 76), (16, 14, 11, 62), (16, 14, 12, 39)]

theorem tableRppW_16_27_16_pass :
    ∀ e ∈ tableRppW_16_27_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 7/4`, `M = 2048`. -/
def tableRppW_16_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1042), (16, 3, 1, 1042),
   (16, 3, 2, 729), (16, 4, 0, 1063), (16, 4, 1, 1063), (16, 4, 2, 1063), (16, 4, 3, 786),
   (16, 5, 0, 1045), (16, 5, 1, 1045), (16, 5, 2, 1045), (16, 5, 3, 1045), (16, 5, 4, 807),
   (16, 6, 0, 998), (16, 6, 1, 998), (16, 6, 2, 998), (16, 6, 3, 998), (16, 6, 4, 998),
   (16, 6, 5, 789), (16, 7, 0, 927), (16, 7, 1, 927), (16, 7, 2, 927), (16, 7, 3, 927),
   (16, 7, 4, 927), (16, 7, 5, 927), (16, 7, 6, 742), (16, 8, 0, 838), (16, 8, 1, 838),
   (16, 8, 2, 838), (16, 8, 3, 838), (16, 8, 4, 838), (16, 8, 5, 838), (16, 8, 6, 838),
   (16, 8, 7, 671), (16, 9, 0, 734), (16, 9, 1, 734), (16, 9, 2, 734), (16, 9, 3, 734),
   (16, 9, 4, 734), (16, 9, 5, 734), (16, 9, 6, 734), (16, 9, 7, 734), (16, 9, 8, 582),
   (16, 10, 0, 620), (16, 10, 1, 620), (16, 10, 2, 620), (16, 10, 3, 620), (16, 10, 4, 620),
   (16, 10, 5, 620), (16, 10, 6, 620), (16, 10, 7, 620), (16, 10, 8, 620), (16, 10, 9, 478),
   (16, 11, 0, 498), (16, 11, 1, 498), (16, 11, 2, 498), (16, 11, 3, 498), (16, 11, 4, 498),
   (16, 11, 5, 498), (16, 11, 6, 498), (16, 11, 7, 498), (16, 11, 8, 498), (16, 11, 9, 498),
   (16, 11, 10, 364), (16, 12, 0, 372), (16, 12, 1, 372), (16, 12, 2, 372), (16, 12, 3, 372),
   (16, 12, 4, 372), (16, 12, 5, 372), (16, 12, 6, 372), (16, 12, 7, 372), (16, 12, 8, 372),
   (16, 12, 9, 372), (16, 12, 10, 372), (16, 12, 11, 242), (16, 13, 0, 247), (16, 13, 1, 247),
   (16, 13, 2, 247), (16, 13, 3, 247), (16, 13, 4, 247), (16, 13, 5, 247), (16, 13, 6, 247),
   (16, 13, 7, 247), (16, 13, 8, 247), (16, 13, 9, 247), (16, 13, 10, 247), (16, 13, 11, 203),
   (16, 13, 12, 116), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 77), (16, 14, 10, 74), (16, 14, 11, 60), (16, 14, 12, 37)]

theorem tableRppW_16_7_4_pass :
    ∀ e ∈ tableRppW_16_7_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 29/16`, `M = 2048`. -/
def tableRppW_16_29_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1039), (16, 3, 1, 1039),
   (16, 3, 2, 729), (16, 4, 0, 1060), (16, 4, 1, 1060), (16, 4, 2, 1060), (16, 4, 3, 783),
   (16, 5, 0, 1042), (16, 5, 1, 1042), (16, 5, 2, 1042), (16, 5, 3, 1042), (16, 5, 4, 804),
   (16, 6, 0, 995), (16, 6, 1, 995), (16, 6, 2, 995), (16, 6, 3, 995), (16, 6, 4, 995),
   (16, 6, 5, 786), (16, 7, 0, 924), (16, 7, 1, 924), (16, 7, 2, 924), (16, 7, 3, 924),
   (16, 7, 4, 924), (16, 7, 5, 924), (16, 7, 6, 739), (16, 8, 0, 835), (16, 8, 1, 835),
   (16, 8, 2, 835), (16, 8, 3, 835), (16, 8, 4, 835), (16, 8, 5, 835), (16, 8, 6, 835),
   (16, 8, 7, 668), (16, 9, 0, 732), (16, 9, 1, 732), (16, 9, 2, 732), (16, 9, 3, 732),
   (16, 9, 4, 732), (16, 9, 5, 732), (16, 9, 6, 732), (16, 9, 7, 732), (16, 9, 8, 579),
   (16, 10, 0, 617), (16, 10, 1, 617), (16, 10, 2, 617), (16, 10, 3, 617), (16, 10, 4, 617),
   (16, 10, 5, 617), (16, 10, 6, 617), (16, 10, 7, 617), (16, 10, 8, 617), (16, 10, 9, 476),
   (16, 11, 0, 495), (16, 11, 1, 495), (16, 11, 2, 495), (16, 11, 3, 495), (16, 11, 4, 495),
   (16, 11, 5, 495), (16, 11, 6, 495), (16, 11, 7, 495), (16, 11, 8, 495), (16, 11, 9, 495),
   (16, 11, 10, 361), (16, 12, 0, 370), (16, 12, 1, 370), (16, 12, 2, 370), (16, 12, 3, 370),
   (16, 12, 4, 370), (16, 12, 5, 370), (16, 12, 6, 370), (16, 12, 7, 370), (16, 12, 8, 370),
   (16, 12, 9, 370), (16, 12, 10, 370), (16, 12, 11, 239), (16, 13, 0, 246), (16, 13, 1, 246),
   (16, 13, 2, 246), (16, 13, 3, 246), (16, 13, 4, 246), (16, 13, 5, 246), (16, 13, 6, 246),
   (16, 13, 7, 246), (16, 13, 8, 246), (16, 13, 9, 246), (16, 13, 10, 246), (16, 13, 11, 201),
   (16, 13, 12, 114), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 77), (16, 14, 10, 73), (16, 14, 11, 59), (16, 14, 12, 35)]

theorem tableRppW_16_29_16_pass :
    ∀ e ∈ tableRppW_16_29_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 15/8`, `M = 2048`. -/
def tableRppW_16_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1037), (16, 3, 1, 1037),
   (16, 3, 2, 729), (16, 4, 0, 1057), (16, 4, 1, 1057), (16, 4, 2, 1057), (16, 4, 3, 781),
   (16, 5, 0, 1040), (16, 5, 1, 1040), (16, 5, 2, 1040), (16, 5, 3, 1040), (16, 5, 4, 801),
   (16, 6, 0, 992), (16, 6, 1, 992), (16, 6, 2, 992), (16, 6, 3, 992), (16, 6, 4, 992),
   (16, 6, 5, 784), (16, 7, 0, 922), (16, 7, 1, 922), (16, 7, 2, 922), (16, 7, 3, 922),
   (16, 7, 4, 922), (16, 7, 5, 922), (16, 7, 6, 736), (16, 8, 0, 833), (16, 8, 1, 833),
   (16, 8, 2, 833), (16, 8, 3, 833), (16, 8, 4, 833), (16, 8, 5, 833), (16, 8, 6, 833),
   (16, 8, 7, 666), (16, 9, 0, 729), (16, 9, 1, 729), (16, 9, 2, 729), (16, 9, 3, 729),
   (16, 9, 4, 729), (16, 9, 5, 729), (16, 9, 6, 729), (16, 9, 7, 729), (16, 9, 8, 577),
   (16, 10, 0, 615), (16, 10, 1, 615), (16, 10, 2, 615), (16, 10, 3, 615), (16, 10, 4, 615),
   (16, 10, 5, 615), (16, 10, 6, 615), (16, 10, 7, 615), (16, 10, 8, 615), (16, 10, 9, 473),
   (16, 11, 0, 493), (16, 11, 1, 493), (16, 11, 2, 493), (16, 11, 3, 493), (16, 11, 4, 493),
   (16, 11, 5, 493), (16, 11, 6, 493), (16, 11, 7, 493), (16, 11, 8, 493), (16, 11, 9, 493),
   (16, 11, 10, 359), (16, 12, 0, 368), (16, 12, 1, 368), (16, 12, 2, 368), (16, 12, 3, 368),
   (16, 12, 4, 368), (16, 12, 5, 368), (16, 12, 6, 368), (16, 12, 7, 368), (16, 12, 8, 368),
   (16, 12, 9, 368), (16, 12, 10, 368), (16, 12, 11, 237), (16, 13, 0, 244), (16, 13, 1, 244),
   (16, 13, 2, 244), (16, 13, 3, 244), (16, 13, 4, 244), (16, 13, 5, 244), (16, 13, 6, 244),
   (16, 13, 7, 244), (16, 13, 8, 244), (16, 13, 9, 244), (16, 13, 10, 244), (16, 13, 11, 199),
   (16, 13, 12, 112), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 77), (16, 14, 10, 71), (16, 14, 11, 57), (16, 14, 12, 34)]

theorem tableRppW_16_15_8_pass :
    ∀ e ∈ tableRppW_16_15_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 31/16`, `M = 2048`. -/
def tableRppW_16_31_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1034), (16, 3, 1, 1034),
   (16, 3, 2, 729), (16, 4, 0, 1055), (16, 4, 1, 1055), (16, 4, 2, 1055), (16, 4, 3, 778),
   (16, 5, 0, 1037), (16, 5, 1, 1037), (16, 5, 2, 1037), (16, 5, 3, 1037), (16, 5, 4, 799),
   (16, 6, 0, 990), (16, 6, 1, 990), (16, 6, 2, 990), (16, 6, 3, 990), (16, 6, 4, 990),
   (16, 6, 5, 781), (16, 7, 0, 919), (16, 7, 1, 919), (16, 7, 2, 919), (16, 7, 3, 919),
   (16, 7, 4, 919), (16, 7, 5, 919), (16, 7, 6, 734), (16, 8, 0, 830), (16, 8, 1, 830),
   (16, 8, 2, 830), (16, 8, 3, 830), (16, 8, 4, 830), (16, 8, 5, 830), (16, 8, 6, 830),
   (16, 8, 7, 663), (16, 9, 0, 726), (16, 9, 1, 726), (16, 9, 2, 726), (16, 9, 3, 726),
   (16, 9, 4, 726), (16, 9, 5, 726), (16, 9, 6, 726), (16, 9, 7, 726), (16, 9, 8, 574),
   (16, 10, 0, 612), (16, 10, 1, 612), (16, 10, 2, 612), (16, 10, 3, 612), (16, 10, 4, 612),
   (16, 10, 5, 612), (16, 10, 6, 612), (16, 10, 7, 612), (16, 10, 8, 612), (16, 10, 9, 470),
   (16, 11, 0, 491), (16, 11, 1, 491), (16, 11, 2, 491), (16, 11, 3, 491), (16, 11, 4, 491),
   (16, 11, 5, 491), (16, 11, 6, 491), (16, 11, 7, 491), (16, 11, 8, 491), (16, 11, 9, 491),
   (16, 11, 10, 356), (16, 12, 0, 366), (16, 12, 1, 366), (16, 12, 2, 366), (16, 12, 3, 366),
   (16, 12, 4, 366), (16, 12, 5, 366), (16, 12, 6, 366), (16, 12, 7, 366), (16, 12, 8, 366),
   (16, 12, 9, 366), (16, 12, 10, 366), (16, 12, 11, 235), (16, 13, 0, 242), (16, 13, 1, 242),
   (16, 13, 2, 242), (16, 13, 3, 242), (16, 13, 4, 242), (16, 13, 5, 242), (16, 13, 6, 242),
   (16, 13, 7, 242), (16, 13, 8, 242), (16, 13, 9, 242), (16, 13, 10, 242), (16, 13, 11, 197),
   (16, 13, 12, 110), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 77), (16, 14, 10, 70), (16, 14, 11, 56), (16, 14, 12, 32)]

theorem tableRppW_16_31_16_pass :
    ∀ e ∈ tableRppW_16_31_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 33/16`, `M = 2048`. -/
def tableRppW_16_33_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1030), (16, 3, 1, 1030),
   (16, 3, 2, 729), (16, 4, 0, 1050), (16, 4, 1, 1050), (16, 4, 2, 1050), (16, 4, 3, 774),
   (16, 5, 0, 1032), (16, 5, 1, 1032), (16, 5, 2, 1032), (16, 5, 3, 1032), (16, 5, 4, 794),
   (16, 6, 0, 984), (16, 6, 1, 984), (16, 6, 2, 984), (16, 6, 3, 984), (16, 6, 4, 984),
   (16, 6, 5, 776), (16, 7, 0, 914), (16, 7, 1, 914), (16, 7, 2, 914), (16, 7, 3, 914),
   (16, 7, 4, 914), (16, 7, 5, 914), (16, 7, 6, 728), (16, 8, 0, 825), (16, 8, 1, 825),
   (16, 8, 2, 825), (16, 8, 3, 825), (16, 8, 4, 825), (16, 8, 5, 825), (16, 8, 6, 825),
   (16, 8, 7, 658), (16, 9, 0, 722), (16, 9, 1, 722), (16, 9, 2, 722), (16, 9, 3, 722),
   (16, 9, 4, 722), (16, 9, 5, 722), (16, 9, 6, 722), (16, 9, 7, 722), (16, 9, 8, 569),
   (16, 10, 0, 608), (16, 10, 1, 608), (16, 10, 2, 608), (16, 10, 3, 608), (16, 10, 4, 608),
   (16, 10, 5, 608), (16, 10, 6, 608), (16, 10, 7, 608), (16, 10, 8, 608), (16, 10, 9, 466),
   (16, 11, 0, 486), (16, 11, 1, 486), (16, 11, 2, 486), (16, 11, 3, 486), (16, 11, 4, 486),
   (16, 11, 5, 486), (16, 11, 6, 486), (16, 11, 7, 486), (16, 11, 8, 486), (16, 11, 9, 486),
   (16, 11, 10, 352), (16, 12, 0, 362), (16, 12, 1, 362), (16, 12, 2, 362), (16, 12, 3, 362),
   (16, 12, 4, 362), (16, 12, 5, 362), (16, 12, 6, 362), (16, 12, 7, 362), (16, 12, 8, 362),
   (16, 12, 9, 362), (16, 12, 10, 362), (16, 12, 11, 230), (16, 13, 0, 239), (16, 13, 1, 239),
   (16, 13, 2, 239), (16, 13, 3, 239), (16, 13, 4, 239), (16, 13, 5, 239), (16, 13, 6, 239),
   (16, 13, 7, 239), (16, 13, 8, 239), (16, 13, 9, 239), (16, 13, 10, 239), (16, 13, 11, 194),
   (16, 13, 12, 106), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 77), (16, 14, 10, 67), (16, 14, 11, 53), (16, 14, 12, 29)]

theorem tableRppW_16_33_16_pass :
    ∀ e ∈ tableRppW_16_33_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 35/16`, `M = 2048`. -/
def tableRppW_16_35_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1026), (16, 3, 1, 1026),
   (16, 3, 2, 729), (16, 4, 0, 1045), (16, 4, 1, 1045), (16, 4, 2, 1045), (16, 4, 3, 770),
   (16, 5, 0, 1027), (16, 5, 1, 1027), (16, 5, 2, 1027), (16, 5, 3, 1027), (16, 5, 4, 789),
   (16, 6, 0, 979), (16, 6, 1, 979), (16, 6, 2, 979), (16, 6, 3, 979), (16, 6, 4, 979),
   (16, 6, 5, 771), (16, 7, 0, 909), (16, 7, 1, 909), (16, 7, 2, 909), (16, 7, 3, 909),
   (16, 7, 4, 909), (16, 7, 5, 909), (16, 7, 6, 723), (16, 8, 0, 820), (16, 8, 1, 820),
   (16, 8, 2, 820), (16, 8, 3, 820), (16, 8, 4, 820), (16, 8, 5, 820), (16, 8, 6, 820),
   (16, 8, 7, 653), (16, 9, 0, 717), (16, 9, 1, 717), (16, 9, 2, 717), (16, 9, 3, 717),
   (16, 9, 4, 717), (16, 9, 5, 717), (16, 9, 6, 717), (16, 9, 7, 717), (16, 9, 8, 564),
   (16, 10, 0, 603), (16, 10, 1, 603), (16, 10, 2, 603), (16, 10, 3, 603), (16, 10, 4, 603),
   (16, 10, 5, 603), (16, 10, 6, 603), (16, 10, 7, 603), (16, 10, 8, 603), (16, 10, 9, 461),
   (16, 11, 0, 482), (16, 11, 1, 482), (16, 11, 2, 482), (16, 11, 3, 482), (16, 11, 4, 482),
   (16, 11, 5, 482), (16, 11, 6, 482), (16, 11, 7, 482), (16, 11, 8, 482), (16, 11, 9, 482),
   (16, 11, 10, 347), (16, 12, 0, 358), (16, 12, 1, 358), (16, 12, 2, 358), (16, 12, 3, 358),
   (16, 12, 4, 358), (16, 12, 5, 358), (16, 12, 6, 358), (16, 12, 7, 358), (16, 12, 8, 358),
   (16, 12, 9, 358), (16, 12, 10, 358), (16, 12, 11, 226), (16, 13, 0, 236), (16, 13, 1, 236),
   (16, 13, 2, 236), (16, 13, 3, 236), (16, 13, 4, 236), (16, 13, 5, 236), (16, 13, 6, 236),
   (16, 13, 7, 236), (16, 13, 8, 236), (16, 13, 9, 236), (16, 13, 10, 236), (16, 13, 11, 191),
   (16, 13, 12, 102), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 75), (16, 14, 10, 65), (16, 14, 11, 50), (16, 14, 12, 27)]

theorem tableRppW_16_35_16_pass :
    ∀ e ∈ tableRppW_16_35_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 19/8`, `M = 2048`. -/
def tableRppW_16_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1023), (16, 3, 1, 1023),
   (16, 3, 2, 729), (16, 4, 0, 1038), (16, 4, 1, 1038), (16, 4, 2, 1038), (16, 4, 3, 767),
   (16, 5, 0, 1020), (16, 5, 1, 1020), (16, 5, 2, 1020), (16, 5, 3, 1020), (16, 5, 4, 782),
   (16, 6, 0, 972), (16, 6, 1, 972), (16, 6, 2, 972), (16, 6, 3, 972), (16, 6, 4, 972),
   (16, 6, 5, 764), (16, 7, 0, 902), (16, 7, 1, 902), (16, 7, 2, 902), (16, 7, 3, 902),
   (16, 7, 4, 902), (16, 7, 5, 902), (16, 7, 6, 716), (16, 8, 0, 813), (16, 8, 1, 813),
   (16, 8, 2, 813), (16, 8, 3, 813), (16, 8, 4, 813), (16, 8, 5, 813), (16, 8, 6, 813),
   (16, 8, 7, 646), (16, 9, 0, 710), (16, 9, 1, 710), (16, 9, 2, 710), (16, 9, 3, 710),
   (16, 9, 4, 710), (16, 9, 5, 710), (16, 9, 6, 710), (16, 9, 7, 710), (16, 9, 8, 557),
   (16, 10, 0, 597), (16, 10, 1, 597), (16, 10, 2, 597), (16, 10, 3, 597), (16, 10, 4, 597),
   (16, 10, 5, 597), (16, 10, 6, 597), (16, 10, 7, 597), (16, 10, 8, 597), (16, 10, 9, 454),
   (16, 11, 0, 477), (16, 11, 1, 477), (16, 11, 2, 477), (16, 11, 3, 477), (16, 11, 4, 477),
   (16, 11, 5, 477), (16, 11, 6, 477), (16, 11, 7, 477), (16, 11, 8, 477), (16, 11, 9, 477),
   (16, 11, 10, 341), (16, 12, 0, 354), (16, 12, 1, 354), (16, 12, 2, 354), (16, 12, 3, 354),
   (16, 12, 4, 354), (16, 12, 5, 354), (16, 12, 6, 354), (16, 12, 7, 354), (16, 12, 8, 354),
   (16, 12, 9, 354), (16, 12, 10, 354), (16, 12, 11, 221), (16, 13, 0, 232), (16, 13, 1, 232),
   (16, 13, 2, 232), (16, 13, 3, 232), (16, 13, 4, 232), (16, 13, 5, 232), (16, 13, 6, 232),
   (16, 13, 7, 232), (16, 13, 8, 232), (16, 13, 9, 232), (16, 13, 10, 232), (16, 13, 11, 187),
   (16, 13, 12, 98), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 77),
   (16, 14, 9, 71), (16, 14, 10, 62), (16, 14, 11, 47), (16, 14, 12, 23)]

theorem tableRppW_16_19_8_pass :
    ∀ e ∈ tableRppW_16_19_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 41/16`, `M = 2048`. -/
def tableRppW_16_41_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1021), (16, 3, 1, 1021),
   (16, 3, 2, 729), (16, 4, 0, 1031), (16, 4, 1, 1031), (16, 4, 2, 1031), (16, 4, 3, 765),
   (16, 5, 0, 1013), (16, 5, 1, 1013), (16, 5, 2, 1013), (16, 5, 3, 1013), (16, 5, 4, 775),
   (16, 6, 0, 966), (16, 6, 1, 966), (16, 6, 2, 966), (16, 6, 3, 966), (16, 6, 4, 966),
   (16, 6, 5, 757), (16, 7, 0, 895), (16, 7, 1, 895), (16, 7, 2, 895), (16, 7, 3, 895),
   (16, 7, 4, 895), (16, 7, 5, 895), (16, 7, 6, 710), (16, 8, 0, 807), (16, 8, 1, 807),
   (16, 8, 2, 807), (16, 8, 3, 807), (16, 8, 4, 807), (16, 8, 5, 807), (16, 8, 6, 807),
   (16, 8, 7, 639), (16, 9, 0, 704), (16, 9, 1, 704), (16, 9, 2, 704), (16, 9, 3, 704),
   (16, 9, 4, 704), (16, 9, 5, 704), (16, 9, 6, 704), (16, 9, 7, 704), (16, 9, 8, 551),
   (16, 10, 0, 592), (16, 10, 1, 592), (16, 10, 2, 592), (16, 10, 3, 592), (16, 10, 4, 592),
   (16, 10, 5, 592), (16, 10, 6, 592), (16, 10, 7, 592), (16, 10, 8, 592), (16, 10, 9, 448),
   (16, 11, 0, 472), (16, 11, 1, 472), (16, 11, 2, 472), (16, 11, 3, 472), (16, 11, 4, 472),
   (16, 11, 5, 472), (16, 11, 6, 472), (16, 11, 7, 472), (16, 11, 8, 472), (16, 11, 9, 472),
   (16, 11, 10, 336), (16, 12, 0, 349), (16, 12, 1, 349), (16, 12, 2, 349), (16, 12, 3, 349),
   (16, 12, 4, 349), (16, 12, 5, 349), (16, 12, 6, 349), (16, 12, 7, 349), (16, 12, 8, 349),
   (16, 12, 9, 349), (16, 12, 10, 349), (16, 12, 11, 216), (16, 13, 0, 229), (16, 13, 1, 229),
   (16, 13, 2, 229), (16, 13, 3, 229), (16, 13, 4, 229), (16, 13, 5, 229), (16, 13, 6, 229),
   (16, 13, 7, 229), (16, 13, 8, 229), (16, 13, 9, 229), (16, 13, 10, 229), (16, 13, 11, 183),
   (16, 13, 12, 93), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 76),
   (16, 14, 9, 69), (16, 14, 10, 59), (16, 14, 11, 44), (16, 14, 12, 20)]

theorem tableRppW_16_41_16_pass :
    ∀ e ∈ tableRppW_16_41_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 43/16`, `M = 2048`. -/
def tableRppW_16_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1020), (16, 3, 1, 1020),
   (16, 3, 2, 729), (16, 4, 0, 1027), (16, 4, 1, 1027), (16, 4, 2, 1027), (16, 4, 3, 764),
   (16, 5, 0, 1009), (16, 5, 1, 1009), (16, 5, 2, 1009), (16, 5, 3, 1009), (16, 5, 4, 771),
   (16, 6, 0, 961), (16, 6, 1, 961), (16, 6, 2, 961), (16, 6, 3, 961), (16, 6, 4, 961),
   (16, 6, 5, 753), (16, 7, 0, 891), (16, 7, 1, 891), (16, 7, 2, 891), (16, 7, 3, 891),
   (16, 7, 4, 891), (16, 7, 5, 891), (16, 7, 6, 705), (16, 8, 0, 803), (16, 8, 1, 803),
   (16, 8, 2, 803), (16, 8, 3, 803), (16, 8, 4, 803), (16, 8, 5, 803), (16, 8, 6, 803),
   (16, 8, 7, 635), (16, 9, 0, 701), (16, 9, 1, 701), (16, 9, 2, 701), (16, 9, 3, 701),
   (16, 9, 4, 701), (16, 9, 5, 701), (16, 9, 6, 701), (16, 9, 7, 701), (16, 9, 8, 547),
   (16, 10, 0, 588), (16, 10, 1, 588), (16, 10, 2, 588), (16, 10, 3, 588), (16, 10, 4, 588),
   (16, 10, 5, 588), (16, 10, 6, 588), (16, 10, 7, 588), (16, 10, 8, 588), (16, 10, 9, 445),
   (16, 11, 0, 469), (16, 11, 1, 469), (16, 11, 2, 469), (16, 11, 3, 469), (16, 11, 4, 469),
   (16, 11, 5, 469), (16, 11, 6, 469), (16, 11, 7, 469), (16, 11, 8, 469), (16, 11, 9, 469),
   (16, 11, 10, 332), (16, 12, 0, 346), (16, 12, 1, 346), (16, 12, 2, 346), (16, 12, 3, 346),
   (16, 12, 4, 346), (16, 12, 5, 346), (16, 12, 6, 346), (16, 12, 7, 346), (16, 12, 8, 346),
   (16, 12, 9, 346), (16, 12, 10, 346), (16, 12, 11, 213), (16, 13, 0, 226), (16, 13, 1, 226),
   (16, 13, 2, 226), (16, 13, 3, 226), (16, 13, 4, 226), (16, 13, 5, 226), (16, 13, 6, 226),
   (16, 13, 7, 226), (16, 13, 8, 226), (16, 13, 9, 226), (16, 13, 10, 226), (16, 13, 11, 180),
   (16, 13, 12, 90), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 74),
   (16, 14, 9, 67), (16, 14, 10, 57), (16, 14, 11, 42), (16, 14, 12, 18)]

theorem tableRppW_16_43_16_pass :
    ∀ e ∈ tableRppW_16_43_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 45/16`, `M = 2048`. -/
def tableRppW_16_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1020), (16, 3, 1, 1020),
   (16, 3, 2, 729), (16, 4, 0, 1023), (16, 4, 1, 1023), (16, 4, 2, 1023), (16, 4, 3, 764),
   (16, 5, 0, 1005), (16, 5, 1, 1005), (16, 5, 2, 1005), (16, 5, 3, 1005), (16, 5, 4, 767),
   (16, 6, 0, 957), (16, 6, 1, 957), (16, 6, 2, 957), (16, 6, 3, 957), (16, 6, 4, 957),
   (16, 6, 5, 749), (16, 7, 0, 887), (16, 7, 1, 887), (16, 7, 2, 887), (16, 7, 3, 887),
   (16, 7, 4, 887), (16, 7, 5, 887), (16, 7, 6, 701), (16, 8, 0, 799), (16, 8, 1, 799),
   (16, 8, 2, 799), (16, 8, 3, 799), (16, 8, 4, 799), (16, 8, 5, 799), (16, 8, 6, 799),
   (16, 8, 7, 631), (16, 9, 0, 697), (16, 9, 1, 697), (16, 9, 2, 697), (16, 9, 3, 697),
   (16, 9, 4, 697), (16, 9, 5, 697), (16, 9, 6, 697), (16, 9, 7, 697), (16, 9, 8, 543),
   (16, 10, 0, 585), (16, 10, 1, 585), (16, 10, 2, 585), (16, 10, 3, 585), (16, 10, 4, 585),
   (16, 10, 5, 585), (16, 10, 6, 585), (16, 10, 7, 585), (16, 10, 8, 585), (16, 10, 9, 441),
   (16, 11, 0, 466), (16, 11, 1, 466), (16, 11, 2, 466), (16, 11, 3, 466), (16, 11, 4, 466),
   (16, 11, 5, 466), (16, 11, 6, 466), (16, 11, 7, 466), (16, 11, 8, 466), (16, 11, 9, 466),
   (16, 11, 10, 329), (16, 12, 0, 344), (16, 12, 1, 344), (16, 12, 2, 344), (16, 12, 3, 344),
   (16, 12, 4, 344), (16, 12, 5, 344), (16, 12, 6, 344), (16, 12, 7, 344), (16, 12, 8, 344),
   (16, 12, 9, 344), (16, 12, 10, 344), (16, 12, 11, 210), (16, 13, 0, 224), (16, 13, 1, 224),
   (16, 13, 2, 224), (16, 13, 3, 224), (16, 13, 4, 224), (16, 13, 5, 224), (16, 13, 6, 224),
   (16, 13, 7, 224), (16, 13, 8, 224), (16, 13, 9, 224), (16, 13, 10, 224), (16, 13, 11, 178),
   (16, 13, 12, 88), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 72),
   (16, 14, 9, 65), (16, 14, 10, 55), (16, 14, 11, 40), (16, 14, 12, 16)]

theorem tableRppW_16_45_16_pass :
    ∀ e ∈ tableRppW_16_45_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 23/8`, `M = 2048`. -/
def tableRppW_16_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1021), (16, 4, 1, 1021), (16, 4, 2, 1021), (16, 4, 3, 763),
   (16, 5, 0, 1003), (16, 5, 1, 1003), (16, 5, 2, 1003), (16, 5, 3, 1003), (16, 5, 4, 765),
   (16, 6, 0, 955), (16, 6, 1, 955), (16, 6, 2, 955), (16, 6, 3, 955), (16, 6, 4, 955),
   (16, 6, 5, 747), (16, 7, 0, 885), (16, 7, 1, 885), (16, 7, 2, 885), (16, 7, 3, 885),
   (16, 7, 4, 885), (16, 7, 5, 885), (16, 7, 6, 699), (16, 8, 0, 797), (16, 8, 1, 797),
   (16, 8, 2, 797), (16, 8, 3, 797), (16, 8, 4, 797), (16, 8, 5, 797), (16, 8, 6, 797),
   (16, 8, 7, 629), (16, 9, 0, 695), (16, 9, 1, 695), (16, 9, 2, 695), (16, 9, 3, 695),
   (16, 9, 4, 695), (16, 9, 5, 695), (16, 9, 6, 695), (16, 9, 7, 695), (16, 9, 8, 541),
   (16, 10, 0, 583), (16, 10, 1, 583), (16, 10, 2, 583), (16, 10, 3, 583), (16, 10, 4, 583),
   (16, 10, 5, 583), (16, 10, 6, 583), (16, 10, 7, 583), (16, 10, 8, 583), (16, 10, 9, 439),
   (16, 11, 0, 464), (16, 11, 1, 464), (16, 11, 2, 464), (16, 11, 3, 464), (16, 11, 4, 464),
   (16, 11, 5, 464), (16, 11, 6, 464), (16, 11, 7, 464), (16, 11, 8, 464), (16, 11, 9, 464),
   (16, 11, 10, 327), (16, 12, 0, 343), (16, 12, 1, 343), (16, 12, 2, 343), (16, 12, 3, 343),
   (16, 12, 4, 343), (16, 12, 5, 343), (16, 12, 6, 343), (16, 12, 7, 343), (16, 12, 8, 343),
   (16, 12, 9, 343), (16, 12, 10, 343), (16, 12, 11, 208), (16, 13, 0, 223), (16, 13, 1, 223),
   (16, 13, 2, 223), (16, 13, 3, 223), (16, 13, 4, 223), (16, 13, 5, 223), (16, 13, 6, 223),
   (16, 13, 7, 223), (16, 13, 8, 223), (16, 13, 9, 223), (16, 13, 10, 223), (16, 13, 11, 177),
   (16, 13, 12, 87), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 77), (16, 14, 8, 72),
   (16, 14, 9, 64), (16, 14, 10, 54), (16, 14, 11, 39), (16, 14, 12, 15)]

theorem tableRppW_16_23_8_pass :
    ∀ e ∈ tableRppW_16_23_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 47/16`, `M = 2048`. -/
def tableRppW_16_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1020), (16, 4, 1, 1020), (16, 4, 2, 1020), (16, 4, 3, 763),
   (16, 5, 0, 1001), (16, 5, 1, 1001), (16, 5, 2, 1001), (16, 5, 3, 1001), (16, 5, 4, 764),
   (16, 6, 0, 953), (16, 6, 1, 953), (16, 6, 2, 953), (16, 6, 3, 953), (16, 6, 4, 953),
   (16, 6, 5, 745), (16, 7, 0, 883), (16, 7, 1, 883), (16, 7, 2, 883), (16, 7, 3, 883),
   (16, 7, 4, 883), (16, 7, 5, 883), (16, 7, 6, 697), (16, 8, 0, 795), (16, 8, 1, 795),
   (16, 8, 2, 795), (16, 8, 3, 795), (16, 8, 4, 795), (16, 8, 5, 795), (16, 8, 6, 795),
   (16, 8, 7, 627), (16, 9, 0, 694), (16, 9, 1, 694), (16, 9, 2, 694), (16, 9, 3, 694),
   (16, 9, 4, 694), (16, 9, 5, 694), (16, 9, 6, 694), (16, 9, 7, 694), (16, 9, 8, 539),
   (16, 10, 0, 582), (16, 10, 1, 582), (16, 10, 2, 582), (16, 10, 3, 582), (16, 10, 4, 582),
   (16, 10, 5, 582), (16, 10, 6, 582), (16, 10, 7, 582), (16, 10, 8, 582), (16, 10, 9, 438),
   (16, 11, 0, 463), (16, 11, 1, 463), (16, 11, 2, 463), (16, 11, 3, 463), (16, 11, 4, 463),
   (16, 11, 5, 463), (16, 11, 6, 463), (16, 11, 7, 463), (16, 11, 8, 463), (16, 11, 9, 463),
   (16, 11, 10, 326), (16, 12, 0, 341), (16, 12, 1, 341), (16, 12, 2, 341), (16, 12, 3, 341),
   (16, 12, 4, 341), (16, 12, 5, 341), (16, 12, 6, 341), (16, 12, 7, 341), (16, 12, 8, 341),
   (16, 12, 9, 341), (16, 12, 10, 341), (16, 12, 11, 207), (16, 13, 0, 222), (16, 13, 1, 222),
   (16, 13, 2, 222), (16, 13, 3, 222), (16, 13, 4, 222), (16, 13, 5, 222), (16, 13, 6, 222),
   (16, 13, 7, 222), (16, 13, 8, 222), (16, 13, 9, 222), (16, 13, 10, 222), (16, 13, 11, 176),
   (16, 13, 12, 85), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 76), (16, 14, 8, 71),
   (16, 14, 9, 64), (16, 14, 10, 54), (16, 14, 11, 39), (16, 14, 12, 14)]

theorem tableRppW_16_47_16_pass :
    ∀ e ∈ tableRppW_16_47_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 3/1`, `M = 2048`. -/
def tableRppW_16_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1018), (16, 4, 1, 1018), (16, 4, 2, 1018), (16, 4, 3, 763),
   (16, 5, 0, 999), (16, 5, 1, 999), (16, 5, 2, 999), (16, 5, 3, 999), (16, 5, 4, 762),
   (16, 6, 0, 951), (16, 6, 1, 951), (16, 6, 2, 951), (16, 6, 3, 951), (16, 6, 4, 951),
   (16, 6, 5, 743), (16, 7, 0, 881), (16, 7, 1, 881), (16, 7, 2, 881), (16, 7, 3, 881),
   (16, 7, 4, 881), (16, 7, 5, 881), (16, 7, 6, 695), (16, 8, 0, 794), (16, 8, 1, 794),
   (16, 8, 2, 794), (16, 8, 3, 794), (16, 8, 4, 794), (16, 8, 5, 794), (16, 8, 6, 794),
   (16, 8, 7, 625), (16, 9, 0, 692), (16, 9, 1, 692), (16, 9, 2, 692), (16, 9, 3, 692),
   (16, 9, 4, 692), (16, 9, 5, 692), (16, 9, 6, 692), (16, 9, 7, 692), (16, 9, 8, 538),
   (16, 10, 0, 580), (16, 10, 1, 580), (16, 10, 2, 580), (16, 10, 3, 580), (16, 10, 4, 580),
   (16, 10, 5, 580), (16, 10, 6, 580), (16, 10, 7, 580), (16, 10, 8, 580), (16, 10, 9, 436),
   (16, 11, 0, 461), (16, 11, 1, 461), (16, 11, 2, 461), (16, 11, 3, 461), (16, 11, 4, 461),
   (16, 11, 5, 461), (16, 11, 6, 461), (16, 11, 7, 461), (16, 11, 8, 461), (16, 11, 9, 461),
   (16, 11, 10, 324), (16, 12, 0, 340), (16, 12, 1, 340), (16, 12, 2, 340), (16, 12, 3, 340),
   (16, 12, 4, 340), (16, 12, 5, 340), (16, 12, 6, 340), (16, 12, 7, 340), (16, 12, 8, 340),
   (16, 12, 9, 340), (16, 12, 10, 340), (16, 12, 11, 205), (16, 13, 0, 222), (16, 13, 1, 222),
   (16, 13, 2, 222), (16, 13, 3, 222), (16, 13, 4, 222), (16, 13, 5, 222), (16, 13, 6, 222),
   (16, 13, 7, 222), (16, 13, 8, 222), (16, 13, 9, 222), (16, 13, 10, 222), (16, 13, 11, 175),
   (16, 13, 12, 84), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 76), (16, 14, 8, 70),
   (16, 14, 9, 63), (16, 14, 10, 53), (16, 14, 11, 38), (16, 14, 12, 13)]

theorem tableRppW_16_3_1_pass :
    ∀ e ∈ tableRppW_16_3_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 49/16`, `M = 2048`. -/
def tableRppW_16_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1017), (16, 4, 1, 1017), (16, 4, 2, 1017), (16, 4, 3, 763),
   (16, 5, 0, 997), (16, 5, 1, 997), (16, 5, 2, 997), (16, 5, 3, 997), (16, 5, 4, 761),
   (16, 6, 0, 949), (16, 6, 1, 949), (16, 6, 2, 949), (16, 6, 3, 949), (16, 6, 4, 949),
   (16, 6, 5, 741), (16, 7, 0, 880), (16, 7, 1, 880), (16, 7, 2, 880), (16, 7, 3, 880),
   (16, 7, 4, 880), (16, 7, 5, 880), (16, 7, 6, 693), (16, 8, 0, 792), (16, 8, 1, 792),
   (16, 8, 2, 792), (16, 8, 3, 792), (16, 8, 4, 792), (16, 8, 5, 792), (16, 8, 6, 792),
   (16, 8, 7, 624), (16, 9, 0, 690), (16, 9, 1, 690), (16, 9, 2, 690), (16, 9, 3, 690),
   (16, 9, 4, 690), (16, 9, 5, 690), (16, 9, 6, 690), (16, 9, 7, 690), (16, 9, 8, 536),
   (16, 10, 0, 579), (16, 10, 1, 579), (16, 10, 2, 579), (16, 10, 3, 579), (16, 10, 4, 579),
   (16, 10, 5, 579), (16, 10, 6, 579), (16, 10, 7, 579), (16, 10, 8, 579), (16, 10, 9, 434),
   (16, 11, 0, 460), (16, 11, 1, 460), (16, 11, 2, 460), (16, 11, 3, 460), (16, 11, 4, 460),
   (16, 11, 5, 460), (16, 11, 6, 460), (16, 11, 7, 460), (16, 11, 8, 460), (16, 11, 9, 460),
   (16, 11, 10, 323), (16, 12, 0, 339), (16, 12, 1, 339), (16, 12, 2, 339), (16, 12, 3, 339),
   (16, 12, 4, 339), (16, 12, 5, 339), (16, 12, 6, 339), (16, 12, 7, 339), (16, 12, 8, 339),
   (16, 12, 9, 339), (16, 12, 10, 339), (16, 12, 11, 204), (16, 13, 0, 221), (16, 13, 1, 221),
   (16, 13, 2, 221), (16, 13, 3, 221), (16, 13, 4, 221), (16, 13, 5, 221), (16, 13, 6, 221),
   (16, 13, 7, 221), (16, 13, 8, 221), (16, 13, 9, 221), (16, 13, 10, 221), (16, 13, 11, 174),
   (16, 13, 12, 83), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 75), (16, 14, 8, 69),
   (16, 14, 9, 62), (16, 14, 10, 52), (16, 14, 11, 37), (16, 14, 12, 13)]

theorem tableRppW_16_49_16_pass :
    ∀ e ∈ tableRppW_16_49_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 25/8`, `M = 2048`. -/
def tableRppW_16_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1016), (16, 4, 1, 1016), (16, 4, 2, 1016), (16, 4, 3, 763),
   (16, 5, 0, 995), (16, 5, 1, 995), (16, 5, 2, 995), (16, 5, 3, 995), (16, 5, 4, 760),
   (16, 6, 0, 948), (16, 6, 1, 948), (16, 6, 2, 948), (16, 6, 3, 948), (16, 6, 4, 948),
   (16, 6, 5, 739), (16, 7, 0, 878), (16, 7, 1, 878), (16, 7, 2, 878), (16, 7, 3, 878),
   (16, 7, 4, 878), (16, 7, 5, 878), (16, 7, 6, 692), (16, 8, 0, 790), (16, 8, 1, 790),
   (16, 8, 2, 790), (16, 8, 3, 790), (16, 8, 4, 790), (16, 8, 5, 790), (16, 8, 6, 790),
   (16, 8, 7, 622), (16, 9, 0, 689), (16, 9, 1, 689), (16, 9, 2, 689), (16, 9, 3, 689),
   (16, 9, 4, 689), (16, 9, 5, 689), (16, 9, 6, 689), (16, 9, 7, 689), (16, 9, 8, 534),
   (16, 10, 0, 577), (16, 10, 1, 577), (16, 10, 2, 577), (16, 10, 3, 577), (16, 10, 4, 577),
   (16, 10, 5, 577), (16, 10, 6, 577), (16, 10, 7, 577), (16, 10, 8, 577), (16, 10, 9, 433),
   (16, 11, 0, 459), (16, 11, 1, 459), (16, 11, 2, 459), (16, 11, 3, 459), (16, 11, 4, 459),
   (16, 11, 5, 459), (16, 11, 6, 459), (16, 11, 7, 459), (16, 11, 8, 459), (16, 11, 9, 459),
   (16, 11, 10, 321), (16, 12, 0, 338), (16, 12, 1, 338), (16, 12, 2, 338), (16, 12, 3, 338),
   (16, 12, 4, 338), (16, 12, 5, 338), (16, 12, 6, 338), (16, 12, 7, 338), (16, 12, 8, 338),
   (16, 12, 9, 338), (16, 12, 10, 338), (16, 12, 11, 203), (16, 13, 0, 220), (16, 13, 1, 220),
   (16, 13, 2, 220), (16, 13, 3, 220), (16, 13, 4, 220), (16, 13, 5, 220), (16, 13, 6, 220),
   (16, 13, 7, 220), (16, 13, 8, 220), (16, 13, 9, 220), (16, 13, 10, 220), (16, 13, 11, 173),
   (16, 13, 12, 82), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 74), (16, 14, 8, 69),
   (16, 14, 9, 61), (16, 14, 10, 51), (16, 14, 11, 36), (16, 14, 12, 12)]

theorem tableRppW_16_25_8_pass :
    ∀ e ∈ tableRppW_16_25_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 13/4`, `M = 2048`. -/
def tableRppW_16_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1015), (16, 4, 1, 1015), (16, 4, 2, 1015), (16, 4, 3, 763),
   (16, 5, 0, 991), (16, 5, 1, 991), (16, 5, 2, 991), (16, 5, 3, 991), (16, 5, 4, 759),
   (16, 6, 0, 944), (16, 6, 1, 944), (16, 6, 2, 944), (16, 6, 3, 944), (16, 6, 4, 944),
   (16, 6, 5, 735), (16, 7, 0, 874), (16, 7, 1, 874), (16, 7, 2, 874), (16, 7, 3, 874),
   (16, 7, 4, 874), (16, 7, 5, 874), (16, 7, 6, 688), (16, 8, 0, 787), (16, 8, 1, 787),
   (16, 8, 2, 787), (16, 8, 3, 787), (16, 8, 4, 787), (16, 8, 5, 787), (16, 8, 6, 787),
   (16, 8, 7, 618), (16, 9, 0, 686), (16, 9, 1, 686), (16, 9, 2, 686), (16, 9, 3, 686),
   (16, 9, 4, 686), (16, 9, 5, 686), (16, 9, 6, 686), (16, 9, 7, 686), (16, 9, 8, 531),
   (16, 10, 0, 574), (16, 10, 1, 574), (16, 10, 2, 574), (16, 10, 3, 574), (16, 10, 4, 574),
   (16, 10, 5, 574), (16, 10, 6, 574), (16, 10, 7, 574), (16, 10, 8, 574), (16, 10, 9, 430),
   (16, 11, 0, 456), (16, 11, 1, 456), (16, 11, 2, 456), (16, 11, 3, 456), (16, 11, 4, 456),
   (16, 11, 5, 456), (16, 11, 6, 456), (16, 11, 7, 456), (16, 11, 8, 456), (16, 11, 9, 456),
   (16, 11, 10, 318), (16, 12, 0, 336), (16, 12, 1, 336), (16, 12, 2, 336), (16, 12, 3, 336),
   (16, 12, 4, 336), (16, 12, 5, 336), (16, 12, 6, 336), (16, 12, 7, 336), (16, 12, 8, 336),
   (16, 12, 9, 336), (16, 12, 10, 336), (16, 12, 11, 200), (16, 13, 0, 218), (16, 13, 1, 218),
   (16, 13, 2, 218), (16, 13, 3, 218), (16, 13, 4, 218), (16, 13, 5, 218), (16, 13, 6, 218),
   (16, 13, 7, 218), (16, 13, 8, 218), (16, 13, 9, 218), (16, 13, 10, 218), (16, 13, 11, 171),
   (16, 13, 12, 80), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 77), (16, 14, 7, 73), (16, 14, 8, 67),
   (16, 14, 9, 60), (16, 14, 10, 50), (16, 14, 11, 35), (16, 14, 12, 10)]

theorem tableRppW_16_13_4_pass :
    ∀ e ∈ tableRppW_16_13_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 7/2`, `M = 2048`. -/
def tableRppW_16_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1013), (16, 4, 1, 1013), (16, 4, 2, 1013), (16, 4, 3, 763),
   (16, 5, 0, 984), (16, 5, 1, 984), (16, 5, 2, 984), (16, 5, 3, 984), (16, 5, 4, 757),
   (16, 6, 0, 937), (16, 6, 1, 937), (16, 6, 2, 937), (16, 6, 3, 937), (16, 6, 4, 937),
   (16, 6, 5, 728), (16, 7, 0, 868), (16, 7, 1, 868), (16, 7, 2, 868), (16, 7, 3, 868),
   (16, 7, 4, 868), (16, 7, 5, 868), (16, 7, 6, 681), (16, 8, 0, 781), (16, 8, 1, 781),
   (16, 8, 2, 781), (16, 8, 3, 781), (16, 8, 4, 781), (16, 8, 5, 781), (16, 8, 6, 781),
   (16, 8, 7, 612), (16, 9, 0, 680), (16, 9, 1, 680), (16, 9, 2, 680), (16, 9, 3, 680),
   (16, 9, 4, 680), (16, 9, 5, 680), (16, 9, 6, 680), (16, 9, 7, 680), (16, 9, 8, 525),
   (16, 10, 0, 569), (16, 10, 1, 569), (16, 10, 2, 569), (16, 10, 3, 569), (16, 10, 4, 569),
   (16, 10, 5, 569), (16, 10, 6, 569), (16, 10, 7, 569), (16, 10, 8, 569), (16, 10, 9, 424),
   (16, 11, 0, 452), (16, 11, 1, 452), (16, 11, 2, 452), (16, 11, 3, 452), (16, 11, 4, 452),
   (16, 11, 5, 452), (16, 11, 6, 452), (16, 11, 7, 452), (16, 11, 8, 452), (16, 11, 9, 452),
   (16, 11, 10, 313), (16, 12, 0, 332), (16, 12, 1, 332), (16, 12, 2, 332), (16, 12, 3, 332),
   (16, 12, 4, 332), (16, 12, 5, 332), (16, 12, 6, 332), (16, 12, 7, 332), (16, 12, 8, 332),
   (16, 12, 9, 332), (16, 12, 10, 332), (16, 12, 11, 196), (16, 13, 0, 215), (16, 13, 1, 215),
   (16, 13, 2, 215), (16, 13, 3, 215), (16, 13, 4, 215), (16, 13, 5, 215), (16, 13, 6, 215),
   (16, 13, 7, 215), (16, 13, 8, 215), (16, 13, 9, 215), (16, 13, 10, 215), (16, 13, 11, 168),
   (16, 13, 12, 76), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 75), (16, 14, 7, 71), (16, 14, 8, 65),
   (16, 14, 9, 58), (16, 14, 10, 48), (16, 14, 11, 32), (16, 14, 12, 8)]

theorem tableRppW_16_7_2_pass :
    ∀ e ∈ tableRppW_16_7_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 57/16`, `M = 2048`. -/
def tableRppW_16_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1012), (16, 4, 1, 1012), (16, 4, 2, 1012), (16, 4, 3, 763),
   (16, 5, 0, 983), (16, 5, 1, 983), (16, 5, 2, 983), (16, 5, 3, 983), (16, 5, 4, 756),
   (16, 6, 0, 936), (16, 6, 1, 936), (16, 6, 2, 936), (16, 6, 3, 936), (16, 6, 4, 936),
   (16, 6, 5, 727), (16, 7, 0, 866), (16, 7, 1, 866), (16, 7, 2, 866), (16, 7, 3, 866),
   (16, 7, 4, 866), (16, 7, 5, 866), (16, 7, 6, 680), (16, 8, 0, 779), (16, 8, 1, 779),
   (16, 8, 2, 779), (16, 8, 3, 779), (16, 8, 4, 779), (16, 8, 5, 779), (16, 8, 6, 779),
   (16, 8, 7, 610), (16, 9, 0, 678), (16, 9, 1, 678), (16, 9, 2, 678), (16, 9, 3, 678),
   (16, 9, 4, 678), (16, 9, 5, 678), (16, 9, 6, 678), (16, 9, 7, 678), (16, 9, 8, 523),
   (16, 10, 0, 568), (16, 10, 1, 568), (16, 10, 2, 568), (16, 10, 3, 568), (16, 10, 4, 568),
   (16, 10, 5, 568), (16, 10, 6, 568), (16, 10, 7, 568), (16, 10, 8, 568), (16, 10, 9, 422),
   (16, 11, 0, 451), (16, 11, 1, 451), (16, 11, 2, 451), (16, 11, 3, 451), (16, 11, 4, 451),
   (16, 11, 5, 451), (16, 11, 6, 451), (16, 11, 7, 451), (16, 11, 8, 451), (16, 11, 9, 451),
   (16, 11, 10, 312), (16, 12, 0, 331), (16, 12, 1, 331), (16, 12, 2, 331), (16, 12, 3, 331),
   (16, 12, 4, 331), (16, 12, 5, 331), (16, 12, 6, 331), (16, 12, 7, 331), (16, 12, 8, 331),
   (16, 12, 9, 331), (16, 12, 10, 331), (16, 12, 11, 195), (16, 13, 0, 214), (16, 13, 1, 214),
   (16, 13, 2, 214), (16, 13, 3, 214), (16, 13, 4, 214), (16, 13, 5, 214), (16, 13, 6, 214),
   (16, 13, 7, 214), (16, 13, 8, 214), (16, 13, 9, 214), (16, 13, 10, 214), (16, 13, 11, 167),
   (16, 13, 12, 75), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 77), (16, 14, 5, 77), (16, 14, 6, 75), (16, 14, 7, 70), (16, 14, 8, 65),
   (16, 14, 9, 57), (16, 14, 10, 47), (16, 14, 11, 32), (16, 14, 12, 7)]

theorem tableRppW_16_57_16_pass :
    ∀ e ∈ tableRppW_16_57_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 69/16`, `M = 2048`. -/
def tableRppW_16_69_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1012), (16, 4, 1, 1012), (16, 4, 2, 1012), (16, 4, 3, 763),
   (16, 5, 0, 974), (16, 5, 1, 974), (16, 5, 2, 974), (16, 5, 3, 974), (16, 5, 4, 756),
   (16, 6, 0, 918), (16, 6, 1, 918), (16, 6, 2, 918), (16, 6, 3, 918), (16, 6, 4, 918),
   (16, 6, 5, 718), (16, 7, 0, 849), (16, 7, 1, 849), (16, 7, 2, 849), (16, 7, 3, 849),
   (16, 7, 4, 849), (16, 7, 5, 849), (16, 7, 6, 662), (16, 8, 0, 763), (16, 8, 1, 763),
   (16, 8, 2, 763), (16, 8, 3, 763), (16, 8, 4, 763), (16, 8, 5, 763), (16, 8, 6, 763),
   (16, 8, 7, 593), (16, 9, 0, 664), (16, 9, 1, 664), (16, 9, 2, 664), (16, 9, 3, 664),
   (16, 9, 4, 664), (16, 9, 5, 664), (16, 9, 6, 664), (16, 9, 7, 664), (16, 9, 8, 507),
   (16, 10, 0, 555), (16, 10, 1, 555), (16, 10, 2, 555), (16, 10, 3, 555), (16, 10, 4, 555),
   (16, 10, 5, 555), (16, 10, 6, 555), (16, 10, 7, 555), (16, 10, 8, 555), (16, 10, 9, 408),
   (16, 11, 0, 439), (16, 11, 1, 439), (16, 11, 2, 439), (16, 11, 3, 439), (16, 11, 4, 439),
   (16, 11, 5, 439), (16, 11, 6, 439), (16, 11, 7, 439), (16, 11, 8, 439), (16, 11, 9, 439),
   (16, 11, 10, 299), (16, 12, 0, 321), (16, 12, 1, 321), (16, 12, 2, 321), (16, 12, 3, 321),
   (16, 12, 4, 321), (16, 12, 5, 321), (16, 12, 6, 321), (16, 12, 7, 321), (16, 12, 8, 321),
   (16, 12, 9, 321), (16, 12, 10, 321), (16, 12, 11, 183), (16, 13, 0, 207), (16, 13, 1, 207),
   (16, 13, 2, 207), (16, 13, 3, 207), (16, 13, 4, 207), (16, 13, 5, 207), (16, 13, 6, 207),
   (16, 13, 7, 207), (16, 13, 8, 207), (16, 13, 9, 207), (16, 13, 10, 207), (16, 13, 11, 159),
   (16, 13, 12, 65), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 77),
   (16, 14, 4, 76), (16, 14, 5, 73), (16, 14, 6, 69), (16, 14, 7, 65), (16, 14, 8, 59),
   (16, 14, 9, 52), (16, 14, 10, 41), (16, 14, 11, 26), (16, 14, 12, 0)]

theorem tableRppW_16_69_16_pass :
    ∀ e ∈ tableRppW_16_69_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((69 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 77/16`, `M = 2048`. -/
def tableRppW_16_77_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1012), (16, 4, 1, 1012), (16, 4, 2, 1012), (16, 4, 3, 763),
   (16, 5, 0, 974), (16, 5, 1, 974), (16, 5, 2, 974), (16, 5, 3, 974), (16, 5, 4, 756),
   (16, 6, 0, 914), (16, 6, 1, 914), (16, 6, 2, 914), (16, 6, 3, 914), (16, 6, 4, 914),
   (16, 6, 5, 718), (16, 7, 0, 840), (16, 7, 1, 840), (16, 7, 2, 840), (16, 7, 3, 840),
   (16, 7, 4, 840), (16, 7, 5, 840), (16, 7, 6, 658), (16, 8, 0, 754), (16, 8, 1, 754),
   (16, 8, 2, 754), (16, 8, 3, 754), (16, 8, 4, 754), (16, 8, 5, 754), (16, 8, 6, 754),
   (16, 8, 7, 584), (16, 9, 0, 656), (16, 9, 1, 656), (16, 9, 2, 656), (16, 9, 3, 656),
   (16, 9, 4, 656), (16, 9, 5, 656), (16, 9, 6, 656), (16, 9, 7, 656), (16, 9, 8, 498),
   (16, 10, 0, 547), (16, 10, 1, 547), (16, 10, 2, 547), (16, 10, 3, 547), (16, 10, 4, 547),
   (16, 10, 5, 547), (16, 10, 6, 547), (16, 10, 7, 547), (16, 10, 8, 547), (16, 10, 9, 400),
   (16, 11, 0, 433), (16, 11, 1, 433), (16, 11, 2, 433), (16, 11, 3, 433), (16, 11, 4, 433),
   (16, 11, 5, 433), (16, 11, 6, 433), (16, 11, 7, 433), (16, 11, 8, 433), (16, 11, 9, 433),
   (16, 11, 10, 291), (16, 12, 0, 316), (16, 12, 1, 316), (16, 12, 2, 316), (16, 12, 3, 316),
   (16, 12, 4, 316), (16, 12, 5, 316), (16, 12, 6, 316), (16, 12, 7, 316), (16, 12, 8, 316),
   (16, 12, 9, 316), (16, 12, 10, 316), (16, 12, 11, 177), (16, 13, 0, 203), (16, 13, 1, 203),
   (16, 13, 2, 203), (16, 13, 3, 203), (16, 13, 4, 203), (16, 13, 5, 203), (16, 13, 6, 203),
   (16, 13, 7, 203), (16, 13, 8, 203), (16, 13, 9, 203), (16, 13, 10, 203), (16, 13, 11, 155),
   (16, 13, 12, 60), (16, 14, 0, 73), (16, 14, 1, 77), (16, 14, 2, 77), (16, 14, 3, 75),
   (16, 14, 4, 73), (16, 14, 5, 70), (16, 14, 6, 66), (16, 14, 7, 62), (16, 14, 8, 56),
   (16, 14, 9, 49), (16, 14, 10, 38), (16, 14, 11, 22)]

theorem tableRppW_16_77_16_pass :
    ∀ e ∈ tableRppW_16_77_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 11/2`, `M = 2048`. -/
def tableRppW_16_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1012), (16, 4, 1, 1012), (16, 4, 2, 1012), (16, 4, 3, 763),
   (16, 5, 0, 974), (16, 5, 1, 974), (16, 5, 2, 974), (16, 5, 3, 974), (16, 5, 4, 756),
   (16, 6, 0, 913), (16, 6, 1, 913), (16, 6, 2, 913), (16, 6, 3, 913), (16, 6, 4, 913),
   (16, 6, 5, 718), (16, 7, 0, 834), (16, 7, 1, 834), (16, 7, 2, 834), (16, 7, 3, 834),
   (16, 7, 4, 834), (16, 7, 5, 834), (16, 7, 6, 657), (16, 8, 0, 744), (16, 8, 1, 744),
   (16, 8, 2, 744), (16, 8, 3, 744), (16, 8, 4, 744), (16, 8, 5, 744), (16, 8, 6, 744),
   (16, 8, 7, 578), (16, 9, 0, 646), (16, 9, 1, 646), (16, 9, 2, 646), (16, 9, 3, 646),
   (16, 9, 4, 646), (16, 9, 5, 646), (16, 9, 6, 646), (16, 9, 7, 646), (16, 9, 8, 488),
   (16, 10, 0, 539), (16, 10, 1, 539), (16, 10, 2, 539), (16, 10, 3, 539), (16, 10, 4, 539),
   (16, 10, 5, 539), (16, 10, 6, 539), (16, 10, 7, 539), (16, 10, 8, 539), (16, 10, 9, 390),
   (16, 11, 0, 426), (16, 11, 1, 426), (16, 11, 2, 426), (16, 11, 3, 426), (16, 11, 4, 426),
   (16, 11, 5, 426), (16, 11, 6, 426), (16, 11, 7, 426), (16, 11, 8, 426), (16, 11, 9, 426),
   (16, 11, 10, 283), (16, 12, 0, 310), (16, 12, 1, 310), (16, 12, 2, 310), (16, 12, 3, 310),
   (16, 12, 4, 310), (16, 12, 5, 310), (16, 12, 6, 310), (16, 12, 7, 310), (16, 12, 8, 310),
   (16, 12, 9, 310), (16, 12, 10, 310), (16, 12, 11, 170), (16, 13, 0, 199), (16, 13, 1, 199),
   (16, 13, 2, 199), (16, 13, 3, 199), (16, 13, 4, 199), (16, 13, 5, 199), (16, 13, 6, 199),
   (16, 13, 7, 199), (16, 13, 8, 199), (16, 13, 9, 199), (16, 13, 10, 199), (16, 13, 11, 150),
   (16, 13, 12, 54), (16, 14, 0, 73), (16, 14, 1, 76), (16, 14, 2, 74), (16, 14, 3, 72),
   (16, 14, 4, 70), (16, 14, 5, 67), (16, 14, 6, 63), (16, 14, 7, 59), (16, 14, 8, 53),
   (16, 14, 9, 45), (16, 14, 10, 35), (16, 14, 11, 19)]

theorem tableRppW_16_11_2_pass :
    ∀ e ∈ tableRppW_16_11_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 16`, `W_hi = 8/1`, `M = 2048`. -/
def tableRppW_16_8_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 397), (16, 2, 0, 985), (16, 2, 1, 622), (16, 3, 0, 1019), (16, 3, 1, 1019),
   (16, 3, 2, 729), (16, 4, 0, 1012), (16, 4, 1, 1012), (16, 4, 2, 1012), (16, 4, 3, 763),
   (16, 5, 0, 974), (16, 5, 1, 974), (16, 5, 2, 974), (16, 5, 3, 974), (16, 5, 4, 756),
   (16, 6, 0, 913), (16, 6, 1, 913), (16, 6, 2, 913), (16, 6, 3, 913), (16, 6, 4, 913),
   (16, 6, 5, 718), (16, 7, 0, 834), (16, 7, 1, 834), (16, 7, 2, 834), (16, 7, 3, 834),
   (16, 7, 4, 834), (16, 7, 5, 834), (16, 7, 6, 657), (16, 8, 0, 741), (16, 8, 1, 741),
   (16, 8, 2, 741), (16, 8, 3, 741), (16, 8, 4, 741), (16, 8, 5, 741), (16, 8, 6, 741),
   (16, 8, 7, 578), (16, 9, 0, 638), (16, 9, 1, 638), (16, 9, 2, 638), (16, 9, 3, 638),
   (16, 9, 4, 638), (16, 9, 5, 638), (16, 9, 6, 638), (16, 9, 7, 638), (16, 9, 8, 485),
   (16, 10, 0, 528), (16, 10, 1, 528), (16, 10, 2, 528), (16, 10, 3, 528), (16, 10, 4, 528),
   (16, 10, 5, 528), (16, 10, 6, 528), (16, 10, 7, 528), (16, 10, 8, 528), (16, 10, 9, 382),
   (16, 11, 0, 414), (16, 11, 1, 414), (16, 11, 2, 414), (16, 11, 3, 414), (16, 11, 4, 414),
   (16, 11, 5, 414), (16, 11, 6, 414), (16, 11, 7, 414), (16, 11, 8, 414), (16, 11, 9, 414),
   (16, 11, 10, 272), (16, 12, 0, 299), (16, 12, 1, 299), (16, 12, 2, 299), (16, 12, 3, 299),
   (16, 12, 4, 299), (16, 12, 5, 299), (16, 12, 6, 299), (16, 12, 7, 299), (16, 12, 8, 299),
   (16, 12, 9, 299), (16, 12, 10, 299), (16, 12, 11, 158), (16, 13, 0, 190), (16, 13, 1, 190),
   (16, 13, 2, 190), (16, 13, 3, 190), (16, 13, 4, 190), (16, 13, 5, 190), (16, 13, 6, 190),
   (16, 13, 7, 190), (16, 13, 8, 190), (16, 13, 9, 190), (16, 13, 10, 190), (16, 13, 11, 141),
   (16, 13, 12, 43), (16, 14, 0, 73), (16, 14, 1, 72), (16, 14, 2, 70), (16, 14, 3, 68),
   (16, 14, 4, 65), (16, 14, 5, 62), (16, 14, 6, 58), (16, 14, 7, 53), (16, 14, 8, 47),
   (16, 14, 9, 39), (16, 14, 10, 28), (16, 14, 11, 12)]

theorem tableRppW_16_8_1_pass :
    ∀ e ∈ tableRppW_16_8_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((8 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 16..16`, `M = 2048`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (16, (25 : ℚ) / 16, tableRppW_16_25_16),
  (16, (13 : ℚ) / 8, tableRppW_16_13_8),
  (16, (27 : ℚ) / 16, tableRppW_16_27_16),
  (16, (7 : ℚ) / 4, tableRppW_16_7_4),
  (16, (29 : ℚ) / 16, tableRppW_16_29_16),
  (16, (15 : ℚ) / 8, tableRppW_16_15_8),
  (16, (31 : ℚ) / 16, tableRppW_16_31_16),
  (16, (33 : ℚ) / 16, tableRppW_16_33_16),
  (16, (35 : ℚ) / 16, tableRppW_16_35_16),
  (16, (19 : ℚ) / 8, tableRppW_16_19_8),
  (16, (41 : ℚ) / 16, tableRppW_16_41_16),
  (16, (43 : ℚ) / 16, tableRppW_16_43_16),
  (16, (45 : ℚ) / 16, tableRppW_16_45_16),
  (16, (23 : ℚ) / 8, tableRppW_16_23_8),
  (16, (47 : ℚ) / 16, tableRppW_16_47_16),
  (16, (3 : ℚ), tableRppW_16_3_1),
  (16, (49 : ℚ) / 16, tableRppW_16_49_16),
  (16, (25 : ℚ) / 8, tableRppW_16_25_8),
  (16, (13 : ℚ) / 4, tableRppW_16_13_4),
  (16, (7 : ℚ) / 2, tableRppW_16_7_2),
  (16, (57 : ℚ) / 16, tableRppW_16_57_16),
  (16, (69 : ℚ) / 16, tableRppW_16_69_16),
  (16, (77 : ℚ) / 16, tableRppW_16_77_16),
  (16, (11 : ℚ) / 2, tableRppW_16_11_2),
  (16, (8 : ℚ), tableRppW_16_8_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 256 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_16_25_16_pass e he
  · exact tableRppW_16_13_8_pass e he
  · exact tableRppW_16_27_16_pass e he
  · exact tableRppW_16_7_4_pass e he
  · exact tableRppW_16_29_16_pass e he
  · exact tableRppW_16_15_8_pass e he
  · exact tableRppW_16_31_16_pass e he
  · exact tableRppW_16_33_16_pass e he
  · exact tableRppW_16_35_16_pass e he
  · exact tableRppW_16_19_8_pass e he
  · exact tableRppW_16_41_16_pass e he
  · exact tableRppW_16_43_16_pass e he
  · exact tableRppW_16_45_16_pass e he
  · exact tableRppW_16_23_8_pass e he
  · exact tableRppW_16_47_16_pass e he
  · exact tableRppW_16_3_1_pass e he
  · exact tableRppW_16_49_16_pass e he
  · exact tableRppW_16_25_8_pass e he
  · exact tableRppW_16_13_4_pass e he
  · exact tableRppW_16_7_2_pass e he
  · exact tableRppW_16_57_16_pass e he
  · exact tableRppW_16_69_16_pass e he
  · exact tableRppW_16_77_16_pass e he
  · exact tableRppW_16_11_2_pass e he
  · exact tableRppW_16_8_1_pass e he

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

end LonelyRunner.BudgetTablesW16
