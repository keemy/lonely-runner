module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 18..18`, `Q = 128`, `ρmin = 2`, `M = 512`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 128 2 n j s a 512 W_hi` shifts across `n = 18..18` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQ` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW18

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 18`) -/

def certRowsW_18_25_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 594), (18, 3, 1, 594)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c0_pass :
    ∀ e ∈ certRowsW_18_25_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 618), (18, 4, 1, 618), (18, 4, 2, 618), (18, 4, 3, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c1_pass :
    ∀ e ∈ certRowsW_18_25_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 620), (18, 5, 1, 620), (18, 5, 2, 620), (18, 5, 3, 620), (18, 5, 4, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c2_pass :
    ∀ e ∈ certRowsW_18_25_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 606), (18, 6, 1, 606), (18, 6, 2, 606), (18, 6, 3, 606), (18, 6, 4, 606),
   (18, 6, 5, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c3_pass :
    ∀ e ∈ certRowsW_18_25_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 579), (18, 7, 1, 579), (18, 7, 2, 579), (18, 7, 3, 579), (18, 7, 4, 579),
   (18, 7, 5, 579), (18, 7, 6, 478)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c4_pass :
    ∀ e ∈ certRowsW_18_25_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 541), (18, 8, 1, 541), (18, 8, 2, 541), (18, 8, 3, 541), (18, 8, 4, 541),
   (18, 8, 5, 541), (18, 8, 6, 541), (18, 8, 7, 451)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c5_pass :
    ∀ e ∈ certRowsW_18_25_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 495), (18, 9, 1, 495), (18, 9, 2, 495), (18, 9, 3, 495), (18, 9, 4, 495),
   (18, 9, 5, 495), (18, 9, 6, 495), (18, 9, 7, 495), (18, 9, 8, 413)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c6_pass :
    ∀ e ∈ certRowsW_18_25_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 442), (18, 10, 1, 442), (18, 10, 2, 442), (18, 10, 3, 442), (18, 10, 4, 442),
   (18, 10, 5, 442), (18, 10, 6, 442), (18, 10, 7, 442), (18, 10, 8, 442), (18, 10, 9, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c7_pass :
    ∀ e ∈ certRowsW_18_25_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 384), (18, 11, 1, 384), (18, 11, 2, 384), (18, 11, 3, 384), (18, 11, 4, 384),
   (18, 11, 5, 384), (18, 11, 6, 384), (18, 11, 7, 384), (18, 11, 8, 384), (18, 11, 9, 384),
   (18, 11, 10, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c8_pass :
    ∀ e ∈ certRowsW_18_25_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 321), (18, 12, 1, 321), (18, 12, 2, 321), (18, 12, 3, 321), (18, 12, 4, 321),
   (18, 12, 5, 321), (18, 12, 6, 321), (18, 12, 7, 321), (18, 12, 8, 321), (18, 12, 9, 321),
   (18, 12, 10, 321), (18, 12, 11, 256)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c9_pass :
    ∀ e ∈ certRowsW_18_25_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 257), (18, 13, 1, 257), (18, 13, 2, 257), (18, 13, 3, 257), (18, 13, 4, 257),
   (18, 13, 5, 257), (18, 13, 6, 257), (18, 13, 7, 257), (18, 13, 8, 257), (18, 13, 9, 257),
   (18, 13, 10, 257), (18, 13, 11, 257)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c10_pass :
    ∀ e ∈ certRowsW_18_25_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 193)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c11_pass :
    ∀ e ∈ certRowsW_18_25_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 191), (18, 14, 1, 191), (18, 14, 2, 191), (18, 14, 3, 191), (18, 14, 4, 191),
   (18, 14, 5, 191), (18, 14, 6, 191), (18, 14, 7, 191), (18, 14, 8, 191), (18, 14, 9, 191),
   (18, 14, 10, 191), (18, 14, 11, 191)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c12_pass :
    ∀ e ∈ certRowsW_18_25_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 191), (18, 14, 13, 129)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c13_pass :
    ∀ e ∈ certRowsW_18_25_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c13 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 126), (18, 15, 1, 126), (18, 15, 2, 126), (18, 15, 3, 126), (18, 15, 4, 126),
   (18, 15, 5, 126), (18, 15, 6, 126), (18, 15, 7, 126), (18, 15, 8, 126), (18, 15, 9, 126),
   (18, 15, 10, 126), (18, 15, 11, 126)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c14_pass :
    ∀ e ∈ certRowsW_18_25_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c14 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 126), (18, 15, 13, 105), (18, 15, 14, 63)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c15_pass :
    ∀ e ∈ certRowsW_18_25_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c15 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 13, 32), (18, 16, 14, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_16_c16_pass :
    ∀ e ∈ certRowsW_18_25_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_16_c16 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_18_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 593), (18, 3, 1, 593)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c0_pass :
    ∀ e ∈ certRowsW_18_13_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 616), (18, 4, 1, 616), (18, 4, 2, 616), (18, 4, 3, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c1_pass :
    ∀ e ∈ certRowsW_18_13_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 618), (18, 5, 1, 618), (18, 5, 2, 618), (18, 5, 3, 618), (18, 5, 4, 488)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c2_pass :
    ∀ e ∈ certRowsW_18_13_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 604), (18, 6, 1, 604), (18, 6, 2, 604), (18, 6, 3, 604), (18, 6, 4, 604),
   (18, 6, 5, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c3_pass :
    ∀ e ∈ certRowsW_18_13_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 577), (18, 7, 1, 577), (18, 7, 2, 577), (18, 7, 3, 577), (18, 7, 4, 577),
   (18, 7, 5, 577), (18, 7, 6, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c4_pass :
    ∀ e ∈ certRowsW_18_13_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 539), (18, 8, 1, 539), (18, 8, 2, 539), (18, 8, 3, 539), (18, 8, 4, 539),
   (18, 8, 5, 539), (18, 8, 6, 539), (18, 8, 7, 449)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c5_pass :
    ∀ e ∈ certRowsW_18_13_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 493), (18, 9, 1, 493), (18, 9, 2, 493), (18, 9, 3, 493), (18, 9, 4, 493),
   (18, 9, 5, 493), (18, 9, 6, 493), (18, 9, 7, 493), (18, 9, 8, 411)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c6_pass :
    ∀ e ∈ certRowsW_18_13_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 440), (18, 10, 1, 440), (18, 10, 2, 440), (18, 10, 3, 440), (18, 10, 4, 440),
   (18, 10, 5, 440), (18, 10, 6, 440), (18, 10, 7, 440), (18, 10, 8, 440), (18, 10, 9, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c7_pass :
    ∀ e ∈ certRowsW_18_13_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 382), (18, 11, 1, 382), (18, 11, 2, 382), (18, 11, 3, 382), (18, 11, 4, 382),
   (18, 11, 5, 382), (18, 11, 6, 382), (18, 11, 7, 382), (18, 11, 8, 382), (18, 11, 9, 382),
   (18, 11, 10, 312)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c8_pass :
    ∀ e ∈ certRowsW_18_13_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 320), (18, 12, 1, 320), (18, 12, 2, 320), (18, 12, 3, 320), (18, 12, 4, 320),
   (18, 12, 5, 320), (18, 12, 6, 320), (18, 12, 7, 320), (18, 12, 8, 320), (18, 12, 9, 320),
   (18, 12, 10, 320), (18, 12, 11, 254)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c9_pass :
    ∀ e ∈ certRowsW_18_13_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 255), (18, 13, 1, 255), (18, 13, 2, 255), (18, 13, 3, 255), (18, 13, 4, 255),
   (18, 13, 5, 255), (18, 13, 6, 255), (18, 13, 7, 255), (18, 13, 8, 255), (18, 13, 9, 255),
   (18, 13, 10, 255), (18, 13, 11, 255)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c10_pass :
    ∀ e ∈ certRowsW_18_13_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 192)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c11_pass :
    ∀ e ∈ certRowsW_18_13_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 189), (18, 14, 1, 189), (18, 14, 2, 189), (18, 14, 3, 189), (18, 14, 4, 189),
   (18, 14, 5, 189), (18, 14, 6, 189), (18, 14, 7, 189), (18, 14, 8, 189), (18, 14, 9, 189),
   (18, 14, 10, 189), (18, 14, 11, 189)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c12_pass :
    ∀ e ∈ certRowsW_18_13_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 189), (18, 14, 13, 127)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c13_pass :
    ∀ e ∈ certRowsW_18_13_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c13 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 125), (18, 15, 1, 125), (18, 15, 2, 125), (18, 15, 3, 125), (18, 15, 4, 125),
   (18, 15, 5, 125), (18, 15, 6, 125), (18, 15, 7, 125), (18, 15, 8, 125), (18, 15, 9, 125),
   (18, 15, 10, 125), (18, 15, 11, 125)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c14_pass :
    ∀ e ∈ certRowsW_18_13_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c14 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 125), (18, 15, 13, 104), (18, 15, 14, 61)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c15_pass :
    ∀ e ∈ certRowsW_18_13_8_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c15 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 13, 31), (18, 16, 14, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_8_c16_pass :
    ∀ e ∈ certRowsW_18_13_8_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_8_c16 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 592), (18, 3, 1, 592)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c0_pass :
    ∀ e ∈ certRowsW_18_27_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 615), (18, 4, 1, 615), (18, 4, 2, 615), (18, 4, 3, 464)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c1_pass :
    ∀ e ∈ certRowsW_18_27_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 617), (18, 5, 1, 617), (18, 5, 2, 617), (18, 5, 3, 617), (18, 5, 4, 487)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c2_pass :
    ∀ e ∈ certRowsW_18_27_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 603), (18, 6, 1, 603), (18, 6, 2, 603), (18, 6, 3, 603), (18, 6, 4, 603),
   (18, 6, 5, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c3_pass :
    ∀ e ∈ certRowsW_18_27_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 575), (18, 7, 1, 575), (18, 7, 2, 575), (18, 7, 3, 575), (18, 7, 4, 575),
   (18, 7, 5, 575), (18, 7, 6, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c4_pass :
    ∀ e ∈ certRowsW_18_27_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 538), (18, 8, 1, 538), (18, 8, 2, 538), (18, 8, 3, 538), (18, 8, 4, 538),
   (18, 8, 5, 538), (18, 8, 6, 538), (18, 8, 7, 447)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c5_pass :
    ∀ e ∈ certRowsW_18_27_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 492), (18, 9, 1, 492), (18, 9, 2, 492), (18, 9, 3, 492), (18, 9, 4, 492),
   (18, 9, 5, 492), (18, 9, 6, 492), (18, 9, 7, 492), (18, 9, 8, 410)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c6_pass :
    ∀ e ∈ certRowsW_18_27_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 439), (18, 10, 1, 439), (18, 10, 2, 439), (18, 10, 3, 439), (18, 10, 4, 439),
   (18, 10, 5, 439), (18, 10, 6, 439), (18, 10, 7, 439), (18, 10, 8, 439), (18, 10, 9, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c7_pass :
    ∀ e ∈ certRowsW_18_27_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 381), (18, 11, 1, 381), (18, 11, 2, 381), (18, 11, 3, 381), (18, 11, 4, 381),
   (18, 11, 5, 381), (18, 11, 6, 381), (18, 11, 7, 381), (18, 11, 8, 381), (18, 11, 9, 381),
   (18, 11, 10, 311)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c8_pass :
    ∀ e ∈ certRowsW_18_27_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 319), (18, 12, 1, 319), (18, 12, 2, 319), (18, 12, 3, 319), (18, 12, 4, 319),
   (18, 12, 5, 319), (18, 12, 6, 319), (18, 12, 7, 319), (18, 12, 8, 319), (18, 12, 9, 319),
   (18, 12, 10, 319), (18, 12, 11, 253)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c9_pass :
    ∀ e ∈ certRowsW_18_27_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 254), (18, 13, 1, 254), (18, 13, 2, 254), (18, 13, 3, 254), (18, 13, 4, 254),
   (18, 13, 5, 254), (18, 13, 6, 254), (18, 13, 7, 254), (18, 13, 8, 254), (18, 13, 9, 254),
   (18, 13, 10, 254), (18, 13, 11, 254)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c10_pass :
    ∀ e ∈ certRowsW_18_27_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 191)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c11_pass :
    ∀ e ∈ certRowsW_18_27_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 188), (18, 14, 1, 188), (18, 14, 2, 188), (18, 14, 3, 188), (18, 14, 4, 188),
   (18, 14, 5, 188), (18, 14, 6, 188), (18, 14, 7, 188), (18, 14, 8, 188), (18, 14, 9, 188),
   (18, 14, 10, 188), (18, 14, 11, 188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c12_pass :
    ∀ e ∈ certRowsW_18_27_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 188), (18, 14, 13, 126)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c13_pass :
    ∀ e ∈ certRowsW_18_27_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 124), (18, 15, 1, 124), (18, 15, 2, 124), (18, 15, 3, 124), (18, 15, 4, 124),
   (18, 15, 5, 124), (18, 15, 6, 124), (18, 15, 7, 124), (18, 15, 8, 124), (18, 15, 9, 124),
   (18, 15, 10, 124), (18, 15, 11, 124)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c14_pass :
    ∀ e ∈ certRowsW_18_27_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 124), (18, 15, 13, 103), (18, 15, 14, 60)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c15_pass :
    ∀ e ∈ certRowsW_18_27_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 37), (18, 16, 13, 30), (18, 16, 14, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_16_c16_pass :
    ∀ e ∈ certRowsW_18_27_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_16_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 589), (18, 3, 1, 589)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c0_pass :
    ∀ e ∈ certRowsW_18_29_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 612), (18, 4, 1, 612), (18, 4, 2, 612), (18, 4, 3, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c1_pass :
    ∀ e ∈ certRowsW_18_29_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 614), (18, 5, 1, 614), (18, 5, 2, 614), (18, 5, 3, 614), (18, 5, 4, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c2_pass :
    ∀ e ∈ certRowsW_18_29_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 600), (18, 6, 1, 600), (18, 6, 2, 600), (18, 6, 3, 600), (18, 6, 4, 600),
   (18, 6, 5, 486)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c3_pass :
    ∀ e ∈ certRowsW_18_29_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 572), (18, 7, 1, 572), (18, 7, 2, 572), (18, 7, 3, 572), (18, 7, 4, 572),
   (18, 7, 5, 572), (18, 7, 6, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c4_pass :
    ∀ e ∈ certRowsW_18_29_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 535), (18, 8, 1, 535), (18, 8, 2, 535), (18, 8, 3, 535), (18, 8, 4, 535),
   (18, 8, 5, 535), (18, 8, 6, 535), (18, 8, 7, 444)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c5_pass :
    ∀ e ∈ certRowsW_18_29_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 489), (18, 9, 1, 489), (18, 9, 2, 489), (18, 9, 3, 489), (18, 9, 4, 489),
   (18, 9, 5, 489), (18, 9, 6, 489), (18, 9, 7, 489), (18, 9, 8, 407)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c6_pass :
    ∀ e ∈ certRowsW_18_29_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 436), (18, 10, 1, 436), (18, 10, 2, 436), (18, 10, 3, 436), (18, 10, 4, 436),
   (18, 10, 5, 436), (18, 10, 6, 436), (18, 10, 7, 436), (18, 10, 8, 436), (18, 10, 9, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c7_pass :
    ∀ e ∈ certRowsW_18_29_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 378), (18, 11, 1, 378), (18, 11, 2, 378), (18, 11, 3, 378), (18, 11, 4, 378),
   (18, 11, 5, 378), (18, 11, 6, 378), (18, 11, 7, 378), (18, 11, 8, 378), (18, 11, 9, 378),
   (18, 11, 10, 308)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c8_pass :
    ∀ e ∈ certRowsW_18_29_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 316), (18, 12, 1, 316), (18, 12, 2, 316), (18, 12, 3, 316), (18, 12, 4, 316),
   (18, 12, 5, 316), (18, 12, 6, 316), (18, 12, 7, 316), (18, 12, 8, 316), (18, 12, 9, 316),
   (18, 12, 10, 316), (18, 12, 11, 250)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c9_pass :
    ∀ e ∈ certRowsW_18_29_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 251), (18, 13, 1, 251), (18, 13, 2, 251), (18, 13, 3, 251), (18, 13, 4, 251),
   (18, 13, 5, 251), (18, 13, 6, 251), (18, 13, 7, 251), (18, 13, 8, 251), (18, 13, 9, 251),
   (18, 13, 10, 251), (18, 13, 11, 251)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c10_pass :
    ∀ e ∈ certRowsW_18_29_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c11_pass :
    ∀ e ∈ certRowsW_18_29_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 186), (18, 14, 1, 186), (18, 14, 2, 186), (18, 14, 3, 186), (18, 14, 4, 186),
   (18, 14, 5, 186), (18, 14, 6, 186), (18, 14, 7, 186), (18, 14, 8, 186), (18, 14, 9, 186),
   (18, 14, 10, 186), (18, 14, 11, 186)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c12_pass :
    ∀ e ∈ certRowsW_18_29_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 186), (18, 14, 13, 123)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c13_pass :
    ∀ e ∈ certRowsW_18_29_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 122), (18, 15, 1, 122), (18, 15, 2, 122), (18, 15, 3, 122), (18, 15, 4, 122),
   (18, 15, 5, 122), (18, 15, 6, 122), (18, 15, 7, 122), (18, 15, 8, 122), (18, 15, 9, 122),
   (18, 15, 10, 122), (18, 15, 11, 122)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c14_pass :
    ∀ e ∈ certRowsW_18_29_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 122), (18, 15, 13, 101), (18, 15, 14, 58)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c15_pass :
    ∀ e ∈ certRowsW_18_29_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_29_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 13, 28), (18, 16, 14, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_16_c16_pass :
    ∀ e ∈ certRowsW_18_29_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_16_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_18_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 588), (18, 3, 1, 588)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c0_pass :
    ∀ e ∈ certRowsW_18_15_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 610), (18, 4, 1, 610), (18, 4, 2, 610), (18, 4, 3, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c1_pass :
    ∀ e ∈ certRowsW_18_15_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 612), (18, 5, 1, 612), (18, 5, 2, 612), (18, 5, 3, 612), (18, 5, 4, 482)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c2_pass :
    ∀ e ∈ certRowsW_18_15_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 598), (18, 6, 1, 598), (18, 6, 2, 598), (18, 6, 3, 598), (18, 6, 4, 598),
   (18, 6, 5, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c3_pass :
    ∀ e ∈ certRowsW_18_15_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 571), (18, 7, 1, 571), (18, 7, 2, 571), (18, 7, 3, 571), (18, 7, 4, 571),
   (18, 7, 5, 571), (18, 7, 6, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c4_pass :
    ∀ e ∈ certRowsW_18_15_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 533), (18, 8, 1, 533), (18, 8, 2, 533), (18, 8, 3, 533), (18, 8, 4, 533),
   (18, 8, 5, 533), (18, 8, 6, 533), (18, 8, 7, 443)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c5_pass :
    ∀ e ∈ certRowsW_18_15_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 487), (18, 9, 1, 487), (18, 9, 2, 487), (18, 9, 3, 487), (18, 9, 4, 487),
   (18, 9, 5, 487), (18, 9, 6, 487), (18, 9, 7, 487), (18, 9, 8, 405)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c6_pass :
    ∀ e ∈ certRowsW_18_15_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 435), (18, 10, 1, 435), (18, 10, 2, 435), (18, 10, 3, 435), (18, 10, 4, 435),
   (18, 10, 5, 435), (18, 10, 6, 435), (18, 10, 7, 435), (18, 10, 8, 435), (18, 10, 9, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c7_pass :
    ∀ e ∈ certRowsW_18_15_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 377), (18, 11, 1, 377), (18, 11, 2, 377), (18, 11, 3, 377), (18, 11, 4, 377),
   (18, 11, 5, 377), (18, 11, 6, 377), (18, 11, 7, 377), (18, 11, 8, 377), (18, 11, 9, 377),
   (18, 11, 10, 307)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c8_pass :
    ∀ e ∈ certRowsW_18_15_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 315), (18, 12, 1, 315), (18, 12, 2, 315), (18, 12, 3, 315), (18, 12, 4, 315),
   (18, 12, 5, 315), (18, 12, 6, 315), (18, 12, 7, 315), (18, 12, 8, 315), (18, 12, 9, 315),
   (18, 12, 10, 315), (18, 12, 11, 249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c9_pass :
    ∀ e ∈ certRowsW_18_15_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 250), (18, 13, 1, 250), (18, 13, 2, 250), (18, 13, 3, 250), (18, 13, 4, 250),
   (18, 13, 5, 250), (18, 13, 6, 250), (18, 13, 7, 250), (18, 13, 8, 250), (18, 13, 9, 250),
   (18, 13, 10, 250), (18, 13, 11, 250)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c10_pass :
    ∀ e ∈ certRowsW_18_15_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 187)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c11_pass :
    ∀ e ∈ certRowsW_18_15_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 185), (18, 14, 1, 185), (18, 14, 2, 185), (18, 14, 3, 185), (18, 14, 4, 185),
   (18, 14, 5, 185), (18, 14, 6, 185), (18, 14, 7, 185), (18, 14, 8, 185), (18, 14, 9, 185),
   (18, 14, 10, 185), (18, 14, 11, 185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c12_pass :
    ∀ e ∈ certRowsW_18_15_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 185), (18, 14, 13, 122)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c13_pass :
    ∀ e ∈ certRowsW_18_15_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c13 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 100), (18, 15, 14, 57)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c14_pass :
    ∀ e ∈ certRowsW_18_15_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c14 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 35), (18, 16, 14, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_8_c15_pass :
    ∀ e ∈ certRowsW_18_15_8_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c15 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 586), (18, 3, 1, 586)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c0_pass :
    ∀ e ∈ certRowsW_18_31_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 609), (18, 4, 1, 609), (18, 4, 2, 609), (18, 4, 3, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c1_pass :
    ∀ e ∈ certRowsW_18_31_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 611), (18, 5, 1, 611), (18, 5, 2, 611), (18, 5, 3, 611), (18, 5, 4, 481)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c2_pass :
    ∀ e ∈ certRowsW_18_31_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 597), (18, 6, 1, 597), (18, 6, 2, 597), (18, 6, 3, 597), (18, 6, 4, 597),
   (18, 6, 5, 483)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c3_pass :
    ∀ e ∈ certRowsW_18_31_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 570), (18, 7, 1, 570), (18, 7, 2, 570), (18, 7, 3, 570), (18, 7, 4, 570),
   (18, 7, 5, 570), (18, 7, 6, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c4_pass :
    ∀ e ∈ certRowsW_18_31_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 532), (18, 8, 1, 532), (18, 8, 2, 532), (18, 8, 3, 532), (18, 8, 4, 532),
   (18, 8, 5, 532), (18, 8, 6, 532), (18, 8, 7, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c5_pass :
    ∀ e ∈ certRowsW_18_31_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 486), (18, 9, 1, 486), (18, 9, 2, 486), (18, 9, 3, 486), (18, 9, 4, 486),
   (18, 9, 5, 486), (18, 9, 6, 486), (18, 9, 7, 486), (18, 9, 8, 404)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c6_pass :
    ∀ e ∈ certRowsW_18_31_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 433), (18, 10, 1, 433), (18, 10, 2, 433), (18, 10, 3, 433), (18, 10, 4, 433),
   (18, 10, 5, 433), (18, 10, 6, 433), (18, 10, 7, 433), (18, 10, 8, 433), (18, 10, 9, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c7_pass :
    ∀ e ∈ certRowsW_18_31_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 375), (18, 11, 1, 375), (18, 11, 2, 375), (18, 11, 3, 375), (18, 11, 4, 375),
   (18, 11, 5, 375), (18, 11, 6, 375), (18, 11, 7, 375), (18, 11, 8, 375), (18, 11, 9, 375),
   (18, 11, 10, 305)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c8_pass :
    ∀ e ∈ certRowsW_18_31_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 313), (18, 12, 1, 313), (18, 12, 2, 313), (18, 12, 3, 313), (18, 12, 4, 313),
   (18, 12, 5, 313), (18, 12, 6, 313), (18, 12, 7, 313), (18, 12, 8, 313), (18, 12, 9, 313),
   (18, 12, 10, 313), (18, 12, 11, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c9_pass :
    ∀ e ∈ certRowsW_18_31_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 249), (18, 13, 1, 249), (18, 13, 2, 249), (18, 13, 3, 249), (18, 13, 4, 249),
   (18, 13, 5, 249), (18, 13, 6, 249), (18, 13, 7, 249), (18, 13, 8, 249), (18, 13, 9, 249),
   (18, 13, 10, 249), (18, 13, 11, 249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c10_pass :
    ∀ e ∈ certRowsW_18_31_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c11_pass :
    ∀ e ∈ certRowsW_18_31_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 184), (18, 14, 1, 184), (18, 14, 2, 184), (18, 14, 3, 184), (18, 14, 4, 184),
   (18, 14, 5, 184), (18, 14, 6, 184), (18, 14, 7, 184), (18, 14, 8, 184), (18, 14, 9, 184),
   (18, 14, 10, 184), (18, 14, 11, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c12_pass :
    ∀ e ∈ certRowsW_18_31_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 184), (18, 14, 13, 121)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c13_pass :
    ∀ e ∈ certRowsW_18_31_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 121), (18, 15, 1, 121), (18, 15, 2, 121), (18, 15, 3, 121), (18, 15, 4, 121),
   (18, 15, 5, 121), (18, 15, 6, 121), (18, 15, 7, 121), (18, 15, 8, 121), (18, 15, 9, 121),
   (18, 15, 10, 121), (18, 15, 11, 121)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c14_pass :
    ∀ e ∈ certRowsW_18_31_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 121), (18, 15, 13, 99), (18, 15, 14, 56)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c15_pass :
    ∀ e ∈ certRowsW_18_31_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c15 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_31_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 34), (18, 16, 13, 27), (18, 16, 14, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_16_c16_pass :
    ∀ e ∈ certRowsW_18_31_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_16_c16 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 584), (18, 3, 1, 584)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c0_pass :
    ∀ e ∈ certRowsW_18_33_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 606), (18, 4, 1, 606), (18, 4, 2, 606), (18, 4, 3, 456)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c1_pass :
    ∀ e ∈ certRowsW_18_33_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 608), (18, 5, 1, 608), (18, 5, 2, 608), (18, 5, 3, 608), (18, 5, 4, 478)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c2_pass :
    ∀ e ∈ certRowsW_18_33_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 594), (18, 6, 1, 594), (18, 6, 2, 594), (18, 6, 3, 594), (18, 6, 4, 594),
   (18, 6, 5, 480)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c3_pass :
    ∀ e ∈ certRowsW_18_33_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 567), (18, 7, 1, 567), (18, 7, 2, 567), (18, 7, 3, 567), (18, 7, 4, 567),
   (18, 7, 5, 567), (18, 7, 6, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c4_pass :
    ∀ e ∈ certRowsW_18_33_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 529), (18, 8, 1, 529), (18, 8, 2, 529), (18, 8, 3, 529), (18, 8, 4, 529),
   (18, 8, 5, 529), (18, 8, 6, 529), (18, 8, 7, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c5_pass :
    ∀ e ∈ certRowsW_18_33_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 483), (18, 9, 1, 483), (18, 9, 2, 483), (18, 9, 3, 483), (18, 9, 4, 483),
   (18, 9, 5, 483), (18, 9, 6, 483), (18, 9, 7, 483), (18, 9, 8, 401)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c6_pass :
    ∀ e ∈ certRowsW_18_33_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 431), (18, 10, 1, 431), (18, 10, 2, 431), (18, 10, 3, 431), (18, 10, 4, 431),
   (18, 10, 5, 431), (18, 10, 6, 431), (18, 10, 7, 431), (18, 10, 8, 431), (18, 10, 9, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c7_pass :
    ∀ e ∈ certRowsW_18_33_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 373), (18, 11, 1, 373), (18, 11, 2, 373), (18, 11, 3, 373), (18, 11, 4, 373),
   (18, 11, 5, 373), (18, 11, 6, 373), (18, 11, 7, 373), (18, 11, 8, 373), (18, 11, 9, 373),
   (18, 11, 10, 303)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c8_pass :
    ∀ e ∈ certRowsW_18_33_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 311), (18, 12, 1, 311), (18, 12, 2, 311), (18, 12, 3, 311), (18, 12, 4, 311),
   (18, 12, 5, 311), (18, 12, 6, 311), (18, 12, 7, 311), (18, 12, 8, 311), (18, 12, 9, 311),
   (18, 12, 10, 311), (18, 12, 11, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c9_pass :
    ∀ e ∈ certRowsW_18_33_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 247), (18, 13, 1, 247), (18, 13, 2, 247), (18, 13, 3, 247), (18, 13, 4, 247),
   (18, 13, 5, 247), (18, 13, 6, 247), (18, 13, 7, 247), (18, 13, 8, 247), (18, 13, 9, 247),
   (18, 13, 10, 247), (18, 13, 11, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c10_pass :
    ∀ e ∈ certRowsW_18_33_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c11_pass :
    ∀ e ∈ certRowsW_18_33_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 182), (18, 14, 1, 182), (18, 14, 2, 182), (18, 14, 3, 182), (18, 14, 4, 182),
   (18, 14, 5, 182), (18, 14, 6, 182), (18, 14, 7, 182), (18, 14, 8, 182), (18, 14, 9, 182),
   (18, 14, 10, 182), (18, 14, 11, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c12_pass :
    ∀ e ∈ certRowsW_18_33_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 182), (18, 14, 13, 119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c13_pass :
    ∀ e ∈ certRowsW_18_33_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 119), (18, 15, 1, 119), (18, 15, 2, 119), (18, 15, 3, 119), (18, 15, 4, 119),
   (18, 15, 5, 119), (18, 15, 6, 119), (18, 15, 7, 119), (18, 15, 8, 119), (18, 15, 9, 119),
   (18, 15, 10, 119), (18, 15, 11, 119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c14_pass :
    ∀ e ∈ certRowsW_18_33_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 119), (18, 15, 13, 97), (18, 15, 14, 54)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c15_pass :
    ∀ e ∈ certRowsW_18_33_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c15 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 14, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_33_16_c16_pass :
    ∀ e ∈ certRowsW_18_33_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_16_c16 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_18_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 605), (18, 4, 1, 605), (18, 4, 2, 605)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c0_pass :
    ∀ e ∈ certRowsW_18_17_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 607), (18, 5, 1, 607), (18, 5, 2, 607), (18, 5, 3, 607), (18, 5, 4, 477)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c1_pass :
    ∀ e ∈ certRowsW_18_17_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 593), (18, 6, 1, 593), (18, 6, 2, 593), (18, 6, 3, 593), (18, 6, 4, 593),
   (18, 6, 5, 479)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c2_pass :
    ∀ e ∈ certRowsW_18_17_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 565), (18, 7, 1, 565), (18, 7, 2, 565), (18, 7, 3, 565), (18, 7, 4, 565),
   (18, 7, 5, 565), (18, 7, 6, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c3_pass :
    ∀ e ∈ certRowsW_18_17_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 528), (18, 8, 1, 528), (18, 8, 2, 528), (18, 8, 3, 528), (18, 8, 4, 528),
   (18, 8, 5, 528), (18, 8, 6, 528), (18, 8, 7, 437)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c4_pass :
    ∀ e ∈ certRowsW_18_17_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 482), (18, 9, 1, 482), (18, 9, 2, 482), (18, 9, 3, 482), (18, 9, 4, 482),
   (18, 9, 5, 482), (18, 9, 6, 482), (18, 9, 7, 482), (18, 9, 8, 400)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c5_pass :
    ∀ e ∈ certRowsW_18_17_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 429), (18, 10, 1, 429), (18, 10, 2, 429), (18, 10, 3, 429), (18, 10, 4, 429),
   (18, 10, 5, 429), (18, 10, 6, 429), (18, 10, 7, 429), (18, 10, 8, 429), (18, 10, 9, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c6_pass :
    ∀ e ∈ certRowsW_18_17_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 372), (18, 11, 1, 372), (18, 11, 2, 372), (18, 11, 3, 372), (18, 11, 4, 372),
   (18, 11, 5, 372), (18, 11, 6, 372), (18, 11, 7, 372), (18, 11, 8, 372), (18, 11, 9, 372),
   (18, 11, 10, 301)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c7_pass :
    ∀ e ∈ certRowsW_18_17_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 310), (18, 12, 1, 310), (18, 12, 2, 310), (18, 12, 3, 310), (18, 12, 4, 310),
   (18, 12, 5, 310), (18, 12, 6, 310), (18, 12, 7, 310), (18, 12, 8, 310), (18, 12, 9, 310),
   (18, 12, 10, 310), (18, 12, 11, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c8_pass :
    ∀ e ∈ certRowsW_18_17_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 246), (18, 13, 1, 246), (18, 13, 2, 246), (18, 13, 3, 246), (18, 13, 4, 246),
   (18, 13, 5, 246), (18, 13, 6, 246), (18, 13, 7, 246), (18, 13, 8, 246), (18, 13, 9, 246),
   (18, 13, 10, 246), (18, 13, 11, 246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c9_pass :
    ∀ e ∈ certRowsW_18_17_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c10_pass :
    ∀ e ∈ certRowsW_18_17_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 181), (18, 14, 1, 181), (18, 14, 2, 181), (18, 14, 3, 181), (18, 14, 4, 181),
   (18, 14, 5, 181), (18, 14, 6, 181), (18, 14, 7, 181), (18, 14, 8, 181), (18, 14, 9, 181),
   (18, 14, 10, 181), (18, 14, 11, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c11_pass :
    ∀ e ∈ certRowsW_18_17_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 181), (18, 14, 13, 118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c12_pass :
    ∀ e ∈ certRowsW_18_17_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 96), (18, 15, 14, 53)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c13_pass :
    ∀ e ∈ certRowsW_18_17_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 37), (18, 16, 12, 32), (18, 16, 13, 25), (18, 16, 14, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_17_8_c14_pass :
    ∀ e ∈ certRowsW_18_17_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_35_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 583), (18, 3, 1, 583)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c0_pass :
    ∀ e ∈ certRowsW_18_35_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c0 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 604), (18, 4, 1, 604), (18, 4, 2, 604), (18, 4, 3, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c1_pass :
    ∀ e ∈ certRowsW_18_35_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c1 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 606), (18, 5, 1, 606), (18, 5, 2, 606), (18, 5, 3, 606), (18, 5, 4, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c2_pass :
    ∀ e ∈ certRowsW_18_35_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c2 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 591), (18, 6, 1, 591), (18, 6, 2, 591), (18, 6, 3, 591), (18, 6, 4, 591),
   (18, 6, 5, 478)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c3_pass :
    ∀ e ∈ certRowsW_18_35_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c3 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 564), (18, 7, 1, 564), (18, 7, 2, 564), (18, 7, 3, 564), (18, 7, 4, 564),
   (18, 7, 5, 564), (18, 7, 6, 463)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c4_pass :
    ∀ e ∈ certRowsW_18_35_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c4 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 527), (18, 8, 1, 527), (18, 8, 2, 527), (18, 8, 3, 527), (18, 8, 4, 527),
   (18, 8, 5, 527), (18, 8, 6, 527), (18, 8, 7, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c5_pass :
    ∀ e ∈ certRowsW_18_35_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c5 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 481), (18, 9, 1, 481), (18, 9, 2, 481), (18, 9, 3, 481), (18, 9, 4, 481),
   (18, 9, 5, 481), (18, 9, 6, 481), (18, 9, 7, 481), (18, 9, 8, 399)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c6_pass :
    ∀ e ∈ certRowsW_18_35_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c6 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 428), (18, 10, 1, 428), (18, 10, 2, 428), (18, 10, 3, 428), (18, 10, 4, 428),
   (18, 10, 5, 428), (18, 10, 6, 428), (18, 10, 7, 428), (18, 10, 8, 428), (18, 10, 9, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c7_pass :
    ∀ e ∈ certRowsW_18_35_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c7 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 370), (18, 11, 1, 370), (18, 11, 2, 370), (18, 11, 3, 370), (18, 11, 4, 370),
   (18, 11, 5, 370), (18, 11, 6, 370), (18, 11, 7, 370), (18, 11, 8, 370), (18, 11, 9, 370),
   (18, 11, 10, 300)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c8_pass :
    ∀ e ∈ certRowsW_18_35_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c8 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 309), (18, 12, 1, 309), (18, 12, 2, 309), (18, 12, 3, 309), (18, 12, 4, 309),
   (18, 12, 5, 309), (18, 12, 6, 309), (18, 12, 7, 309), (18, 12, 8, 309), (18, 12, 9, 309),
   (18, 12, 10, 309), (18, 12, 11, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c9_pass :
    ∀ e ∈ certRowsW_18_35_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c9 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 245), (18, 13, 1, 245), (18, 13, 2, 245), (18, 13, 3, 245), (18, 13, 4, 245),
   (18, 13, 5, 245), (18, 13, 6, 245), (18, 13, 7, 245), (18, 13, 8, 245), (18, 13, 9, 245),
   (18, 13, 10, 245), (18, 13, 11, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c10_pass :
    ∀ e ∈ certRowsW_18_35_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c10 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c11_pass :
    ∀ e ∈ certRowsW_18_35_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c11 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 180), (18, 14, 1, 180), (18, 14, 2, 180), (18, 14, 3, 180), (18, 14, 4, 180),
   (18, 14, 5, 180), (18, 14, 6, 180), (18, 14, 7, 180), (18, 14, 8, 180), (18, 14, 9, 180),
   (18, 14, 10, 180), (18, 14, 11, 180)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c12_pass :
    ∀ e ∈ certRowsW_18_35_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c12 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 180), (18, 14, 13, 117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c13_pass :
    ∀ e ∈ certRowsW_18_35_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c13 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 118), (18, 15, 1, 118), (18, 15, 2, 118), (18, 15, 3, 118), (18, 15, 4, 118),
   (18, 15, 5, 118), (18, 15, 6, 118), (18, 15, 7, 118), (18, 15, 8, 118), (18, 15, 9, 118),
   (18, 15, 10, 118), (18, 15, 11, 118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c14_pass :
    ∀ e ∈ certRowsW_18_35_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c14 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 118), (18, 15, 13, 95), (18, 15, 14, 52)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c15_pass :
    ∀ e ∈ certRowsW_18_35_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c15 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_35_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 36), (18, 16, 12, 31), (18, 16, 13, 24), (18, 16, 14, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_35_16_c16_pass :
    ∀ e ∈ certRowsW_18_35_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_35_16_c16 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 582), (18, 3, 1, 582)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c0_pass :
    ∀ e ∈ certRowsW_18_37_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 601), (18, 4, 1, 601), (18, 4, 2, 601), (18, 4, 3, 454)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c1_pass :
    ∀ e ∈ certRowsW_18_37_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 603), (18, 5, 1, 603), (18, 5, 2, 603), (18, 5, 3, 603), (18, 5, 4, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c2_pass :
    ∀ e ∈ certRowsW_18_37_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 589), (18, 6, 1, 589), (18, 6, 2, 589), (18, 6, 3, 589), (18, 6, 4, 589),
   (18, 6, 5, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c3_pass :
    ∀ e ∈ certRowsW_18_37_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 561), (18, 7, 1, 561), (18, 7, 2, 561), (18, 7, 3, 561), (18, 7, 4, 561),
   (18, 7, 5, 561), (18, 7, 6, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c4_pass :
    ∀ e ∈ certRowsW_18_37_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 524), (18, 8, 1, 524), (18, 8, 2, 524), (18, 8, 3, 524), (18, 8, 4, 524),
   (18, 8, 5, 524), (18, 8, 6, 524), (18, 8, 7, 433)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c5_pass :
    ∀ e ∈ certRowsW_18_37_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 478), (18, 9, 1, 478), (18, 9, 2, 478), (18, 9, 3, 478), (18, 9, 4, 478),
   (18, 9, 5, 478), (18, 9, 6, 478), (18, 9, 7, 478), (18, 9, 8, 396)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c6_pass :
    ∀ e ∈ certRowsW_18_37_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 426), (18, 10, 1, 426), (18, 10, 2, 426), (18, 10, 3, 426), (18, 10, 4, 426),
   (18, 10, 5, 426), (18, 10, 6, 426), (18, 10, 7, 426), (18, 10, 8, 426), (18, 10, 9, 350)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c7_pass :
    ∀ e ∈ certRowsW_18_37_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 368), (18, 11, 1, 368), (18, 11, 2, 368), (18, 11, 3, 368), (18, 11, 4, 368),
   (18, 11, 5, 368), (18, 11, 6, 368), (18, 11, 7, 368), (18, 11, 8, 368), (18, 11, 9, 368),
   (18, 11, 10, 298)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c8_pass :
    ∀ e ∈ certRowsW_18_37_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 307), (18, 12, 1, 307), (18, 12, 2, 307), (18, 12, 3, 307), (18, 12, 4, 307),
   (18, 12, 5, 307), (18, 12, 6, 307), (18, 12, 7, 307), (18, 12, 8, 307), (18, 12, 9, 307),
   (18, 12, 10, 307), (18, 12, 11, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c9_pass :
    ∀ e ∈ certRowsW_18_37_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 243), (18, 13, 1, 243), (18, 13, 2, 243), (18, 13, 3, 243), (18, 13, 4, 243),
   (18, 13, 5, 243), (18, 13, 6, 243), (18, 13, 7, 243), (18, 13, 8, 243), (18, 13, 9, 243),
   (18, 13, 10, 243), (18, 13, 11, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c10_pass :
    ∀ e ∈ certRowsW_18_37_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c11_pass :
    ∀ e ∈ certRowsW_18_37_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 179), (18, 14, 1, 179), (18, 14, 2, 179), (18, 14, 3, 179), (18, 14, 4, 179),
   (18, 14, 5, 179), (18, 14, 6, 179), (18, 14, 7, 179), (18, 14, 8, 179), (18, 14, 9, 179),
   (18, 14, 10, 179), (18, 14, 11, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c12_pass :
    ∀ e ∈ certRowsW_18_37_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 179), (18, 14, 13, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c13_pass :
    ∀ e ∈ certRowsW_18_37_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 116), (18, 15, 1, 116), (18, 15, 2, 116), (18, 15, 3, 116), (18, 15, 4, 116),
   (18, 15, 5, 116), (18, 15, 6, 116), (18, 15, 7, 116), (18, 15, 8, 116), (18, 15, 9, 116),
   (18, 15, 10, 116), (18, 15, 11, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c14_pass :
    ∀ e ∈ certRowsW_18_37_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 116), (18, 15, 13, 94), (18, 15, 14, 51)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c15_pass :
    ∀ e ∈ certRowsW_18_37_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c15 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_37_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 35), (18, 16, 13, 23), (18, 16, 14, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_37_16_c16_pass :
    ∀ e ∈ certRowsW_18_37_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_37_16_c16 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_18_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 600), (18, 4, 1, 600), (18, 4, 2, 600)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c0_pass :
    ∀ e ∈ certRowsW_18_19_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 602), (18, 5, 1, 602), (18, 5, 2, 602), (18, 5, 3, 602), (18, 5, 4, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c1_pass :
    ∀ e ∈ certRowsW_18_19_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 587), (18, 6, 1, 587), (18, 6, 2, 587), (18, 6, 3, 587), (18, 6, 4, 587),
   (18, 6, 5, 474)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c2_pass :
    ∀ e ∈ certRowsW_18_19_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 560), (18, 7, 1, 560), (18, 7, 2, 560), (18, 7, 3, 560), (18, 7, 4, 560),
   (18, 7, 5, 560), (18, 7, 6, 459)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c3_pass :
    ∀ e ∈ certRowsW_18_19_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 523), (18, 8, 1, 523), (18, 8, 2, 523), (18, 8, 3, 523), (18, 8, 4, 523),
   (18, 8, 5, 523), (18, 8, 6, 523), (18, 8, 7, 432)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c4_pass :
    ∀ e ∈ certRowsW_18_19_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 477), (18, 9, 1, 477), (18, 9, 2, 477), (18, 9, 3, 477), (18, 9, 4, 477),
   (18, 9, 5, 477), (18, 9, 6, 477), (18, 9, 7, 477), (18, 9, 8, 395)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c5_pass :
    ∀ e ∈ certRowsW_18_19_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 425), (18, 10, 1, 425), (18, 10, 2, 425), (18, 10, 3, 425), (18, 10, 4, 425),
   (18, 10, 5, 425), (18, 10, 6, 425), (18, 10, 7, 425), (18, 10, 8, 425), (18, 10, 9, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c6_pass :
    ∀ e ∈ certRowsW_18_19_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 367), (18, 11, 1, 367), (18, 11, 2, 367), (18, 11, 3, 367), (18, 11, 4, 367),
   (18, 11, 5, 367), (18, 11, 6, 367), (18, 11, 7, 367), (18, 11, 8, 367), (18, 11, 9, 367),
   (18, 11, 10, 297)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c7_pass :
    ∀ e ∈ certRowsW_18_19_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 306), (18, 12, 1, 306), (18, 12, 2, 306), (18, 12, 3, 306), (18, 12, 4, 306),
   (18, 12, 5, 306), (18, 12, 6, 306), (18, 12, 7, 306), (18, 12, 8, 306), (18, 12, 9, 306),
   (18, 12, 10, 306), (18, 12, 11, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c8_pass :
    ∀ e ∈ certRowsW_18_19_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 242), (18, 13, 1, 242), (18, 13, 2, 242), (18, 13, 3, 242), (18, 13, 4, 242),
   (18, 13, 5, 242), (18, 13, 6, 242), (18, 13, 7, 242), (18, 13, 8, 242), (18, 13, 9, 242),
   (18, 13, 10, 242), (18, 13, 11, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c9_pass :
    ∀ e ∈ certRowsW_18_19_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c10_pass :
    ∀ e ∈ certRowsW_18_19_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 178), (18, 14, 1, 178), (18, 14, 2, 178), (18, 14, 3, 178), (18, 14, 4, 178),
   (18, 14, 5, 178), (18, 14, 6, 178), (18, 14, 7, 178), (18, 14, 8, 178), (18, 14, 9, 178),
   (18, 14, 10, 178), (18, 14, 11, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c11_pass :
    ∀ e ∈ certRowsW_18_19_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 178), (18, 14, 13, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c12_pass :
    ∀ e ∈ certRowsW_18_19_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 115), (18, 15, 1, 115), (18, 15, 2, 115), (18, 15, 3, 115), (18, 15, 4, 115),
   (18, 15, 5, 115), (18, 15, 6, 115), (18, 15, 7, 115), (18, 15, 8, 115), (18, 15, 9, 115),
   (18, 15, 10, 115), (18, 15, 11, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c13_pass :
    ∀ e ∈ certRowsW_18_19_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 115), (18, 15, 13, 93), (18, 15, 14, 50)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c14_pass :
    ∀ e ∈ certRowsW_18_19_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c14 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_19_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 34), (18, 16, 12, 30), (18, 16, 13, 22), (18, 16, 14, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_19_8_c15_pass :
    ∀ e ∈ certRowsW_18_19_8_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c15 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 581), (18, 3, 1, 581)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c0_pass :
    ∀ e ∈ certRowsW_18_5_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 598), (18, 4, 1, 598), (18, 4, 2, 598), (18, 4, 3, 453)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c1_pass :
    ∀ e ∈ certRowsW_18_5_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 599), (18, 5, 1, 599), (18, 5, 2, 599), (18, 5, 3, 599), (18, 5, 4, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c2_pass :
    ∀ e ∈ certRowsW_18_5_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 585), (18, 6, 1, 585), (18, 6, 2, 585), (18, 6, 3, 585), (18, 6, 4, 585),
   (18, 6, 5, 471)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c3_pass :
    ∀ e ∈ certRowsW_18_5_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 558), (18, 7, 1, 558), (18, 7, 2, 558), (18, 7, 3, 558), (18, 7, 4, 558),
   (18, 7, 5, 558), (18, 7, 6, 457)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c4_pass :
    ∀ e ∈ certRowsW_18_5_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 520), (18, 8, 1, 520), (18, 8, 2, 520), (18, 8, 3, 520), (18, 8, 4, 520),
   (18, 8, 5, 520), (18, 8, 6, 520), (18, 8, 7, 430)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c5_pass :
    ∀ e ∈ certRowsW_18_5_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 475), (18, 9, 1, 475), (18, 9, 2, 475), (18, 9, 3, 475), (18, 9, 4, 475),
   (18, 9, 5, 475), (18, 9, 6, 475), (18, 9, 7, 475), (18, 9, 8, 392)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c6_pass :
    ∀ e ∈ certRowsW_18_5_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 422), (18, 10, 1, 422), (18, 10, 2, 422), (18, 10, 3, 422), (18, 10, 4, 422),
   (18, 10, 5, 422), (18, 10, 6, 422), (18, 10, 7, 422), (18, 10, 8, 422), (18, 10, 9, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c7_pass :
    ∀ e ∈ certRowsW_18_5_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 365), (18, 11, 1, 365), (18, 11, 2, 365), (18, 11, 3, 365), (18, 11, 4, 365),
   (18, 11, 5, 365), (18, 11, 6, 365), (18, 11, 7, 365), (18, 11, 8, 365), (18, 11, 9, 365),
   (18, 11, 10, 294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c8_pass :
    ∀ e ∈ certRowsW_18_5_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 304), (18, 12, 1, 304), (18, 12, 2, 304), (18, 12, 3, 304), (18, 12, 4, 304),
   (18, 12, 5, 304), (18, 12, 6, 304), (18, 12, 7, 304), (18, 12, 8, 304), (18, 12, 9, 304),
   (18, 12, 10, 304), (18, 12, 11, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c9_pass :
    ∀ e ∈ certRowsW_18_5_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 240), (18, 13, 1, 240), (18, 13, 2, 240), (18, 13, 3, 240), (18, 13, 4, 240),
   (18, 13, 5, 240), (18, 13, 6, 240), (18, 13, 7, 240), (18, 13, 8, 240), (18, 13, 9, 240),
   (18, 13, 10, 240), (18, 13, 11, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c10_pass :
    ∀ e ∈ certRowsW_18_5_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c11_pass :
    ∀ e ∈ certRowsW_18_5_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 13, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c12_pass :
    ∀ e ∈ certRowsW_18_5_2_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 92)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c13_pass :
    ∀ e ∈ certRowsW_18_5_2_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_5_2_c14_pass :
    ∀ e ∈ certRowsW_18_5_2_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_41_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 597), (18, 4, 1, 597), (18, 4, 2, 597)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c0_pass :
    ∀ e ∈ certRowsW_18_41_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c0 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 598), (18, 5, 1, 598), (18, 5, 2, 598), (18, 5, 3, 598), (18, 5, 4, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c1_pass :
    ∀ e ∈ certRowsW_18_41_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c1 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 584), (18, 6, 1, 584), (18, 6, 2, 584), (18, 6, 3, 584), (18, 6, 4, 584),
   (18, 6, 5, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c2_pass :
    ∀ e ∈ certRowsW_18_41_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c2 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 557), (18, 7, 1, 557), (18, 7, 2, 557), (18, 7, 3, 557), (18, 7, 4, 557),
   (18, 7, 5, 557), (18, 7, 6, 456)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c3_pass :
    ∀ e ∈ certRowsW_18_41_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c3 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 519), (18, 8, 1, 519), (18, 8, 2, 519), (18, 8, 3, 519), (18, 8, 4, 519),
   (18, 8, 5, 519), (18, 8, 6, 519), (18, 8, 7, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c4_pass :
    ∀ e ∈ certRowsW_18_41_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c4 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 474), (18, 9, 1, 474), (18, 9, 2, 474), (18, 9, 3, 474), (18, 9, 4, 474),
   (18, 9, 5, 474), (18, 9, 6, 474), (18, 9, 7, 474), (18, 9, 8, 391)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c5_pass :
    ∀ e ∈ certRowsW_18_41_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c5 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 421), (18, 10, 1, 421), (18, 10, 2, 421), (18, 10, 3, 421), (18, 10, 4, 421),
   (18, 10, 5, 421), (18, 10, 6, 421), (18, 10, 7, 421), (18, 10, 8, 421), (18, 10, 9, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c6_pass :
    ∀ e ∈ certRowsW_18_41_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c6 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 364), (18, 11, 1, 364), (18, 11, 2, 364), (18, 11, 3, 364), (18, 11, 4, 364),
   (18, 11, 5, 364), (18, 11, 6, 364), (18, 11, 7, 364), (18, 11, 8, 364), (18, 11, 9, 364),
   (18, 11, 10, 293)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c7_pass :
    ∀ e ∈ certRowsW_18_41_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c7 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 303), (18, 12, 1, 303), (18, 12, 2, 303), (18, 12, 3, 303), (18, 12, 4, 303),
   (18, 12, 5, 303), (18, 12, 6, 303), (18, 12, 7, 303), (18, 12, 8, 303), (18, 12, 9, 303),
   (18, 12, 10, 303), (18, 12, 11, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c8_pass :
    ∀ e ∈ certRowsW_18_41_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c8 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c9_pass :
    ∀ e ∈ certRowsW_18_41_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c9 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 176), (18, 14, 1, 176), (18, 14, 2, 176), (18, 14, 3, 176), (18, 14, 4, 176),
   (18, 14, 5, 176), (18, 14, 6, 176), (18, 14, 7, 176), (18, 14, 8, 176), (18, 14, 9, 176),
   (18, 14, 10, 176), (18, 14, 11, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c10_pass :
    ∀ e ∈ certRowsW_18_41_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c10 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c11_pass :
    ∀ e ∈ certRowsW_18_41_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c11 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 114), (18, 15, 1, 114), (18, 15, 2, 114), (18, 15, 3, 114), (18, 15, 4, 114),
   (18, 15, 5, 114), (18, 15, 6, 114), (18, 15, 7, 114), (18, 15, 8, 114), (18, 15, 9, 114),
   (18, 15, 10, 114), (18, 15, 11, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c12_pass :
    ∀ e ∈ certRowsW_18_41_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c12 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 114), (18, 15, 14, 48)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c13_pass :
    ∀ e ∈ certRowsW_18_41_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c13 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_41_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 37), (18, 16, 13, 21), (18, 16, 14, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_41_16_c14_pass :
    ∀ e ∈ certRowsW_18_41_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_41_16_c14 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_18_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 595), (18, 4, 1, 595), (18, 4, 2, 595)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c0_pass :
    ∀ e ∈ certRowsW_18_21_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 597), (18, 5, 1, 597), (18, 5, 2, 597), (18, 5, 3, 597), (18, 5, 4, 467)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c1_pass :
    ∀ e ∈ certRowsW_18_21_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 583), (18, 6, 1, 583), (18, 6, 2, 583), (18, 6, 3, 583), (18, 6, 4, 583),
   (18, 6, 5, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c2_pass :
    ∀ e ∈ certRowsW_18_21_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 555), (18, 7, 1, 555), (18, 7, 2, 555), (18, 7, 3, 555), (18, 7, 4, 555),
   (18, 7, 5, 555), (18, 7, 6, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c3_pass :
    ∀ e ∈ certRowsW_18_21_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 518), (18, 8, 1, 518), (18, 8, 2, 518), (18, 8, 3, 518), (18, 8, 4, 518),
   (18, 8, 5, 518), (18, 8, 6, 518), (18, 8, 7, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c4_pass :
    ∀ e ∈ certRowsW_18_21_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 472), (18, 9, 1, 472), (18, 9, 2, 472), (18, 9, 3, 472), (18, 9, 4, 472),
   (18, 9, 5, 472), (18, 9, 6, 472), (18, 9, 7, 472), (18, 9, 8, 390)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c5_pass :
    ∀ e ∈ certRowsW_18_21_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 420), (18, 10, 1, 420), (18, 10, 2, 420), (18, 10, 3, 420), (18, 10, 4, 420),
   (18, 10, 5, 420), (18, 10, 6, 420), (18, 10, 7, 420), (18, 10, 8, 420), (18, 10, 9, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c6_pass :
    ∀ e ∈ certRowsW_18_21_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 363), (18, 11, 1, 363), (18, 11, 2, 363), (18, 11, 3, 363), (18, 11, 4, 363),
   (18, 11, 5, 363), (18, 11, 6, 363), (18, 11, 7, 363), (18, 11, 8, 363), (18, 11, 9, 363),
   (18, 11, 10, 292)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c7_pass :
    ∀ e ∈ certRowsW_18_21_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 302), (18, 12, 1, 302), (18, 12, 2, 302), (18, 12, 3, 302), (18, 12, 4, 302),
   (18, 12, 5, 302), (18, 12, 6, 302), (18, 12, 7, 302), (18, 12, 8, 302), (18, 12, 9, 302),
   (18, 12, 10, 302), (18, 12, 11, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c8_pass :
    ∀ e ∈ certRowsW_18_21_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 239), (18, 13, 1, 239), (18, 13, 2, 239), (18, 13, 3, 239), (18, 13, 4, 239),
   (18, 13, 5, 239), (18, 13, 6, 239), (18, 13, 7, 239), (18, 13, 8, 239), (18, 13, 9, 239),
   (18, 13, 10, 239), (18, 13, 11, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c9_pass :
    ∀ e ∈ certRowsW_18_21_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c9 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c10_pass :
    ∀ e ∈ certRowsW_18_21_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c10 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 175), (18, 14, 1, 175), (18, 14, 2, 175), (18, 14, 3, 175), (18, 14, 4, 175),
   (18, 14, 5, 175), (18, 14, 6, 175), (18, 14, 7, 175), (18, 14, 8, 175), (18, 14, 9, 175),
   (18, 14, 10, 175), (18, 14, 11, 175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c11_pass :
    ∀ e ∈ certRowsW_18_21_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c11 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 175), (18, 14, 13, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c12_pass :
    ∀ e ∈ certRowsW_18_21_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c12 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 91), (18, 15, 14, 47)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c13_pass :
    ∀ e ∈ certRowsW_18_21_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c13 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_21_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 33), (18, 16, 12, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_21_8_c14_pass :
    ∀ e ∈ certRowsW_18_21_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_21_8_c14 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_18_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 594), (18, 4, 1, 594), (18, 4, 2, 594)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c0_pass :
    ∀ e ∈ certRowsW_18_43_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 596), (18, 5, 1, 596), (18, 5, 2, 596), (18, 5, 3, 596), (18, 5, 4, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c1_pass :
    ∀ e ∈ certRowsW_18_43_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 581), (18, 6, 1, 581), (18, 6, 2, 581), (18, 6, 3, 581), (18, 6, 4, 581),
   (18, 6, 5, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c2_pass :
    ∀ e ∈ certRowsW_18_43_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 554), (18, 7, 1, 554), (18, 7, 2, 554), (18, 7, 3, 554), (18, 7, 4, 554),
   (18, 7, 5, 554), (18, 7, 6, 453)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c3_pass :
    ∀ e ∈ certRowsW_18_43_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 517), (18, 8, 1, 517), (18, 8, 2, 517), (18, 8, 3, 517), (18, 8, 4, 517),
   (18, 8, 5, 517), (18, 8, 6, 517), (18, 8, 7, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c4_pass :
    ∀ e ∈ certRowsW_18_43_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 471), (18, 9, 1, 471), (18, 9, 2, 471), (18, 9, 3, 471), (18, 9, 4, 471),
   (18, 9, 5, 471), (18, 9, 6, 471), (18, 9, 7, 471), (18, 9, 8, 389)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c5_pass :
    ∀ e ∈ certRowsW_18_43_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 419), (18, 10, 1, 419), (18, 10, 2, 419), (18, 10, 3, 419), (18, 10, 4, 419),
   (18, 10, 5, 419), (18, 10, 6, 419), (18, 10, 7, 419), (18, 10, 8, 419), (18, 10, 9, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c6_pass :
    ∀ e ∈ certRowsW_18_43_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 362), (18, 11, 1, 362), (18, 11, 2, 362), (18, 11, 3, 362), (18, 11, 4, 362),
   (18, 11, 5, 362), (18, 11, 6, 362), (18, 11, 7, 362), (18, 11, 8, 362), (18, 11, 9, 362),
   (18, 11, 10, 291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c7_pass :
    ∀ e ∈ certRowsW_18_43_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 301), (18, 12, 1, 301), (18, 12, 2, 301), (18, 12, 3, 301), (18, 12, 4, 301),
   (18, 12, 5, 301), (18, 12, 6, 301), (18, 12, 7, 301), (18, 12, 8, 301), (18, 12, 9, 301),
   (18, 12, 10, 301), (18, 12, 11, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c8_pass :
    ∀ e ∈ certRowsW_18_43_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c8 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 238), (18, 13, 1, 238), (18, 13, 2, 238), (18, 13, 3, 238), (18, 13, 4, 238),
   (18, 13, 5, 238), (18, 13, 6, 238), (18, 13, 7, 238), (18, 13, 8, 238), (18, 13, 9, 238),
   (18, 13, 10, 238), (18, 13, 11, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c9_pass :
    ∀ e ∈ certRowsW_18_43_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c9 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c10_pass :
    ∀ e ∈ certRowsW_18_43_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c10 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 174), (18, 14, 1, 174), (18, 14, 2, 174), (18, 14, 3, 174), (18, 14, 4, 174),
   (18, 14, 5, 174), (18, 14, 6, 174), (18, 14, 7, 174), (18, 14, 8, 174), (18, 14, 9, 174),
   (18, 14, 10, 174), (18, 14, 11, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c11_pass :
    ∀ e ∈ certRowsW_18_43_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c11 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 174), (18, 14, 13, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c12_pass :
    ∀ e ∈ certRowsW_18_43_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c12 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 113), (18, 15, 1, 113), (18, 15, 2, 113), (18, 15, 3, 113), (18, 15, 4, 113),
   (18, 15, 5, 113), (18, 15, 6, 113), (18, 15, 7, 113), (18, 15, 8, 113), (18, 15, 9, 113),
   (18, 15, 10, 113), (18, 15, 11, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c13_pass :
    ∀ e ∈ certRowsW_18_43_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c13 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 113), (18, 15, 13, 90), (18, 15, 14, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c14_pass :
    ∀ e ∈ certRowsW_18_43_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c14 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_43_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 36), (18, 16, 13, 20), (18, 16, 14, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_43_16_c15_pass :
    ∀ e ∈ certRowsW_18_43_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c15 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 593), (18, 4, 1, 593), (18, 4, 2, 593)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c0_pass :
    ∀ e ∈ certRowsW_18_11_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 595), (18, 5, 1, 595), (18, 5, 2, 595), (18, 5, 3, 595), (18, 5, 4, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c1_pass :
    ∀ e ∈ certRowsW_18_11_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 580), (18, 6, 1, 580), (18, 6, 2, 580), (18, 6, 3, 580), (18, 6, 4, 580),
   (18, 6, 5, 467)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c2_pass :
    ∀ e ∈ certRowsW_18_11_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 553), (18, 7, 1, 553), (18, 7, 2, 553), (18, 7, 3, 553), (18, 7, 4, 553),
   (18, 7, 5, 553), (18, 7, 6, 452)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c3_pass :
    ∀ e ∈ certRowsW_18_11_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 516), (18, 8, 1, 516), (18, 8, 2, 516), (18, 8, 3, 516), (18, 8, 4, 516),
   (18, 8, 5, 516), (18, 8, 6, 516), (18, 8, 7, 425)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c4_pass :
    ∀ e ∈ certRowsW_18_11_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 470), (18, 9, 1, 470), (18, 9, 2, 470), (18, 9, 3, 470), (18, 9, 4, 470),
   (18, 9, 5, 470), (18, 9, 6, 470), (18, 9, 7, 470), (18, 9, 8, 388)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c5_pass :
    ∀ e ∈ certRowsW_18_11_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 418), (18, 10, 1, 418), (18, 10, 2, 418), (18, 10, 3, 418), (18, 10, 4, 418),
   (18, 10, 5, 418), (18, 10, 6, 418), (18, 10, 7, 418), (18, 10, 8, 418), (18, 10, 9, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c6_pass :
    ∀ e ∈ certRowsW_18_11_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 361), (18, 11, 1, 361), (18, 11, 2, 361), (18, 11, 3, 361), (18, 11, 4, 361),
   (18, 11, 5, 361), (18, 11, 6, 361), (18, 11, 7, 361), (18, 11, 8, 361), (18, 11, 9, 361),
   (18, 11, 10, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c7_pass :
    ∀ e ∈ certRowsW_18_11_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 300), (18, 12, 1, 300), (18, 12, 2, 300), (18, 12, 3, 300), (18, 12, 4, 300),
   (18, 12, 5, 300), (18, 12, 6, 300), (18, 12, 7, 300), (18, 12, 8, 300), (18, 12, 9, 300),
   (18, 12, 10, 300), (18, 12, 11, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c8_pass :
    ∀ e ∈ certRowsW_18_11_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 237), (18, 13, 1, 237), (18, 13, 2, 237), (18, 13, 3, 237), (18, 13, 4, 237),
   (18, 13, 5, 237), (18, 13, 6, 237), (18, 13, 7, 237), (18, 13, 8, 237), (18, 13, 9, 237),
   (18, 13, 10, 237), (18, 13, 11, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c9_pass :
    ∀ e ∈ certRowsW_18_11_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c10_pass :
    ∀ e ∈ certRowsW_18_11_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 13, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c11_pass :
    ∀ e ∈ certRowsW_18_11_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 112), (18, 15, 1, 112), (18, 15, 2, 112), (18, 15, 3, 112), (18, 15, 4, 112),
   (18, 15, 5, 112), (18, 15, 6, 112), (18, 15, 7, 112), (18, 15, 8, 112), (18, 15, 9, 112),
   (18, 15, 10, 112), (18, 15, 11, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c12_pass :
    ∀ e ∈ certRowsW_18_11_4_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c13_pass :
    ∀ e ∈ certRowsW_18_11_4_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 32), (18, 16, 12, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_4_c14_pass :
    ∀ e ∈ certRowsW_18_11_4_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 592), (18, 4, 1, 592), (18, 4, 2, 592)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c0_pass :
    ∀ e ∈ certRowsW_18_45_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 594), (18, 5, 1, 594), (18, 5, 2, 594), (18, 5, 3, 594), (18, 5, 4, 464)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c1_pass :
    ∀ e ∈ certRowsW_18_45_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 579), (18, 6, 1, 579), (18, 6, 2, 579), (18, 6, 3, 579), (18, 6, 4, 579),
   (18, 6, 5, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c2_pass :
    ∀ e ∈ certRowsW_18_45_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 552), (18, 7, 1, 552), (18, 7, 2, 552), (18, 7, 3, 552), (18, 7, 4, 552),
   (18, 7, 5, 552), (18, 7, 6, 451)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c3_pass :
    ∀ e ∈ certRowsW_18_45_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 515), (18, 8, 1, 515), (18, 8, 2, 515), (18, 8, 3, 515), (18, 8, 4, 515),
   (18, 8, 5, 515), (18, 8, 6, 515), (18, 8, 7, 424)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c4_pass :
    ∀ e ∈ certRowsW_18_45_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 469), (18, 9, 1, 469), (18, 9, 2, 469), (18, 9, 3, 469), (18, 9, 4, 469),
   (18, 9, 5, 469), (18, 9, 6, 469), (18, 9, 7, 469), (18, 9, 8, 387)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c5_pass :
    ∀ e ∈ certRowsW_18_45_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 417), (18, 10, 1, 417), (18, 10, 2, 417), (18, 10, 3, 417), (18, 10, 4, 417),
   (18, 10, 5, 417), (18, 10, 6, 417), (18, 10, 7, 417), (18, 10, 8, 417), (18, 10, 9, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c6_pass :
    ∀ e ∈ certRowsW_18_45_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 360), (18, 11, 1, 360), (18, 11, 2, 360), (18, 11, 3, 360), (18, 11, 4, 360),
   (18, 11, 5, 360), (18, 11, 6, 360), (18, 11, 7, 360), (18, 11, 8, 360), (18, 11, 9, 360),
   (18, 11, 10, 289)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c7_pass :
    ∀ e ∈ certRowsW_18_45_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 299), (18, 12, 1, 299), (18, 12, 2, 299), (18, 12, 3, 299), (18, 12, 4, 299),
   (18, 12, 5, 299), (18, 12, 6, 299), (18, 12, 7, 299), (18, 12, 8, 299), (18, 12, 9, 299),
   (18, 12, 10, 299), (18, 12, 11, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c8_pass :
    ∀ e ∈ certRowsW_18_45_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c9_pass :
    ∀ e ∈ certRowsW_18_45_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 173), (18, 14, 1, 173), (18, 14, 2, 173), (18, 14, 3, 173), (18, 14, 4, 173),
   (18, 14, 5, 173), (18, 14, 6, 173), (18, 14, 7, 173), (18, 14, 8, 173), (18, 14, 9, 173),
   (18, 14, 10, 173), (18, 14, 11, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c10_pass :
    ∀ e ∈ certRowsW_18_45_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c10 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c11_pass :
    ∀ e ∈ certRowsW_18_45_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c11 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 89), (18, 15, 14, 45)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c12_pass :
    ∀ e ∈ certRowsW_18_45_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c12 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 35), (18, 16, 13, 19), (18, 16, 14, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_45_16_c13_pass :
    ∀ e ∈ certRowsW_18_45_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c13 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 593), (18, 5, 1, 593), (18, 5, 2, 593), (18, 5, 3, 593)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c0_pass :
    ∀ e ∈ certRowsW_18_23_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 578), (18, 6, 1, 578), (18, 6, 2, 578), (18, 6, 3, 578), (18, 6, 4, 578),
   (18, 6, 5, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c1_pass :
    ∀ e ∈ certRowsW_18_23_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 551), (18, 7, 1, 551), (18, 7, 2, 551), (18, 7, 3, 551), (18, 7, 4, 551),
   (18, 7, 5, 551), (18, 7, 6, 450)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c2_pass :
    ∀ e ∈ certRowsW_18_23_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 514), (18, 8, 1, 514), (18, 8, 2, 514), (18, 8, 3, 514), (18, 8, 4, 514),
   (18, 8, 5, 514), (18, 8, 6, 514), (18, 8, 7, 423)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c3_pass :
    ∀ e ∈ certRowsW_18_23_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 468), (18, 9, 1, 468), (18, 9, 2, 468), (18, 9, 3, 468), (18, 9, 4, 468),
   (18, 9, 5, 468), (18, 9, 6, 468), (18, 9, 7, 468), (18, 9, 8, 386)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c4_pass :
    ∀ e ∈ certRowsW_18_23_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 416), (18, 10, 1, 416), (18, 10, 2, 416), (18, 10, 3, 416), (18, 10, 4, 416),
   (18, 10, 5, 416), (18, 10, 6, 416), (18, 10, 7, 416), (18, 10, 8, 416), (18, 10, 9, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c5_pass :
    ∀ e ∈ certRowsW_18_23_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 359), (18, 11, 1, 359), (18, 11, 2, 359), (18, 11, 3, 359), (18, 11, 4, 359),
   (18, 11, 5, 359), (18, 11, 6, 359), (18, 11, 7, 359), (18, 11, 8, 359), (18, 11, 9, 359),
   (18, 11, 10, 288)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c6_pass :
    ∀ e ∈ certRowsW_18_23_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 11, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c7_pass :
    ∀ e ∈ certRowsW_18_23_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 236), (18, 13, 1, 236), (18, 13, 2, 236), (18, 13, 3, 236), (18, 13, 4, 236),
   (18, 13, 5, 236), (18, 13, 6, 236), (18, 13, 7, 236), (18, 13, 8, 236), (18, 13, 9, 236),
   (18, 13, 10, 236), (18, 13, 11, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c8_pass :
    ∀ e ∈ certRowsW_18_23_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 13, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c9_pass :
    ∀ e ∈ certRowsW_18_23_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_23_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 31), (18, 16, 12, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_23_8_c10_pass :
    ∀ e ∈ certRowsW_18_23_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 580), (18, 3, 1, 580)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c0_pass :
    ∀ e ∈ certRowsW_18_47_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 591), (18, 4, 1, 591), (18, 4, 2, 591), (18, 4, 3, 452)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c1_pass :
    ∀ e ∈ certRowsW_18_47_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 592), (18, 5, 1, 592), (18, 5, 2, 592), (18, 5, 3, 592), (18, 5, 4, 463)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c2_pass :
    ∀ e ∈ certRowsW_18_47_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 577), (18, 6, 1, 577), (18, 6, 2, 577), (18, 6, 3, 577), (18, 6, 4, 577),
   (18, 6, 5, 464)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c3_pass :
    ∀ e ∈ certRowsW_18_47_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 550), (18, 7, 1, 550), (18, 7, 2, 550), (18, 7, 3, 550), (18, 7, 4, 550),
   (18, 7, 5, 550), (18, 7, 6, 449)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c4_pass :
    ∀ e ∈ certRowsW_18_47_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 513), (18, 8, 1, 513), (18, 8, 2, 513), (18, 8, 3, 513), (18, 8, 4, 513),
   (18, 8, 5, 513), (18, 8, 6, 513), (18, 8, 7, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c5_pass :
    ∀ e ∈ certRowsW_18_47_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 467), (18, 9, 1, 467), (18, 9, 2, 467), (18, 9, 3, 467), (18, 9, 4, 467),
   (18, 9, 5, 467), (18, 9, 6, 467), (18, 9, 7, 467), (18, 9, 8, 385)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c6_pass :
    ∀ e ∈ certRowsW_18_47_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 415), (18, 10, 1, 415), (18, 10, 2, 415), (18, 10, 3, 415), (18, 10, 4, 415),
   (18, 10, 5, 415), (18, 10, 6, 415), (18, 10, 7, 415), (18, 10, 8, 415), (18, 10, 9, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c7_pass :
    ∀ e ∈ certRowsW_18_47_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c7 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 358), (18, 11, 1, 358), (18, 11, 2, 358), (18, 11, 3, 358), (18, 11, 4, 358),
   (18, 11, 5, 358), (18, 11, 6, 358), (18, 11, 7, 358), (18, 11, 8, 358), (18, 11, 9, 358),
   (18, 11, 10, 287)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c8_pass :
    ∀ e ∈ certRowsW_18_47_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c8 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 298), (18, 12, 1, 298), (18, 12, 2, 298), (18, 12, 3, 298), (18, 12, 4, 298),
   (18, 12, 5, 298), (18, 12, 6, 298), (18, 12, 7, 298), (18, 12, 8, 298), (18, 12, 9, 298),
   (18, 12, 10, 298), (18, 12, 11, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c9_pass :
    ∀ e ∈ certRowsW_18_47_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c9 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 235), (18, 13, 1, 235), (18, 13, 2, 235), (18, 13, 3, 235), (18, 13, 4, 235),
   (18, 13, 5, 235), (18, 13, 6, 235), (18, 13, 7, 235), (18, 13, 8, 235), (18, 13, 9, 235),
   (18, 13, 10, 235), (18, 13, 11, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c10_pass :
    ∀ e ∈ certRowsW_18_47_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c10 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c11_pass :
    ∀ e ∈ certRowsW_18_47_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c11 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 172), (18, 14, 1, 172), (18, 14, 2, 172), (18, 14, 3, 172), (18, 14, 4, 172),
   (18, 14, 5, 172), (18, 14, 6, 172), (18, 14, 7, 172), (18, 14, 8, 172), (18, 14, 9, 172),
   (18, 14, 10, 172), (18, 14, 11, 172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c12_pass :
    ∀ e ∈ certRowsW_18_47_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c12 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 172), (18, 14, 13, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c13_pass :
    ∀ e ∈ certRowsW_18_47_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c13 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 111), (18, 15, 1, 111), (18, 15, 2, 111), (18, 15, 3, 111), (18, 15, 4, 111),
   (18, 15, 5, 111), (18, 15, 6, 111), (18, 15, 7, 111), (18, 15, 8, 111), (18, 15, 9, 111),
   (18, 15, 10, 111), (18, 15, 11, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c14_pass :
    ∀ e ∈ certRowsW_18_47_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c14 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 111), (18, 15, 13, 88), (18, 15, 14, 44)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c15_pass :
    ∀ e ∈ certRowsW_18_47_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c15 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_47_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 37)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_47_16_c16_pass :
    ∀ e ∈ certRowsW_18_47_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c16 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 590), (18, 4, 1, 590), (18, 4, 2, 590)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c0_pass :
    ∀ e ∈ certRowsW_18_3_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 590), (18, 5, 1, 590), (18, 5, 2, 590), (18, 5, 3, 590), (18, 5, 4, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c1_pass :
    ∀ e ∈ certRowsW_18_3_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 576), (18, 6, 1, 576), (18, 6, 2, 576), (18, 6, 3, 576), (18, 6, 4, 576),
   (18, 6, 5, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c2_pass :
    ∀ e ∈ certRowsW_18_3_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 549), (18, 7, 1, 549), (18, 7, 2, 549), (18, 7, 3, 549), (18, 7, 4, 549),
   (18, 7, 5, 549), (18, 7, 6, 448)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c3_pass :
    ∀ e ∈ certRowsW_18_3_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 512), (18, 8, 1, 512), (18, 8, 2, 512), (18, 8, 3, 512), (18, 8, 4, 512),
   (18, 8, 5, 512), (18, 8, 6, 512), (18, 8, 7, 421)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c4_pass :
    ∀ e ∈ certRowsW_18_3_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 466), (18, 9, 1, 466), (18, 9, 2, 466), (18, 9, 3, 466), (18, 9, 4, 466),
   (18, 9, 5, 466), (18, 9, 6, 466), (18, 9, 7, 466), (18, 9, 8, 384)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c5_pass :
    ∀ e ∈ certRowsW_18_3_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 414), (18, 10, 1, 414), (18, 10, 2, 414), (18, 10, 3, 414), (18, 10, 4, 414),
   (18, 10, 5, 414), (18, 10, 6, 414), (18, 10, 7, 414), (18, 10, 8, 414), (18, 10, 9, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c6_pass :
    ∀ e ∈ certRowsW_18_3_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 10, 286)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c7_pass :
    ∀ e ∈ certRowsW_18_3_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 297), (18, 12, 1, 297), (18, 12, 2, 297), (18, 12, 3, 297), (18, 12, 4, 297),
   (18, 12, 5, 297), (18, 12, 6, 297), (18, 12, 7, 297), (18, 12, 8, 297), (18, 12, 9, 297),
   (18, 12, 10, 297)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c8_pass :
    ∀ e ∈ certRowsW_18_3_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 234), (18, 13, 1, 234), (18, 13, 2, 234), (18, 13, 3, 234), (18, 13, 4, 234),
   (18, 13, 5, 234), (18, 13, 6, 234), (18, 13, 7, 234), (18, 13, 8, 234), (18, 13, 9, 234),
   (18, 13, 10, 234), (18, 13, 11, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c9_pass :
    ∀ e ∈ certRowsW_18_3_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c10_pass :
    ∀ e ∈ certRowsW_18_3_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 171), (18, 14, 1, 171), (18, 14, 2, 171), (18, 14, 3, 171), (18, 14, 4, 171),
   (18, 14, 5, 171), (18, 14, 6, 171), (18, 14, 7, 171), (18, 14, 8, 171), (18, 14, 9, 171),
   (18, 14, 10, 171), (18, 14, 11, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c11_pass :
    ∀ e ∈ certRowsW_18_3_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 171), (18, 14, 13, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c12_pass :
    ∀ e ∈ certRowsW_18_3_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c12 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 14, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c13_pass :
    ∀ e ∈ certRowsW_18_3_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c13 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_3_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 34), (18, 16, 13, 18), (18, 16, 14, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_3_1_c14_pass :
    ∀ e ∈ certRowsW_18_3_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_1_c14 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_18_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 589), (18, 5, 1, 589), (18, 5, 2, 589), (18, 5, 3, 589)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c0_pass :
    ∀ e ∈ certRowsW_18_49_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 575), (18, 6, 1, 575), (18, 6, 2, 575), (18, 6, 3, 575), (18, 6, 4, 575),
   (18, 6, 5, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c1_pass :
    ∀ e ∈ certRowsW_18_49_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 548), (18, 7, 1, 548), (18, 7, 2, 548), (18, 7, 3, 548), (18, 7, 4, 548),
   (18, 7, 5, 548), (18, 7, 6, 447)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c2_pass :
    ∀ e ∈ certRowsW_18_49_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 511), (18, 8, 1, 511), (18, 8, 2, 511), (18, 8, 3, 511), (18, 8, 4, 511),
   (18, 8, 5, 511), (18, 8, 6, 511), (18, 8, 7, 420)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c3_pass :
    ∀ e ∈ certRowsW_18_49_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 465), (18, 9, 1, 465), (18, 9, 2, 465), (18, 9, 3, 465), (18, 9, 4, 465),
   (18, 9, 5, 465), (18, 9, 6, 465), (18, 9, 7, 465), (18, 9, 8, 383)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c4_pass :
    ∀ e ∈ certRowsW_18_49_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 9, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c5_pass :
    ∀ e ∈ certRowsW_18_49_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 357), (18, 11, 1, 357), (18, 11, 2, 357), (18, 11, 3, 357), (18, 11, 4, 357),
   (18, 11, 5, 357), (18, 11, 6, 357), (18, 11, 7, 357), (18, 11, 8, 357), (18, 11, 9, 357)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c6_pass :
    ∀ e ∈ certRowsW_18_49_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 296), (18, 12, 1, 296), (18, 12, 2, 296), (18, 12, 3, 296), (18, 12, 4, 296),
   (18, 12, 5, 296), (18, 12, 6, 296), (18, 12, 7, 296), (18, 12, 8, 296), (18, 12, 9, 296),
   (18, 12, 10, 296), (18, 12, 11, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c7_pass :
    ∀ e ∈ certRowsW_18_49_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c8_pass :
    ∀ e ∈ certRowsW_18_49_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 110), (18, 15, 1, 110), (18, 15, 2, 110), (18, 15, 3, 110), (18, 15, 4, 110),
   (18, 15, 5, 110), (18, 15, 6, 110), (18, 15, 7, 110), (18, 15, 8, 110), (18, 15, 9, 110),
   (18, 15, 10, 110), (18, 15, 11, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c9_pass :
    ∀ e ∈ certRowsW_18_49_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 110), (18, 15, 13, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c10_pass :
    ∀ e ∈ certRowsW_18_49_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c10 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 30), (18, 16, 12, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_49_16_c11_pass :
    ∀ e ∈ certRowsW_18_49_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c11 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_25_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 589), (18, 4, 1, 589), (18, 4, 2, 589)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c0_pass :
    ∀ e ∈ certRowsW_18_25_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 588), (18, 5, 1, 588), (18, 5, 2, 588), (18, 5, 3, 588), (18, 5, 4, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c1_pass :
    ∀ e ∈ certRowsW_18_25_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 574), (18, 6, 1, 574), (18, 6, 2, 574), (18, 6, 3, 574), (18, 6, 4, 574),
   (18, 6, 5, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c2_pass :
    ∀ e ∈ certRowsW_18_25_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 547), (18, 7, 1, 547), (18, 7, 2, 547), (18, 7, 3, 547), (18, 7, 4, 547),
   (18, 7, 5, 547), (18, 7, 6, 446)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c3_pass :
    ∀ e ∈ certRowsW_18_25_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 510), (18, 8, 1, 510), (18, 8, 2, 510), (18, 8, 3, 510), (18, 8, 4, 510),
   (18, 8, 5, 510), (18, 8, 6, 510), (18, 8, 7, 419)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c4_pass :
    ∀ e ∈ certRowsW_18_25_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 464), (18, 9, 1, 464), (18, 9, 2, 464), (18, 9, 3, 464), (18, 9, 4, 464),
   (18, 9, 5, 464), (18, 9, 6, 464), (18, 9, 7, 464), (18, 9, 8, 382)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c5_pass :
    ∀ e ∈ certRowsW_18_25_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 413), (18, 10, 1, 413), (18, 10, 2, 413), (18, 10, 3, 413), (18, 10, 4, 413),
   (18, 10, 5, 413), (18, 10, 6, 413), (18, 10, 7, 413), (18, 10, 8, 413), (18, 10, 9, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c6_pass :
    ∀ e ∈ certRowsW_18_25_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 356), (18, 11, 1, 356), (18, 11, 2, 356), (18, 11, 3, 356), (18, 11, 4, 356),
   (18, 11, 5, 356), (18, 11, 6, 356), (18, 11, 7, 356), (18, 11, 8, 356), (18, 11, 9, 356),
   (18, 11, 10, 285)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c7_pass :
    ∀ e ∈ certRowsW_18_25_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 295), (18, 12, 1, 295), (18, 12, 2, 295), (18, 12, 3, 295), (18, 12, 4, 295),
   (18, 12, 5, 295), (18, 12, 6, 295), (18, 12, 7, 295), (18, 12, 8, 295), (18, 12, 9, 295),
   (18, 12, 10, 295), (18, 12, 11, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c8_pass :
    ∀ e ∈ certRowsW_18_25_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 233), (18, 13, 1, 233), (18, 13, 2, 233), (18, 13, 3, 233), (18, 13, 4, 233),
   (18, 13, 5, 233), (18, 13, 6, 233), (18, 13, 7, 233), (18, 13, 8, 233), (18, 13, 9, 233),
   (18, 13, 10, 233), (18, 13, 11, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c9_pass :
    ∀ e ∈ certRowsW_18_25_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c10_pass :
    ∀ e ∈ certRowsW_18_25_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 170), (18, 14, 1, 170), (18, 14, 2, 170), (18, 14, 3, 170), (18, 14, 4, 170),
   (18, 14, 5, 170), (18, 14, 6, 170), (18, 14, 7, 170), (18, 14, 8, 170), (18, 14, 9, 170),
   (18, 14, 10, 170), (18, 14, 11, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c11_pass :
    ∀ e ∈ certRowsW_18_25_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 170), (18, 14, 13, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c12_pass :
    ∀ e ∈ certRowsW_18_25_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 109), (18, 15, 1, 109), (18, 15, 2, 109), (18, 15, 3, 109), (18, 15, 4, 109),
   (18, 15, 5, 109), (18, 15, 6, 109), (18, 15, 7, 109), (18, 15, 8, 109), (18, 15, 9, 109),
   (18, 15, 10, 109), (18, 15, 11, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c13_pass :
    ∀ e ∈ certRowsW_18_25_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c13 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 109), (18, 15, 13, 86), (18, 15, 14, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c14_pass :
    ∀ e ∈ certRowsW_18_25_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c14 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_25_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 36), (18, 16, 10, 33), (18, 16, 13, 17), (18, 16, 14, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_25_8_c15_pass :
    ∀ e ∈ certRowsW_18_25_8_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_25_8_c15 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_18_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 572), (18, 6, 1, 572), (18, 6, 2, 572), (18, 6, 3, 572), (18, 6, 4, 572)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c0_pass :
    ∀ e ∈ certRowsW_18_13_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 545), (18, 7, 1, 545), (18, 7, 2, 545), (18, 7, 3, 545), (18, 7, 4, 545),
   (18, 7, 5, 545), (18, 7, 6, 444)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c1_pass :
    ∀ e ∈ certRowsW_18_13_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 508), (18, 8, 1, 508), (18, 8, 2, 508), (18, 8, 3, 508), (18, 8, 4, 508),
   (18, 8, 5, 508), (18, 8, 6, 508), (18, 8, 7, 417)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c2_pass :
    ∀ e ∈ certRowsW_18_13_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 463), (18, 9, 1, 463), (18, 9, 2, 463), (18, 9, 3, 463), (18, 9, 4, 463),
   (18, 9, 5, 463), (18, 9, 6, 463), (18, 9, 7, 463), (18, 9, 8, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c3_pass :
    ∀ e ∈ certRowsW_18_13_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 411), (18, 10, 1, 411), (18, 10, 2, 411), (18, 10, 3, 411), (18, 10, 4, 411),
   (18, 10, 5, 411), (18, 10, 6, 411), (18, 10, 7, 411), (18, 10, 8, 411), (18, 10, 9, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c4_pass :
    ∀ e ∈ certRowsW_18_13_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 354), (18, 11, 1, 354), (18, 11, 2, 354), (18, 11, 3, 354), (18, 11, 4, 354),
   (18, 11, 5, 354), (18, 11, 6, 354), (18, 11, 7, 354), (18, 11, 8, 354), (18, 11, 9, 354),
   (18, 11, 10, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c5_pass :
    ∀ e ∈ certRowsW_18_13_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 294), (18, 12, 1, 294), (18, 12, 2, 294), (18, 12, 3, 294), (18, 12, 4, 294),
   (18, 12, 5, 294), (18, 12, 6, 294), (18, 12, 7, 294), (18, 12, 8, 294), (18, 12, 9, 294),
   (18, 12, 10, 294), (18, 12, 11, 226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c6_pass :
    ∀ e ∈ certRowsW_18_13_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c7_pass :
    ∀ e ∈ certRowsW_18_13_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 169), (18, 14, 1, 169), (18, 14, 2, 169), (18, 14, 3, 169), (18, 14, 4, 169),
   (18, 14, 5, 169), (18, 14, 6, 169), (18, 14, 7, 169), (18, 14, 8, 169), (18, 14, 9, 169),
   (18, 14, 10, 169), (18, 14, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c8_pass :
    ∀ e ∈ certRowsW_18_13_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c9_pass :
    ∀ e ∈ certRowsW_18_13_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 14, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c10_pass :
    ∀ e ∈ certRowsW_18_13_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_13_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 29), (18, 16, 12, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_13_4_c11_pass :
    ∀ e ∈ certRowsW_18_13_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_53_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 586), (18, 5, 1, 586), (18, 5, 2, 586), (18, 5, 3, 586)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c0_pass :
    ∀ e ∈ certRowsW_18_53_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c0 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 571), (18, 6, 1, 571), (18, 6, 2, 571), (18, 6, 3, 571), (18, 6, 4, 571),
   (18, 6, 5, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c1_pass :
    ∀ e ∈ certRowsW_18_53_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c1 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 544), (18, 7, 1, 544), (18, 7, 2, 544), (18, 7, 3, 544), (18, 7, 4, 544),
   (18, 7, 5, 544), (18, 7, 6, 443)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c2_pass :
    ∀ e ∈ certRowsW_18_53_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c2 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 507), (18, 8, 1, 507), (18, 8, 2, 507), (18, 8, 3, 507), (18, 8, 4, 507),
   (18, 8, 5, 507), (18, 8, 6, 507), (18, 8, 7, 416)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c3_pass :
    ∀ e ∈ certRowsW_18_53_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c3 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 462), (18, 9, 1, 462), (18, 9, 2, 462), (18, 9, 3, 462), (18, 9, 4, 462),
   (18, 9, 5, 462), (18, 9, 6, 462), (18, 9, 7, 462), (18, 9, 8, 379)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c4_pass :
    ∀ e ∈ certRowsW_18_53_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c4 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 410), (18, 10, 1, 410), (18, 10, 2, 410), (18, 10, 3, 410), (18, 10, 4, 410),
   (18, 10, 5, 410), (18, 10, 6, 410), (18, 10, 7, 410), (18, 10, 8, 410), (18, 10, 9, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c5_pass :
    ∀ e ∈ certRowsW_18_53_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c5 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 10, 282)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c6_pass :
    ∀ e ∈ certRowsW_18_53_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c6 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 293), (18, 12, 1, 293), (18, 12, 2, 293), (18, 12, 3, 293), (18, 12, 4, 293),
   (18, 12, 5, 293), (18, 12, 6, 293), (18, 12, 7, 293), (18, 12, 8, 293), (18, 12, 9, 293),
   (18, 12, 10, 293)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c7_pass :
    ∀ e ∈ certRowsW_18_53_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c7 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 231), (18, 13, 1, 231), (18, 13, 2, 231), (18, 13, 3, 231), (18, 13, 4, 231),
   (18, 13, 5, 231), (18, 13, 6, 231), (18, 13, 7, 231), (18, 13, 8, 231), (18, 13, 9, 231),
   (18, 13, 10, 231), (18, 13, 11, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c8_pass :
    ∀ e ∈ certRowsW_18_53_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c8 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c9_pass :
    ∀ e ∈ certRowsW_18_53_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c9 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 13, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c10_pass :
    ∀ e ∈ certRowsW_18_53_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c10 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 108), (18, 15, 1, 108), (18, 15, 2, 108), (18, 15, 3, 108), (18, 15, 4, 108),
   (18, 15, 5, 108), (18, 15, 6, 108), (18, 15, 7, 108), (18, 15, 8, 108), (18, 15, 9, 108),
   (18, 15, 10, 108), (18, 15, 11, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c11_pass :
    ∀ e ∈ certRowsW_18_53_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c11 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 108), (18, 15, 13, 85)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c12_pass :
    ∀ e ∈ certRowsW_18_53_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c12 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_53_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 35), (18, 16, 14, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_53_16_c13_pass :
    ∀ e ∈ certRowsW_18_53_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c13 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 588), (18, 4, 1, 588), (18, 4, 2, 588)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c0_pass :
    ∀ e ∈ certRowsW_18_27_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 585), (18, 5, 1, 585), (18, 5, 2, 585), (18, 5, 3, 585), (18, 5, 4, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c1_pass :
    ∀ e ∈ certRowsW_18_27_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 570), (18, 6, 1, 570), (18, 6, 2, 570), (18, 6, 3, 570), (18, 6, 4, 570),
   (18, 6, 5, 457)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c2_pass :
    ∀ e ∈ certRowsW_18_27_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 543), (18, 7, 1, 543), (18, 7, 2, 543), (18, 7, 3, 543), (18, 7, 4, 543),
   (18, 7, 5, 543), (18, 7, 6, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c3_pass :
    ∀ e ∈ certRowsW_18_27_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 506), (18, 8, 1, 506), (18, 8, 2, 506), (18, 8, 3, 506), (18, 8, 4, 506),
   (18, 8, 5, 506), (18, 8, 6, 506), (18, 8, 7, 415)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c4_pass :
    ∀ e ∈ certRowsW_18_27_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 461), (18, 9, 1, 461), (18, 9, 2, 461), (18, 9, 3, 461), (18, 9, 4, 461),
   (18, 9, 5, 461), (18, 9, 6, 461), (18, 9, 7, 461), (18, 9, 8, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c5_pass :
    ∀ e ∈ certRowsW_18_27_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 409), (18, 10, 1, 409), (18, 10, 2, 409), (18, 10, 3, 409), (18, 10, 4, 409),
   (18, 10, 5, 409), (18, 10, 6, 409), (18, 10, 7, 409), (18, 10, 8, 409), (18, 10, 9, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c6_pass :
    ∀ e ∈ certRowsW_18_27_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 353), (18, 11, 1, 353), (18, 11, 2, 353), (18, 11, 3, 353), (18, 11, 4, 353),
   (18, 11, 5, 353), (18, 11, 6, 353), (18, 11, 7, 353), (18, 11, 8, 353), (18, 11, 9, 353),
   (18, 11, 10, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c7_pass :
    ∀ e ∈ certRowsW_18_27_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 292), (18, 12, 1, 292), (18, 12, 2, 292), (18, 12, 3, 292), (18, 12, 4, 292),
   (18, 12, 5, 292), (18, 12, 6, 292), (18, 12, 7, 292), (18, 12, 8, 292), (18, 12, 9, 292),
   (18, 12, 10, 292), (18, 12, 11, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c8_pass :
    ∀ e ∈ certRowsW_18_27_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 230), (18, 13, 1, 230), (18, 13, 2, 230), (18, 13, 3, 230), (18, 13, 4, 230),
   (18, 13, 5, 230), (18, 13, 6, 230), (18, 13, 7, 230), (18, 13, 8, 230), (18, 13, 9, 230),
   (18, 13, 10, 230), (18, 13, 11, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c9_pass :
    ∀ e ∈ certRowsW_18_27_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c10_pass :
    ∀ e ∈ certRowsW_18_27_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 168), (18, 14, 1, 168), (18, 14, 2, 168), (18, 14, 3, 168), (18, 14, 4, 168),
   (18, 14, 5, 168), (18, 14, 6, 168), (18, 14, 7, 168), (18, 14, 8, 168), (18, 14, 9, 168),
   (18, 14, 10, 168), (18, 14, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c11_pass :
    ∀ e ∈ certRowsW_18_27_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 168), (18, 14, 13, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c12_pass :
    ∀ e ∈ certRowsW_18_27_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 14, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c13_pass :
    ∀ e ∈ certRowsW_18_27_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_27_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 8, 37), (18, 16, 10, 32), (18, 16, 11, 28), (18, 16, 12, 23), (18, 16, 13, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_27_8_c14_pass :
    ∀ e ∈ certRowsW_18_27_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 583), (18, 5, 1, 583), (18, 5, 2, 583), (18, 5, 3, 583)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c0_pass :
    ∀ e ∈ certRowsW_18_7_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 568), (18, 6, 1, 568), (18, 6, 2, 568), (18, 6, 3, 568), (18, 6, 4, 568),
   (18, 6, 5, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c1_pass :
    ∀ e ∈ certRowsW_18_7_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 541), (18, 7, 1, 541), (18, 7, 2, 541), (18, 7, 3, 541), (18, 7, 4, 541),
   (18, 7, 5, 541), (18, 7, 6, 440)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c2_pass :
    ∀ e ∈ certRowsW_18_7_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 504), (18, 8, 1, 504), (18, 8, 2, 504), (18, 8, 3, 504), (18, 8, 4, 504),
   (18, 8, 5, 504), (18, 8, 6, 504), (18, 8, 7, 413)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c3_pass :
    ∀ e ∈ certRowsW_18_7_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 459), (18, 9, 1, 459), (18, 9, 2, 459), (18, 9, 3, 459), (18, 9, 4, 459),
   (18, 9, 5, 459), (18, 9, 6, 459), (18, 9, 7, 459), (18, 9, 8, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c4_pass :
    ∀ e ∈ certRowsW_18_7_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 408), (18, 10, 1, 408), (18, 10, 2, 408), (18, 10, 3, 408), (18, 10, 4, 408),
   (18, 10, 5, 408), (18, 10, 6, 408), (18, 10, 7, 408), (18, 10, 8, 408), (18, 10, 9, 331)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c5_pass :
    ∀ e ∈ certRowsW_18_7_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 351), (18, 11, 1, 351), (18, 11, 2, 351), (18, 11, 3, 351), (18, 11, 4, 351),
   (18, 11, 5, 351), (18, 11, 6, 351), (18, 11, 7, 351), (18, 11, 8, 351), (18, 11, 9, 351),
   (18, 11, 10, 280)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c6_pass :
    ∀ e ∈ certRowsW_18_7_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 291), (18, 12, 1, 291), (18, 12, 2, 291), (18, 12, 3, 291), (18, 12, 4, 291),
   (18, 12, 5, 291), (18, 12, 6, 291), (18, 12, 7, 291), (18, 12, 8, 291), (18, 12, 9, 291),
   (18, 12, 10, 291), (18, 12, 11, 223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c7_pass :
    ∀ e ∈ certRowsW_18_7_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 229), (18, 13, 1, 229), (18, 13, 2, 229), (18, 13, 3, 229), (18, 13, 4, 229),
   (18, 13, 5, 229), (18, 13, 6, 229), (18, 13, 7, 229), (18, 13, 8, 229), (18, 13, 9, 229),
   (18, 13, 10, 229), (18, 13, 11, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c8_pass :
    ∀ e ∈ certRowsW_18_7_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c9_pass :
    ∀ e ∈ certRowsW_18_7_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 167), (18, 14, 1, 167), (18, 14, 2, 167), (18, 14, 3, 167), (18, 14, 4, 167),
   (18, 14, 5, 167), (18, 14, 6, 167), (18, 14, 7, 167), (18, 14, 8, 167), (18, 14, 9, 167),
   (18, 14, 10, 167), (18, 14, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c10_pass :
    ∀ e ∈ certRowsW_18_7_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 167), (18, 14, 13, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c11_pass :
    ∀ e ∈ certRowsW_18_7_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 107), (18, 15, 1, 107), (18, 15, 2, 107), (18, 15, 3, 107), (18, 15, 4, 107),
   (18, 15, 5, 107), (18, 15, 6, 107), (18, 15, 7, 107), (18, 15, 8, 107), (18, 15, 9, 107),
   (18, 15, 10, 107), (18, 15, 11, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c12_pass :
    ∀ e ∈ certRowsW_18_7_2_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 107), (18, 15, 13, 84), (18, 15, 14, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c13_pass :
    ∀ e ∈ certRowsW_18_7_2_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_7_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 8, 36), (18, 16, 9, 34), (18, 16, 13, 15), (18, 16, 14, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_7_2_c14_pass :
    ∀ e ∈ certRowsW_18_7_2_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_2_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_18_29_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 581), (18, 5, 1, 581), (18, 5, 2, 581), (18, 5, 3, 581)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c0_pass :
    ∀ e ∈ certRowsW_18_29_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 566), (18, 6, 1, 566), (18, 6, 2, 566), (18, 6, 3, 566), (18, 6, 4, 566),
   (18, 6, 5, 453)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c1_pass :
    ∀ e ∈ certRowsW_18_29_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 540), (18, 7, 1, 540), (18, 7, 2, 540), (18, 7, 3, 540), (18, 7, 4, 540),
   (18, 7, 5, 540), (18, 7, 6, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c2_pass :
    ∀ e ∈ certRowsW_18_29_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 503), (18, 8, 1, 503), (18, 8, 2, 503), (18, 8, 3, 503), (18, 8, 4, 503),
   (18, 8, 5, 503), (18, 8, 6, 503), (18, 8, 7, 412)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c3_pass :
    ∀ e ∈ certRowsW_18_29_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 458), (18, 9, 1, 458), (18, 9, 2, 458), (18, 9, 3, 458), (18, 9, 4, 458),
   (18, 9, 5, 458), (18, 9, 6, 458), (18, 9, 7, 458), (18, 9, 8, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c4_pass :
    ∀ e ∈ certRowsW_18_29_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 406), (18, 10, 1, 406), (18, 10, 2, 406), (18, 10, 3, 406), (18, 10, 4, 406),
   (18, 10, 5, 406), (18, 10, 6, 406), (18, 10, 7, 406), (18, 10, 8, 406), (18, 10, 9, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c5_pass :
    ∀ e ∈ certRowsW_18_29_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 350), (18, 11, 1, 350), (18, 11, 2, 350), (18, 11, 3, 350), (18, 11, 4, 350),
   (18, 11, 5, 350), (18, 11, 6, 350), (18, 11, 7, 350), (18, 11, 8, 350), (18, 11, 9, 350),
   (18, 11, 10, 278)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c6_pass :
    ∀ e ∈ certRowsW_18_29_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 290), (18, 12, 1, 290), (18, 12, 2, 290), (18, 12, 3, 290), (18, 12, 4, 290),
   (18, 12, 5, 290), (18, 12, 6, 290), (18, 12, 7, 290), (18, 12, 8, 290), (18, 12, 9, 290),
   (18, 12, 10, 290), (18, 12, 11, 222)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c7_pass :
    ∀ e ∈ certRowsW_18_29_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 228), (18, 13, 1, 228), (18, 13, 2, 228), (18, 13, 3, 228), (18, 13, 4, 228),
   (18, 13, 5, 228), (18, 13, 6, 228), (18, 13, 7, 228), (18, 13, 8, 228), (18, 13, 9, 228),
   (18, 13, 10, 228), (18, 13, 11, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c8_pass :
    ∀ e ∈ certRowsW_18_29_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c9_pass :
    ∀ e ∈ certRowsW_18_29_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 166), (18, 14, 1, 166), (18, 14, 2, 166), (18, 14, 3, 166), (18, 14, 4, 166),
   (18, 14, 5, 166), (18, 14, 6, 166), (18, 14, 7, 166), (18, 14, 8, 166), (18, 14, 9, 166),
   (18, 14, 10, 166), (18, 14, 11, 166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c10_pass :
    ∀ e ∈ certRowsW_18_29_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 166), (18, 14, 13, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c11_pass :
    ∀ e ∈ certRowsW_18_29_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 106), (18, 15, 1, 106), (18, 15, 2, 106), (18, 15, 3, 106), (18, 15, 4, 106),
   (18, 15, 5, 106), (18, 15, 6, 106), (18, 15, 7, 106), (18, 15, 8, 106), (18, 15, 9, 106),
   (18, 15, 10, 106), (18, 15, 11, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c12_pass :
    ∀ e ∈ certRowsW_18_29_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 106), (18, 15, 13, 83), (18, 15, 14, 38)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c13_pass :
    ∀ e ∈ certRowsW_18_29_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_29_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 31), (18, 16, 11, 27), (18, 16, 12, 22), (18, 16, 14, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_29_8_c14_pass :
    ∀ e ∈ certRowsW_18_29_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_29_8_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 587), (18, 4, 1, 587), (18, 4, 2, 587)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c0_pass :
    ∀ e ∈ certRowsW_18_15_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 580), (18, 5, 1, 580), (18, 5, 2, 580), (18, 5, 3, 580), (18, 5, 4, 459)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c1_pass :
    ∀ e ∈ certRowsW_18_15_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 565), (18, 6, 1, 565), (18, 6, 2, 565), (18, 6, 3, 565), (18, 6, 4, 565),
   (18, 6, 5, 452)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c2_pass :
    ∀ e ∈ certRowsW_18_15_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 538), (18, 7, 1, 538), (18, 7, 2, 538), (18, 7, 3, 538), (18, 7, 4, 538),
   (18, 7, 5, 538), (18, 7, 6, 437)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c3_pass :
    ∀ e ∈ certRowsW_18_15_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 501), (18, 8, 1, 501), (18, 8, 2, 501), (18, 8, 3, 501), (18, 8, 4, 501),
   (18, 8, 5, 501), (18, 8, 6, 501), (18, 8, 7, 410)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c4_pass :
    ∀ e ∈ certRowsW_18_15_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 456), (18, 9, 1, 456), (18, 9, 2, 456), (18, 9, 3, 456), (18, 9, 4, 456),
   (18, 9, 5, 456), (18, 9, 6, 456), (18, 9, 7, 456), (18, 9, 8, 373)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c5_pass :
    ∀ e ∈ certRowsW_18_15_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 405), (18, 10, 1, 405), (18, 10, 2, 405), (18, 10, 3, 405), (18, 10, 4, 405),
   (18, 10, 5, 405), (18, 10, 6, 405), (18, 10, 7, 405), (18, 10, 8, 405), (18, 10, 9, 328)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c6_pass :
    ∀ e ∈ certRowsW_18_15_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 348), (18, 11, 1, 348), (18, 11, 2, 348), (18, 11, 3, 348), (18, 11, 4, 348),
   (18, 11, 5, 348), (18, 11, 6, 348), (18, 11, 7, 348), (18, 11, 8, 348), (18, 11, 9, 348),
   (18, 11, 10, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c7_pass :
    ∀ e ∈ certRowsW_18_15_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 289), (18, 12, 1, 289), (18, 12, 2, 289), (18, 12, 3, 289), (18, 12, 4, 289),
   (18, 12, 5, 289), (18, 12, 6, 289), (18, 12, 7, 289), (18, 12, 8, 289), (18, 12, 9, 289),
   (18, 12, 10, 289), (18, 12, 11, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c8_pass :
    ∀ e ∈ certRowsW_18_15_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 227), (18, 13, 1, 227), (18, 13, 2, 227), (18, 13, 3, 227), (18, 13, 4, 227),
   (18, 13, 5, 227), (18, 13, 6, 227), (18, 13, 7, 227), (18, 13, 8, 227), (18, 13, 9, 227),
   (18, 13, 10, 227), (18, 13, 11, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c9_pass :
    ∀ e ∈ certRowsW_18_15_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c10_pass :
    ∀ e ∈ certRowsW_18_15_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 165), (18, 14, 1, 165), (18, 14, 2, 165), (18, 14, 3, 165), (18, 14, 4, 165),
   (18, 14, 5, 165), (18, 14, 6, 165), (18, 14, 7, 165), (18, 14, 8, 165), (18, 14, 9, 165),
   (18, 14, 10, 165), (18, 14, 11, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c11_pass :
    ∀ e ∈ certRowsW_18_15_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 165), (18, 14, 13, 99)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c12_pass :
    ∀ e ∈ certRowsW_18_15_4_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 82), (18, 15, 14, 37)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c13_pass :
    ∀ e ∈ certRowsW_18_15_4_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c13 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_15_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 7, 37), (18, 16, 9, 33), (18, 16, 13, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_15_4_c14_pass :
    ∀ e ∈ certRowsW_18_15_4_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c14 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_31_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 579), (18, 5, 1, 579), (18, 5, 2, 579), (18, 5, 3, 579)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c0_pass :
    ∀ e ∈ certRowsW_18_31_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 563), (18, 6, 1, 563), (18, 6, 2, 563), (18, 6, 3, 563), (18, 6, 4, 563),
   (18, 6, 5, 451)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c1_pass :
    ∀ e ∈ certRowsW_18_31_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 536), (18, 7, 1, 536), (18, 7, 2, 536), (18, 7, 3, 536), (18, 7, 4, 536),
   (18, 7, 5, 536), (18, 7, 6, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c2_pass :
    ∀ e ∈ certRowsW_18_31_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 499), (18, 8, 1, 499), (18, 8, 2, 499), (18, 8, 3, 499), (18, 8, 4, 499),
   (18, 8, 5, 499), (18, 8, 6, 499), (18, 8, 7, 408)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c3_pass :
    ∀ e ∈ certRowsW_18_31_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 454), (18, 9, 1, 454), (18, 9, 2, 454), (18, 9, 3, 454), (18, 9, 4, 454),
   (18, 9, 5, 454), (18, 9, 6, 454), (18, 9, 7, 454), (18, 9, 8, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c4_pass :
    ∀ e ∈ certRowsW_18_31_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 403), (18, 10, 1, 403), (18, 10, 2, 403), (18, 10, 3, 403), (18, 10, 4, 403),
   (18, 10, 5, 403), (18, 10, 6, 403), (18, 10, 7, 403), (18, 10, 8, 403), (18, 10, 9, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c5_pass :
    ∀ e ∈ certRowsW_18_31_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 347), (18, 11, 1, 347), (18, 11, 2, 347), (18, 11, 3, 347), (18, 11, 4, 347),
   (18, 11, 5, 347), (18, 11, 6, 347), (18, 11, 7, 347), (18, 11, 8, 347), (18, 11, 9, 347),
   (18, 11, 10, 275)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c6_pass :
    ∀ e ∈ certRowsW_18_31_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 287), (18, 12, 1, 287), (18, 12, 2, 287), (18, 12, 3, 287), (18, 12, 4, 287),
   (18, 12, 5, 287), (18, 12, 6, 287), (18, 12, 7, 287), (18, 12, 8, 287), (18, 12, 9, 287),
   (18, 12, 10, 287), (18, 12, 11, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c7_pass :
    ∀ e ∈ certRowsW_18_31_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 226), (18, 13, 1, 226), (18, 13, 2, 226), (18, 13, 3, 226), (18, 13, 4, 226),
   (18, 13, 5, 226), (18, 13, 6, 226), (18, 13, 7, 226), (18, 13, 8, 226), (18, 13, 9, 226),
   (18, 13, 10, 226), (18, 13, 11, 226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c8_pass :
    ∀ e ∈ certRowsW_18_31_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c9_pass :
    ∀ e ∈ certRowsW_18_31_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 164), (18, 14, 1, 164), (18, 14, 2, 164), (18, 14, 3, 164), (18, 14, 4, 164),
   (18, 14, 5, 164), (18, 14, 6, 164), (18, 14, 7, 164), (18, 14, 8, 164), (18, 14, 9, 164),
   (18, 14, 10, 164), (18, 14, 11, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c10_pass :
    ∀ e ∈ certRowsW_18_31_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 164), (18, 14, 13, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c11_pass :
    ∀ e ∈ certRowsW_18_31_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 105), (18, 15, 1, 105), (18, 15, 2, 105), (18, 15, 3, 105), (18, 15, 4, 105),
   (18, 15, 5, 105), (18, 15, 6, 105), (18, 15, 7, 105), (18, 15, 8, 105), (18, 15, 9, 105),
   (18, 15, 10, 105), (18, 15, 11, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c12_pass :
    ∀ e ∈ certRowsW_18_31_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 105), (18, 15, 13, 81), (18, 15, 14, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c13_pass :
    ∀ e ∈ certRowsW_18_31_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_31_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 7, 36), (18, 16, 8, 35), (18, 16, 9, 32), (18, 16, 10, 30), (18, 16, 11, 26),
   (18, 16, 12, 21), (18, 16, 13, 13), (18, 16, 14, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_31_8_c14_pass :
    ∀ e ∈ certRowsW_18_31_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_31_8_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_18_67_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 559), (18, 6, 1, 559), (18, 6, 2, 559), (18, 6, 3, 559), (18, 6, 4, 559)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c0_pass :
    ∀ e ∈ certRowsW_18_67_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c0 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 532), (18, 7, 1, 532), (18, 7, 2, 532), (18, 7, 3, 532), (18, 7, 4, 532),
   (18, 7, 5, 532), (18, 7, 6, 431)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c1_pass :
    ∀ e ∈ certRowsW_18_67_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c1 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 496), (18, 8, 1, 496), (18, 8, 2, 496), (18, 8, 3, 496), (18, 8, 4, 496),
   (18, 8, 5, 496), (18, 8, 6, 496), (18, 8, 7, 404)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c2_pass :
    ∀ e ∈ certRowsW_18_67_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c2 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 451), (18, 9, 1, 451), (18, 9, 2, 451), (18, 9, 3, 451), (18, 9, 4, 451),
   (18, 9, 5, 451), (18, 9, 6, 451), (18, 9, 7, 451), (18, 9, 8, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c3_pass :
    ∀ e ∈ certRowsW_18_67_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c3 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 400), (18, 10, 1, 400), (18, 10, 2, 400), (18, 10, 3, 400), (18, 10, 4, 400),
   (18, 10, 5, 400), (18, 10, 6, 400), (18, 10, 7, 400), (18, 10, 8, 400), (18, 10, 9, 323)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c4_pass :
    ∀ e ∈ certRowsW_18_67_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c4 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 344), (18, 11, 1, 344), (18, 11, 2, 344), (18, 11, 3, 344), (18, 11, 4, 344),
   (18, 11, 5, 344), (18, 11, 6, 344), (18, 11, 7, 344), (18, 11, 8, 344), (18, 11, 9, 344),
   (18, 11, 10, 272)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c5_pass :
    ∀ e ∈ certRowsW_18_67_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c5 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 285), (18, 12, 1, 285), (18, 12, 2, 285), (18, 12, 3, 285), (18, 12, 4, 285),
   (18, 12, 5, 285), (18, 12, 6, 285), (18, 12, 7, 285), (18, 12, 8, 285), (18, 12, 9, 285),
   (18, 12, 10, 285), (18, 12, 11, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c6_pass :
    ∀ e ∈ certRowsW_18_67_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c6 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c7_pass :
    ∀ e ∈ certRowsW_18_67_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c7 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 162), (18, 14, 1, 162), (18, 14, 2, 162), (18, 14, 3, 162), (18, 14, 4, 162),
   (18, 14, 5, 162), (18, 14, 6, 162), (18, 14, 7, 162), (18, 14, 8, 162), (18, 14, 9, 162),
   (18, 14, 10, 162), (18, 14, 11, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c8_pass :
    ∀ e ∈ certRowsW_18_67_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c8 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c9_pass :
    ∀ e ∈ certRowsW_18_67_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c9 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 80), (18, 15, 14, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c10_pass :
    ∀ e ∈ certRowsW_18_67_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c10 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_67_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 6, 37), (18, 16, 11, 25), (18, 16, 12, 20), (18, 16, 13, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_67_16_c11_pass :
    ∀ e ∈ certRowsW_18_67_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_67_16_c11 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 558), (18, 6, 1, 558), (18, 6, 2, 558), (18, 6, 3, 558), (18, 6, 4, 558)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c0_pass :
    ∀ e ∈ certRowsW_18_69_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c0 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 531), (18, 7, 1, 531), (18, 7, 2, 531), (18, 7, 3, 531), (18, 7, 4, 531),
   (18, 7, 5, 531), (18, 7, 6, 430)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c1_pass :
    ∀ e ∈ certRowsW_18_69_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c1 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 494), (18, 8, 1, 494), (18, 8, 2, 494), (18, 8, 3, 494), (18, 8, 4, 494),
   (18, 8, 5, 494), (18, 8, 6, 494), (18, 8, 7, 403)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c2_pass :
    ∀ e ∈ certRowsW_18_69_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c2 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 450), (18, 9, 1, 450), (18, 9, 2, 450), (18, 9, 3, 450), (18, 9, 4, 450),
   (18, 9, 5, 450), (18, 9, 6, 450), (18, 9, 7, 450), (18, 9, 8, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c3_pass :
    ∀ e ∈ certRowsW_18_69_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c3 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 399), (18, 10, 1, 399), (18, 10, 2, 399), (18, 10, 3, 399), (18, 10, 4, 399),
   (18, 10, 5, 399), (18, 10, 6, 399), (18, 10, 7, 399), (18, 10, 8, 399), (18, 10, 9, 322)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c4_pass :
    ∀ e ∈ certRowsW_18_69_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c4 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 343), (18, 11, 1, 343), (18, 11, 2, 343), (18, 11, 3, 343), (18, 11, 4, 343),
   (18, 11, 5, 343), (18, 11, 6, 343), (18, 11, 7, 343), (18, 11, 8, 343), (18, 11, 9, 343),
   (18, 11, 10, 271)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c5_pass :
    ∀ e ∈ certRowsW_18_69_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c5 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 284), (18, 12, 1, 284), (18, 12, 2, 284), (18, 12, 3, 284), (18, 12, 4, 284),
   (18, 12, 5, 284), (18, 12, 6, 284), (18, 12, 7, 284), (18, 12, 8, 284), (18, 12, 9, 284),
   (18, 12, 10, 284), (18, 12, 11, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c6_pass :
    ∀ e ∈ certRowsW_18_69_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c6 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 223), (18, 13, 1, 223), (18, 13, 2, 223), (18, 13, 3, 223), (18, 13, 4, 223),
   (18, 13, 5, 223), (18, 13, 6, 223), (18, 13, 7, 223), (18, 13, 8, 223), (18, 13, 9, 223),
   (18, 13, 10, 223), (18, 13, 11, 223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c7_pass :
    ∀ e ∈ certRowsW_18_69_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c7 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c8_pass :
    ∀ e ∈ certRowsW_18_69_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c8 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 161), (18, 14, 1, 161), (18, 14, 2, 161), (18, 14, 3, 161), (18, 14, 4, 161),
   (18, 14, 5, 161), (18, 14, 6, 161), (18, 14, 7, 161), (18, 14, 8, 161), (18, 14, 9, 161),
   (18, 14, 10, 161), (18, 14, 11, 161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c9_pass :
    ∀ e ∈ certRowsW_18_69_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c9 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 161), (18, 14, 13, 95)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c10_pass :
    ∀ e ∈ certRowsW_18_69_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c10 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 103), (18, 15, 1, 103), (18, 15, 2, 103), (18, 15, 3, 103), (18, 15, 4, 103),
   (18, 15, 5, 103), (18, 15, 6, 103), (18, 15, 7, 103), (18, 15, 8, 103), (18, 15, 9, 103),
   (18, 15, 10, 103), (18, 15, 11, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c11_pass :
    ∀ e ∈ certRowsW_18_69_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c11 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 103), (18, 15, 13, 79), (18, 15, 14, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c12_pass :
    ∀ e ∈ certRowsW_18_69_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c12 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_69_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 5, 37), (18, 16, 6, 36), (18, 16, 7, 35), (18, 16, 8, 33), (18, 16, 9, 31),
   (18, 16, 10, 28), (18, 16, 11, 24), (18, 16, 12, 19), (18, 16, 13, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_69_16_c13_pass :
    ∀ e ∈ certRowsW_18_69_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_69_16_c13 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 524), (18, 7, 1, 524), (18, 7, 2, 524), (18, 7, 3, 524), (18, 7, 4, 524),
   (18, 7, 5, 524)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c0_pass :
    ∀ e ∈ certRowsW_18_79_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c0 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 488), (18, 8, 1, 488), (18, 8, 2, 488), (18, 8, 3, 488), (18, 8, 4, 488),
   (18, 8, 5, 488), (18, 8, 6, 488), (18, 8, 7, 396)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c1_pass :
    ∀ e ∈ certRowsW_18_79_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c1 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 443), (18, 9, 1, 443), (18, 9, 2, 443), (18, 9, 3, 443), (18, 9, 4, 443),
   (18, 9, 5, 443), (18, 9, 6, 443), (18, 9, 7, 443), (18, 9, 8, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c2_pass :
    ∀ e ∈ certRowsW_18_79_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c2 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 393), (18, 10, 1, 393), (18, 10, 2, 393), (18, 10, 3, 393), (18, 10, 4, 393),
   (18, 10, 5, 393), (18, 10, 6, 393), (18, 10, 7, 393), (18, 10, 8, 393), (18, 10, 9, 315)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c3_pass :
    ∀ e ∈ certRowsW_18_79_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c3 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 338), (18, 11, 1, 338), (18, 11, 2, 338), (18, 11, 3, 338), (18, 11, 4, 338),
   (18, 11, 5, 338), (18, 11, 6, 338), (18, 11, 7, 338), (18, 11, 8, 338), (18, 11, 9, 338),
   (18, 11, 10, 265)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c4_pass :
    ∀ e ∈ certRowsW_18_79_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c4 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 279), (18, 12, 1, 279), (18, 12, 2, 279), (18, 12, 3, 279), (18, 12, 4, 279),
   (18, 12, 5, 279), (18, 12, 6, 279), (18, 12, 7, 279), (18, 12, 8, 279), (18, 12, 9, 279),
   (18, 12, 10, 279), (18, 12, 11, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c5_pass :
    ∀ e ∈ certRowsW_18_79_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c5 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 219), (18, 13, 1, 219), (18, 13, 2, 219), (18, 13, 3, 219), (18, 13, 4, 219),
   (18, 13, 5, 219), (18, 13, 6, 219), (18, 13, 7, 219), (18, 13, 8, 219), (18, 13, 9, 219),
   (18, 13, 10, 219), (18, 13, 11, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c6_pass :
    ∀ e ∈ certRowsW_18_79_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c6 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 151)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c7_pass :
    ∀ e ∈ certRowsW_18_79_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c7 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 158), (18, 14, 1, 158), (18, 14, 2, 158), (18, 14, 3, 158), (18, 14, 4, 158),
   (18, 14, 5, 158), (18, 14, 6, 158), (18, 14, 7, 158), (18, 14, 8, 158), (18, 14, 9, 158),
   (18, 14, 10, 158), (18, 14, 11, 158)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c8_pass :
    ∀ e ∈ certRowsW_18_79_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c8 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 158), (18, 14, 13, 91)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c9_pass :
    ∀ e ∈ certRowsW_18_79_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c9 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 100), (18, 15, 1, 100), (18, 15, 2, 100), (18, 15, 3, 100), (18, 15, 4, 100),
   (18, 15, 5, 100), (18, 15, 6, 100), (18, 15, 7, 100), (18, 15, 8, 100), (18, 15, 9, 100),
   (18, 15, 10, 100), (18, 15, 11, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c10_pass :
    ∀ e ∈ certRowsW_18_79_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c10 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 100), (18, 15, 13, 76), (18, 15, 14, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c11_pass :
    ∀ e ∈ certRowsW_18_79_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c11 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_79_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 4, 37), (18, 16, 5, 36), (18, 16, 7, 33), (18, 16, 8, 31), (18, 16, 9, 29),
   (18, 16, 10, 26), (18, 16, 11, 22), (18, 16, 12, 17), (18, 16, 13, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_79_16_c12_pass :
    ∀ e ∈ certRowsW_18_79_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_79_16_c12 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 522), (18, 7, 1, 522), (18, 7, 2, 522), (18, 7, 3, 522), (18, 7, 4, 522),
   (18, 7, 5, 522)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c0_pass :
    ∀ e ∈ certRowsW_18_85_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c0 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 484), (18, 8, 1, 484), (18, 8, 2, 484), (18, 8, 3, 484), (18, 8, 4, 484),
   (18, 8, 5, 484), (18, 8, 6, 484), (18, 8, 7, 394)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c1_pass :
    ∀ e ∈ certRowsW_18_85_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c1 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 440), (18, 9, 1, 440), (18, 9, 2, 440), (18, 9, 3, 440), (18, 9, 4, 440),
   (18, 9, 5, 440), (18, 9, 6, 440), (18, 9, 7, 440), (18, 9, 8, 356)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c2_pass :
    ∀ e ∈ certRowsW_18_85_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c2 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 390), (18, 10, 1, 390), (18, 10, 2, 390), (18, 10, 3, 390), (18, 10, 4, 390),
   (18, 10, 5, 390), (18, 10, 6, 390), (18, 10, 7, 390), (18, 10, 8, 390), (18, 10, 9, 312)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c3_pass :
    ∀ e ∈ certRowsW_18_85_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c3 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 335), (18, 11, 1, 335), (18, 11, 2, 335), (18, 11, 3, 335), (18, 11, 4, 335),
   (18, 11, 5, 335), (18, 11, 6, 335), (18, 11, 7, 335), (18, 11, 8, 335), (18, 11, 9, 335),
   (18, 11, 10, 262)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c4_pass :
    ∀ e ∈ certRowsW_18_85_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c4 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 277), (18, 12, 1, 277), (18, 12, 2, 277), (18, 12, 3, 277), (18, 12, 4, 277),
   (18, 12, 5, 277), (18, 12, 6, 277), (18, 12, 7, 277), (18, 12, 8, 277), (18, 12, 9, 277),
   (18, 12, 10, 277), (18, 12, 11, 207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c5_pass :
    ∀ e ∈ certRowsW_18_85_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c5 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 217), (18, 13, 1, 217), (18, 13, 2, 217), (18, 13, 3, 217), (18, 13, 4, 217),
   (18, 13, 5, 217), (18, 13, 6, 217), (18, 13, 7, 217), (18, 13, 8, 217), (18, 13, 9, 217),
   (18, 13, 10, 217), (18, 13, 11, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c6_pass :
    ∀ e ∈ certRowsW_18_85_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c6 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 149)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c7_pass :
    ∀ e ∈ certRowsW_18_85_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c7 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 13, 89)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c8_pass :
    ∀ e ∈ certRowsW_18_85_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c8 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 99), (18, 15, 1, 99), (18, 15, 2, 99), (18, 15, 3, 99), (18, 15, 4, 99),
   (18, 15, 5, 99), (18, 15, 6, 99), (18, 15, 7, 99), (18, 15, 8, 99), (18, 15, 9, 99),
   (18, 15, 10, 99), (18, 15, 11, 99)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c9_pass :
    ∀ e ∈ certRowsW_18_85_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c9 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 99), (18, 15, 13, 75)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c10_pass :
    ∀ e ∈ certRowsW_18_85_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c10 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_85_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 3, 37), (18, 16, 5, 35), (18, 16, 6, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_85_16_c11_pass :
    ∀ e ∈ certRowsW_18_85_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 85 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_85_16_c11 (by decide +kernel)
  rwa [show (((85 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((85 : ℚ) / 16) by norm_num] at h

def certRowsW_18_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 483), (18, 8, 1, 483), (18, 8, 2, 483), (18, 8, 3, 483), (18, 8, 4, 483),
   (18, 8, 5, 483), (18, 8, 6, 483)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c0_pass :
    ∀ e ∈ certRowsW_18_11_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 439), (18, 9, 1, 439), (18, 9, 2, 439), (18, 9, 3, 439), (18, 9, 4, 439),
   (18, 9, 5, 439), (18, 9, 6, 439), (18, 9, 7, 439), (18, 9, 8, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c1_pass :
    ∀ e ∈ certRowsW_18_11_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 389), (18, 10, 1, 389), (18, 10, 2, 389), (18, 10, 3, 389), (18, 10, 4, 389),
   (18, 10, 5, 389), (18, 10, 6, 389), (18, 10, 7, 389), (18, 10, 8, 389), (18, 10, 9, 311)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c2_pass :
    ∀ e ∈ certRowsW_18_11_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 334), (18, 11, 1, 334), (18, 11, 2, 334), (18, 11, 3, 334), (18, 11, 4, 334),
   (18, 11, 5, 334), (18, 11, 6, 334), (18, 11, 7, 334), (18, 11, 8, 334), (18, 11, 9, 334),
   (18, 11, 10, 261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c3_pass :
    ∀ e ∈ certRowsW_18_11_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 276), (18, 12, 1, 276), (18, 12, 2, 276), (18, 12, 3, 276), (18, 12, 4, 276),
   (18, 12, 5, 276), (18, 12, 6, 276), (18, 12, 7, 276), (18, 12, 8, 276), (18, 12, 9, 276),
   (18, 12, 10, 276), (18, 12, 11, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c4_pass :
    ∀ e ∈ certRowsW_18_11_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 216), (18, 13, 1, 216), (18, 13, 2, 216), (18, 13, 3, 216), (18, 13, 4, 216),
   (18, 13, 5, 216), (18, 13, 6, 216), (18, 13, 7, 216), (18, 13, 8, 216), (18, 13, 9, 216),
   (18, 13, 10, 216), (18, 13, 11, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c5_pass :
    ∀ e ∈ certRowsW_18_11_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 148)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c6_pass :
    ∀ e ∈ certRowsW_18_11_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 156), (18, 14, 1, 156), (18, 14, 2, 156), (18, 14, 3, 156), (18, 14, 4, 156),
   (18, 14, 5, 156), (18, 14, 6, 156), (18, 14, 7, 156), (18, 14, 8, 156), (18, 14, 9, 156),
   (18, 14, 10, 156), (18, 14, 11, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c7_pass :
    ∀ e ∈ certRowsW_18_11_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 156), (18, 14, 13, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c8_pass :
    ∀ e ∈ certRowsW_18_11_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 98), (18, 15, 1, 98), (18, 15, 2, 98), (18, 15, 3, 98), (18, 15, 4, 98),
   (18, 15, 5, 98), (18, 15, 6, 98), (18, 15, 7, 98), (18, 15, 8, 98), (18, 15, 9, 98),
   (18, 15, 10, 98), (18, 15, 11, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c9_pass :
    ∀ e ∈ certRowsW_18_11_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 98), (18, 15, 13, 74), (18, 15, 14, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c10_pass :
    ∀ e ∈ certRowsW_18_11_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 2, 37), (18, 16, 3, 36), (18, 16, 4, 36), (18, 16, 6, 33), (18, 16, 7, 32),
   (18, 16, 8, 30), (18, 16, 9, 28), (18, 16, 10, 25), (18, 16, 11, 21), (18, 16, 12, 16),
   (18, 16, 13, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_11_2_c11_pass :
    ∀ e ∈ certRowsW_18_11_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 435), (18, 9, 1, 435), (18, 9, 2, 435), (18, 9, 3, 435), (18, 9, 4, 435),
   (18, 9, 5, 435), (18, 9, 6, 435), (18, 9, 7, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c0_pass :
    ∀ e ∈ certRowsW_18_6_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 385), (18, 10, 1, 385), (18, 10, 2, 385), (18, 10, 3, 385), (18, 10, 4, 385),
   (18, 10, 5, 385), (18, 10, 6, 385), (18, 10, 7, 385), (18, 10, 8, 385), (18, 10, 9, 307)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c1_pass :
    ∀ e ∈ certRowsW_18_6_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 331), (18, 11, 1, 331), (18, 11, 2, 331), (18, 11, 3, 331), (18, 11, 4, 331),
   (18, 11, 5, 331), (18, 11, 6, 331), (18, 11, 7, 331), (18, 11, 8, 331), (18, 11, 9, 331),
   (18, 11, 10, 257)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c2_pass :
    ∀ e ∈ certRowsW_18_6_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 273), (18, 12, 1, 273), (18, 12, 2, 273), (18, 12, 3, 273), (18, 12, 4, 273),
   (18, 12, 5, 273), (18, 12, 6, 273), (18, 12, 7, 273), (18, 12, 8, 273), (18, 12, 9, 273),
   (18, 12, 10, 273), (18, 12, 11, 203)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c3_pass :
    ∀ e ∈ certRowsW_18_6_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c3 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 213), (18, 13, 1, 213), (18, 13, 2, 213), (18, 13, 3, 213), (18, 13, 4, 213),
   (18, 13, 5, 213), (18, 13, 6, 213), (18, 13, 7, 213), (18, 13, 8, 213), (18, 13, 9, 213),
   (18, 13, 10, 213), (18, 13, 11, 213)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c4_pass :
    ∀ e ∈ certRowsW_18_6_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c4 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 145)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c5_pass :
    ∀ e ∈ certRowsW_18_6_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c5 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 154), (18, 14, 1, 154), (18, 14, 2, 154), (18, 14, 3, 154), (18, 14, 4, 154),
   (18, 14, 5, 154), (18, 14, 6, 154), (18, 14, 7, 154), (18, 14, 8, 154), (18, 14, 9, 154),
   (18, 14, 10, 154), (18, 14, 11, 154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c6_pass :
    ∀ e ∈ certRowsW_18_6_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c6 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 154), (18, 14, 13, 85)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c7_pass :
    ∀ e ∈ certRowsW_18_6_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c7 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 97), (18, 15, 1, 97), (18, 15, 2, 97), (18, 15, 3, 97), (18, 15, 4, 97),
   (18, 15, 5, 97), (18, 15, 6, 97), (18, 15, 7, 97), (18, 15, 8, 97), (18, 15, 9, 97),
   (18, 15, 10, 97), (18, 15, 11, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c8_pass :
    ∀ e ∈ certRowsW_18_6_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c8 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 97), (18, 15, 13, 73), (18, 15, 14, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c9_pass :
    ∀ e ∈ certRowsW_18_6_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c9 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 1, 37), (18, 16, 2, 36), (18, 16, 3, 35), (18, 16, 4, 35), (18, 16, 5, 34),
   (18, 16, 6, 32), (18, 16, 7, 31), (18, 16, 8, 29), (18, 16, 9, 27), (18, 16, 10, 24),
   (18, 16, 11, 20), (18, 16, 12, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c10_pass :
    ∀ e ∈ certRowsW_18_6_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c10 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 13, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_6_1_c11_pass :
    ∀ e ∈ certRowsW_18_6_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c11 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c0_pass :
    ∀ e ∈ certRowsW_18_9_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 549), (18, 2, 1, 350)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c1_pass :
    ∀ e ∈ certRowsW_18_9_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 579), (18, 3, 1, 579), (18, 3, 2, 421)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c2_pass :
    ∀ e ∈ certRowsW_18_9_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c3_pass :
    ∀ e ∈ certRowsW_18_9_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 577), (18, 5, 1, 577), (18, 5, 2, 577), (18, 5, 3, 577), (18, 5, 4, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c4_pass :
    ∀ e ∈ certRowsW_18_9_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 554), (18, 6, 1, 554), (18, 6, 2, 554), (18, 6, 3, 554), (18, 6, 4, 554),
   (18, 6, 5, 449)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c5_pass :
    ∀ e ∈ certRowsW_18_9_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 521), (18, 7, 1, 521), (18, 7, 2, 521), (18, 7, 3, 521), (18, 7, 4, 521),
   (18, 7, 5, 521), (18, 7, 6, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c6_pass :
    ∀ e ∈ certRowsW_18_9_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 480), (18, 8, 1, 480), (18, 8, 2, 480), (18, 8, 3, 480), (18, 8, 4, 480),
   (18, 8, 5, 480), (18, 8, 6, 480), (18, 8, 7, 393)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c7_pass :
    ∀ e ∈ certRowsW_18_9_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 432), (18, 9, 1, 432), (18, 9, 2, 432), (18, 9, 3, 432), (18, 9, 4, 432),
   (18, 9, 5, 432), (18, 9, 6, 432), (18, 9, 7, 432), (18, 9, 8, 352)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c8_pass :
    ∀ e ∈ certRowsW_18_9_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 380), (18, 10, 1, 380), (18, 10, 2, 380), (18, 10, 3, 380), (18, 10, 4, 380),
   (18, 10, 5, 380), (18, 10, 6, 380), (18, 10, 7, 380), (18, 10, 8, 380), (18, 10, 9, 304)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c9_pass :
    ∀ e ∈ certRowsW_18_9_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 324), (18, 11, 1, 324), (18, 11, 2, 324), (18, 11, 3, 324), (18, 11, 4, 324),
   (18, 11, 5, 324), (18, 11, 6, 324), (18, 11, 7, 324), (18, 11, 8, 324), (18, 11, 9, 324),
   (18, 11, 10, 252)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c10_pass :
    ∀ e ∈ certRowsW_18_9_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 266), (18, 12, 1, 266), (18, 12, 2, 266), (18, 12, 3, 266), (18, 12, 4, 266),
   (18, 12, 5, 266), (18, 12, 6, 266), (18, 12, 7, 266), (18, 12, 8, 266), (18, 12, 9, 266),
   (18, 12, 10, 266), (18, 12, 11, 196)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c11_pass :
    ∀ e ∈ certRowsW_18_9_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 206), (18, 13, 1, 206), (18, 13, 2, 206), (18, 13, 3, 206), (18, 13, 4, 206),
   (18, 13, 5, 206), (18, 13, 6, 206), (18, 13, 7, 206), (18, 13, 8, 206), (18, 13, 9, 206),
   (18, 13, 10, 206), (18, 13, 11, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c12_pass :
    ∀ e ∈ certRowsW_18_9_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 12, 138)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c13_pass :
    ∀ e ∈ certRowsW_18_9_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 148), (18, 14, 1, 148), (18, 14, 2, 148), (18, 14, 3, 148), (18, 14, 4, 148),
   (18, 14, 5, 148), (18, 14, 6, 148), (18, 14, 7, 148), (18, 14, 8, 148), (18, 14, 9, 148),
   (18, 14, 10, 148), (18, 14, 11, 148)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c14_pass :
    ∀ e ∈ certRowsW_18_9_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 12, 148), (18, 14, 13, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c15_pass :
    ∀ e ∈ certRowsW_18_9_1_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 92), (18, 15, 1, 92), (18, 15, 2, 92), (18, 15, 3, 92), (18, 15, 4, 92),
   (18, 15, 5, 92), (18, 15, 6, 92), (18, 15, 7, 92), (18, 15, 8, 92), (18, 15, 9, 92),
   (18, 15, 10, 92), (18, 15, 11, 92)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c16_pass :
    ∀ e ∈ certRowsW_18_9_1_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 12, 92), (18, 15, 13, 68), (18, 15, 14, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c17_pass :
    ∀ e ∈ certRowsW_18_9_1_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 0, 35), (18, 16, 1, 34), (18, 16, 2, 34), (18, 16, 3, 33), (18, 16, 4, 32),
   (18, 16, 5, 31), (18, 16, 6, 30), (18, 16, 7, 28), (18, 16, 8, 26), (18, 16, 9, 24),
   (18, 16, 10, 21), (18, 16, 11, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c18_pass :
    ∀ e ∈ certRowsW_18_9_1_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c18 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 12, 11), (18, 16, 13, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_18_9_1_c19_pass :
    ∀ e ∈ certRowsW_18_9_1_c19, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c19 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certTableW_18_g0 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((25 : ℚ) / 16, certRowsW_18_25_16_c0),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c1),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c2),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c3),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c4),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c5),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c6),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c7),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c8),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c9),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c10),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c11),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c12),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c13),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c14),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c15),
  ((25 : ℚ) / 16, certRowsW_18_25_16_c16),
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
  ((13 : ℚ) / 8, certRowsW_18_13_8_c14)
]

theorem certTableW_18_g0_pass :
    ∀ p ∈ certTableW_18_g0, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_25_16_c0_pass e he
  · exact certRowsW_18_25_16_c1_pass e he
  · exact certRowsW_18_25_16_c2_pass e he
  · exact certRowsW_18_25_16_c3_pass e he
  · exact certRowsW_18_25_16_c4_pass e he
  · exact certRowsW_18_25_16_c5_pass e he
  · exact certRowsW_18_25_16_c6_pass e he
  · exact certRowsW_18_25_16_c7_pass e he
  · exact certRowsW_18_25_16_c8_pass e he
  · exact certRowsW_18_25_16_c9_pass e he
  · exact certRowsW_18_25_16_c10_pass e he
  · exact certRowsW_18_25_16_c11_pass e he
  · exact certRowsW_18_25_16_c12_pass e he
  · exact certRowsW_18_25_16_c13_pass e he
  · exact certRowsW_18_25_16_c14_pass e he
  · exact certRowsW_18_25_16_c15_pass e he
  · exact certRowsW_18_25_16_c16_pass e he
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

def certTableW_18_g1 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((13 : ℚ) / 8, certRowsW_18_13_8_c15),
  ((13 : ℚ) / 8, certRowsW_18_13_8_c16),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c0),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c1),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c2),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c3),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c4),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c5),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c6),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c7),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c8),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c9),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c10),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c11),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c12),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c13),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c14),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c15),
  ((27 : ℚ) / 16, certRowsW_18_27_16_c16),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c0),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c1),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c2),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c3),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c4),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c5),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c6),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c7),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c8),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c9),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c10),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c11),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c12)
]

theorem certTableW_18_g1_pass :
    ∀ p ∈ certTableW_18_g1, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_13_8_c15_pass e he
  · exact certRowsW_18_13_8_c16_pass e he
  · exact certRowsW_18_27_16_c0_pass e he
  · exact certRowsW_18_27_16_c1_pass e he
  · exact certRowsW_18_27_16_c2_pass e he
  · exact certRowsW_18_27_16_c3_pass e he
  · exact certRowsW_18_27_16_c4_pass e he
  · exact certRowsW_18_27_16_c5_pass e he
  · exact certRowsW_18_27_16_c6_pass e he
  · exact certRowsW_18_27_16_c7_pass e he
  · exact certRowsW_18_27_16_c8_pass e he
  · exact certRowsW_18_27_16_c9_pass e he
  · exact certRowsW_18_27_16_c10_pass e he
  · exact certRowsW_18_27_16_c11_pass e he
  · exact certRowsW_18_27_16_c12_pass e he
  · exact certRowsW_18_27_16_c13_pass e he
  · exact certRowsW_18_27_16_c14_pass e he
  · exact certRowsW_18_27_16_c15_pass e he
  · exact certRowsW_18_27_16_c16_pass e he
  · exact certRowsW_18_29_16_c0_pass e he
  · exact certRowsW_18_29_16_c1_pass e he
  · exact certRowsW_18_29_16_c2_pass e he
  · exact certRowsW_18_29_16_c3_pass e he
  · exact certRowsW_18_29_16_c4_pass e he
  · exact certRowsW_18_29_16_c5_pass e he
  · exact certRowsW_18_29_16_c6_pass e he
  · exact certRowsW_18_29_16_c7_pass e he
  · exact certRowsW_18_29_16_c8_pass e he
  · exact certRowsW_18_29_16_c9_pass e he
  · exact certRowsW_18_29_16_c10_pass e he
  · exact certRowsW_18_29_16_c11_pass e he
  · exact certRowsW_18_29_16_c12_pass e he

def certTableW_18_g2 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((29 : ℚ) / 16, certRowsW_18_29_16_c13),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c14),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c15),
  ((29 : ℚ) / 16, certRowsW_18_29_16_c16),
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
  ((31 : ℚ) / 16, certRowsW_18_31_16_c0),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c1),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c2),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c3),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c4),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c5),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c6),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c7),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c8),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c9),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c10),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c11)
]

theorem certTableW_18_g2_pass :
    ∀ p ∈ certTableW_18_g2, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_29_16_c13_pass e he
  · exact certRowsW_18_29_16_c14_pass e he
  · exact certRowsW_18_29_16_c15_pass e he
  · exact certRowsW_18_29_16_c16_pass e he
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
  · exact certRowsW_18_31_16_c0_pass e he
  · exact certRowsW_18_31_16_c1_pass e he
  · exact certRowsW_18_31_16_c2_pass e he
  · exact certRowsW_18_31_16_c3_pass e he
  · exact certRowsW_18_31_16_c4_pass e he
  · exact certRowsW_18_31_16_c5_pass e he
  · exact certRowsW_18_31_16_c6_pass e he
  · exact certRowsW_18_31_16_c7_pass e he
  · exact certRowsW_18_31_16_c8_pass e he
  · exact certRowsW_18_31_16_c9_pass e he
  · exact certRowsW_18_31_16_c10_pass e he
  · exact certRowsW_18_31_16_c11_pass e he

def certTableW_18_g3 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((31 : ℚ) / 16, certRowsW_18_31_16_c12),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c13),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c14),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c15),
  ((31 : ℚ) / 16, certRowsW_18_31_16_c16),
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
  ((17 : ℚ) / 8, certRowsW_18_17_8_c9)
]

theorem certTableW_18_g3_pass :
    ∀ p ∈ certTableW_18_g3, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_31_16_c12_pass e he
  · exact certRowsW_18_31_16_c13_pass e he
  · exact certRowsW_18_31_16_c14_pass e he
  · exact certRowsW_18_31_16_c15_pass e he
  · exact certRowsW_18_31_16_c16_pass e he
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

def certTableW_18_g4 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((17 : ℚ) / 8, certRowsW_18_17_8_c10),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c11),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c12),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c13),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c14),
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
  ((37 : ℚ) / 16, certRowsW_18_37_16_c0),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c1),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c2),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c3),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c4),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c5),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c6),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c7),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c8),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c9)
]

theorem certTableW_18_g4_pass :
    ∀ p ∈ certTableW_18_g4, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_17_8_c10_pass e he
  · exact certRowsW_18_17_8_c11_pass e he
  · exact certRowsW_18_17_8_c12_pass e he
  · exact certRowsW_18_17_8_c13_pass e he
  · exact certRowsW_18_17_8_c14_pass e he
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

def certTableW_18_g5 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((37 : ℚ) / 16, certRowsW_18_37_16_c10),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c11),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c12),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c13),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c14),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c15),
  ((37 : ℚ) / 16, certRowsW_18_37_16_c16),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c1),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c2),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c3),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c4),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c5),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c6),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c7),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c8),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c9),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c10),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c11),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c12),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c13),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c14),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c15),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c2),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c3),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c4),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c5),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c6),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c7),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c8)
]

theorem certTableW_18_g5_pass :
    ∀ p ∈ certTableW_18_g5, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_37_16_c10_pass e he
  · exact certRowsW_18_37_16_c11_pass e he
  · exact certRowsW_18_37_16_c12_pass e he
  · exact certRowsW_18_37_16_c13_pass e he
  · exact certRowsW_18_37_16_c14_pass e he
  · exact certRowsW_18_37_16_c15_pass e he
  · exact certRowsW_18_37_16_c16_pass e he
  · exact certRowsW_18_19_8_c0_pass e he
  · exact certRowsW_18_19_8_c1_pass e he
  · exact certRowsW_18_19_8_c2_pass e he
  · exact certRowsW_18_19_8_c3_pass e he
  · exact certRowsW_18_19_8_c4_pass e he
  · exact certRowsW_18_19_8_c5_pass e he
  · exact certRowsW_18_19_8_c6_pass e he
  · exact certRowsW_18_19_8_c7_pass e he
  · exact certRowsW_18_19_8_c8_pass e he
  · exact certRowsW_18_19_8_c9_pass e he
  · exact certRowsW_18_19_8_c10_pass e he
  · exact certRowsW_18_19_8_c11_pass e he
  · exact certRowsW_18_19_8_c12_pass e he
  · exact certRowsW_18_19_8_c13_pass e he
  · exact certRowsW_18_19_8_c14_pass e he
  · exact certRowsW_18_19_8_c15_pass e he
  · exact certRowsW_18_5_2_c0_pass e he
  · exact certRowsW_18_5_2_c1_pass e he
  · exact certRowsW_18_5_2_c2_pass e he
  · exact certRowsW_18_5_2_c3_pass e he
  · exact certRowsW_18_5_2_c4_pass e he
  · exact certRowsW_18_5_2_c5_pass e he
  · exact certRowsW_18_5_2_c6_pass e he
  · exact certRowsW_18_5_2_c7_pass e he
  · exact certRowsW_18_5_2_c8_pass e he

def certTableW_18_g6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 2, certRowsW_18_5_2_c9),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c10),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c11),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c12),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c13),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c14),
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
  ((21 : ℚ) / 8, certRowsW_18_21_8_c0),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c1),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c2),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c3),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c4),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c5),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c6),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c7),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c8),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c9),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c10)
]

theorem certTableW_18_g6_pass :
    ∀ p ∈ certTableW_18_g6, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_5_2_c9_pass e he
  · exact certRowsW_18_5_2_c10_pass e he
  · exact certRowsW_18_5_2_c11_pass e he
  · exact certRowsW_18_5_2_c12_pass e he
  · exact certRowsW_18_5_2_c13_pass e he
  · exact certRowsW_18_5_2_c14_pass e he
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
  · exact certRowsW_18_21_8_c0_pass e he
  · exact certRowsW_18_21_8_c1_pass e he
  · exact certRowsW_18_21_8_c2_pass e he
  · exact certRowsW_18_21_8_c3_pass e he
  · exact certRowsW_18_21_8_c4_pass e he
  · exact certRowsW_18_21_8_c5_pass e he
  · exact certRowsW_18_21_8_c6_pass e he
  · exact certRowsW_18_21_8_c7_pass e he
  · exact certRowsW_18_21_8_c8_pass e he
  · exact certRowsW_18_21_8_c9_pass e he
  · exact certRowsW_18_21_8_c10_pass e he

def certTableW_18_g7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((21 : ℚ) / 8, certRowsW_18_21_8_c11),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c12),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c13),
  ((21 : ℚ) / 8, certRowsW_18_21_8_c14),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c3),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c4),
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
  ((11 : ℚ) / 4, certRowsW_18_11_4_c11)
]

theorem certTableW_18_g7_pass :
    ∀ p ∈ certTableW_18_g7, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_21_8_c11_pass e he
  · exact certRowsW_18_21_8_c12_pass e he
  · exact certRowsW_18_21_8_c13_pass e he
  · exact certRowsW_18_21_8_c14_pass e he
  · exact certRowsW_18_43_16_c0_pass e he
  · exact certRowsW_18_43_16_c1_pass e he
  · exact certRowsW_18_43_16_c2_pass e he
  · exact certRowsW_18_43_16_c3_pass e he
  · exact certRowsW_18_43_16_c4_pass e he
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

def certTableW_18_g8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((11 : ℚ) / 4, certRowsW_18_11_4_c12),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c13),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c14),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c8),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c9),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c10),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c11),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c12),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c13),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c1),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c2),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c3),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c4),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c5),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c6),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c7),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c8),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c9),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c10),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c0),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c1),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c2),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c3)
]

theorem certTableW_18_g8_pass :
    ∀ p ∈ certTableW_18_g8, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_11_4_c12_pass e he
  · exact certRowsW_18_11_4_c13_pass e he
  · exact certRowsW_18_11_4_c14_pass e he
  · exact certRowsW_18_45_16_c0_pass e he
  · exact certRowsW_18_45_16_c1_pass e he
  · exact certRowsW_18_45_16_c2_pass e he
  · exact certRowsW_18_45_16_c3_pass e he
  · exact certRowsW_18_45_16_c4_pass e he
  · exact certRowsW_18_45_16_c5_pass e he
  · exact certRowsW_18_45_16_c6_pass e he
  · exact certRowsW_18_45_16_c7_pass e he
  · exact certRowsW_18_45_16_c8_pass e he
  · exact certRowsW_18_45_16_c9_pass e he
  · exact certRowsW_18_45_16_c10_pass e he
  · exact certRowsW_18_45_16_c11_pass e he
  · exact certRowsW_18_45_16_c12_pass e he
  · exact certRowsW_18_45_16_c13_pass e he
  · exact certRowsW_18_23_8_c0_pass e he
  · exact certRowsW_18_23_8_c1_pass e he
  · exact certRowsW_18_23_8_c2_pass e he
  · exact certRowsW_18_23_8_c3_pass e he
  · exact certRowsW_18_23_8_c4_pass e he
  · exact certRowsW_18_23_8_c5_pass e he
  · exact certRowsW_18_23_8_c6_pass e he
  · exact certRowsW_18_23_8_c7_pass e he
  · exact certRowsW_18_23_8_c8_pass e he
  · exact certRowsW_18_23_8_c9_pass e he
  · exact certRowsW_18_23_8_c10_pass e he
  · exact certRowsW_18_47_16_c0_pass e he
  · exact certRowsW_18_47_16_c1_pass e he
  · exact certRowsW_18_47_16_c2_pass e he
  · exact certRowsW_18_47_16_c3_pass e he

def certTableW_18_g9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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
  ((47 : ℚ) / 16, certRowsW_18_47_16_c16),
  ((3 : ℚ), certRowsW_18_3_1_c0),
  ((3 : ℚ), certRowsW_18_3_1_c1),
  ((3 : ℚ), certRowsW_18_3_1_c2),
  ((3 : ℚ), certRowsW_18_3_1_c3),
  ((3 : ℚ), certRowsW_18_3_1_c4),
  ((3 : ℚ), certRowsW_18_3_1_c5),
  ((3 : ℚ), certRowsW_18_3_1_c6),
  ((3 : ℚ), certRowsW_18_3_1_c7),
  ((3 : ℚ), certRowsW_18_3_1_c8),
  ((3 : ℚ), certRowsW_18_3_1_c9),
  ((3 : ℚ), certRowsW_18_3_1_c10),
  ((3 : ℚ), certRowsW_18_3_1_c11),
  ((3 : ℚ), certRowsW_18_3_1_c12),
  ((3 : ℚ), certRowsW_18_3_1_c13),
  ((3 : ℚ), certRowsW_18_3_1_c14),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c0),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c1),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c2),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c3)
]

theorem certTableW_18_g9_pass :
    ∀ p ∈ certTableW_18_g9, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact certRowsW_18_47_16_c16_pass e he
  · exact certRowsW_18_3_1_c0_pass e he
  · exact certRowsW_18_3_1_c1_pass e he
  · exact certRowsW_18_3_1_c2_pass e he
  · exact certRowsW_18_3_1_c3_pass e he
  · exact certRowsW_18_3_1_c4_pass e he
  · exact certRowsW_18_3_1_c5_pass e he
  · exact certRowsW_18_3_1_c6_pass e he
  · exact certRowsW_18_3_1_c7_pass e he
  · exact certRowsW_18_3_1_c8_pass e he
  · exact certRowsW_18_3_1_c9_pass e he
  · exact certRowsW_18_3_1_c10_pass e he
  · exact certRowsW_18_3_1_c11_pass e he
  · exact certRowsW_18_3_1_c12_pass e he
  · exact certRowsW_18_3_1_c13_pass e he
  · exact certRowsW_18_3_1_c14_pass e he
  · exact certRowsW_18_49_16_c0_pass e he
  · exact certRowsW_18_49_16_c1_pass e he
  · exact certRowsW_18_49_16_c2_pass e he
  · exact certRowsW_18_49_16_c3_pass e he

def certTableW_18_g10 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((49 : ℚ) / 16, certRowsW_18_49_16_c4),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c5),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c6),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c7),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c8),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c9),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c10),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c11),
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
  ((13 : ℚ) / 4, certRowsW_18_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c1),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c2),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c3),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c4),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c5),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c6),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c7)
]

theorem certTableW_18_g10_pass :
    ∀ p ∈ certTableW_18_g10, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_49_16_c4_pass e he
  · exact certRowsW_18_49_16_c5_pass e he
  · exact certRowsW_18_49_16_c6_pass e he
  · exact certRowsW_18_49_16_c7_pass e he
  · exact certRowsW_18_49_16_c8_pass e he
  · exact certRowsW_18_49_16_c9_pass e he
  · exact certRowsW_18_49_16_c10_pass e he
  · exact certRowsW_18_49_16_c11_pass e he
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
  · exact certRowsW_18_13_4_c0_pass e he
  · exact certRowsW_18_13_4_c1_pass e he
  · exact certRowsW_18_13_4_c2_pass e he
  · exact certRowsW_18_13_4_c3_pass e he
  · exact certRowsW_18_13_4_c4_pass e he
  · exact certRowsW_18_13_4_c5_pass e he
  · exact certRowsW_18_13_4_c6_pass e he
  · exact certRowsW_18_13_4_c7_pass e he

def certTableW_18_g11 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((13 : ℚ) / 4, certRowsW_18_13_4_c8),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c9),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c10),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c11),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c0),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c1),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c2),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c3),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c4),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c5),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c6),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c7),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c8),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c9),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c10),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c11),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c12),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c13),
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
  ((27 : ℚ) / 8, certRowsW_18_27_8_c13)
]

theorem certTableW_18_g11_pass :
    ∀ p ∈ certTableW_18_g11, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_13_4_c8_pass e he
  · exact certRowsW_18_13_4_c9_pass e he
  · exact certRowsW_18_13_4_c10_pass e he
  · exact certRowsW_18_13_4_c11_pass e he
  · exact certRowsW_18_53_16_c0_pass e he
  · exact certRowsW_18_53_16_c1_pass e he
  · exact certRowsW_18_53_16_c2_pass e he
  · exact certRowsW_18_53_16_c3_pass e he
  · exact certRowsW_18_53_16_c4_pass e he
  · exact certRowsW_18_53_16_c5_pass e he
  · exact certRowsW_18_53_16_c6_pass e he
  · exact certRowsW_18_53_16_c7_pass e he
  · exact certRowsW_18_53_16_c8_pass e he
  · exact certRowsW_18_53_16_c9_pass e he
  · exact certRowsW_18_53_16_c10_pass e he
  · exact certRowsW_18_53_16_c11_pass e he
  · exact certRowsW_18_53_16_c12_pass e he
  · exact certRowsW_18_53_16_c13_pass e he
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

def certTableW_18_g12 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((27 : ℚ) / 8, certRowsW_18_27_8_c14),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c0),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c1),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c2),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c3),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c4),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c5),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c6),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c7),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c8),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c9),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c10),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c11),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c12),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c13),
  ((7 : ℚ) / 2, certRowsW_18_7_2_c14),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c0),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c1),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c2),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c3),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c4),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c5),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c6),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c7),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c8),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c9),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c10),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c11),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c12),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c13),
  ((29 : ℚ) / 8, certRowsW_18_29_8_c14),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c0)
]

theorem certTableW_18_g12_pass :
    ∀ p ∈ certTableW_18_g12, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_27_8_c14_pass e he
  · exact certRowsW_18_7_2_c0_pass e he
  · exact certRowsW_18_7_2_c1_pass e he
  · exact certRowsW_18_7_2_c2_pass e he
  · exact certRowsW_18_7_2_c3_pass e he
  · exact certRowsW_18_7_2_c4_pass e he
  · exact certRowsW_18_7_2_c5_pass e he
  · exact certRowsW_18_7_2_c6_pass e he
  · exact certRowsW_18_7_2_c7_pass e he
  · exact certRowsW_18_7_2_c8_pass e he
  · exact certRowsW_18_7_2_c9_pass e he
  · exact certRowsW_18_7_2_c10_pass e he
  · exact certRowsW_18_7_2_c11_pass e he
  · exact certRowsW_18_7_2_c12_pass e he
  · exact certRowsW_18_7_2_c13_pass e he
  · exact certRowsW_18_7_2_c14_pass e he
  · exact certRowsW_18_29_8_c0_pass e he
  · exact certRowsW_18_29_8_c1_pass e he
  · exact certRowsW_18_29_8_c2_pass e he
  · exact certRowsW_18_29_8_c3_pass e he
  · exact certRowsW_18_29_8_c4_pass e he
  · exact certRowsW_18_29_8_c5_pass e he
  · exact certRowsW_18_29_8_c6_pass e he
  · exact certRowsW_18_29_8_c7_pass e he
  · exact certRowsW_18_29_8_c8_pass e he
  · exact certRowsW_18_29_8_c9_pass e he
  · exact certRowsW_18_29_8_c10_pass e he
  · exact certRowsW_18_29_8_c11_pass e he
  · exact certRowsW_18_29_8_c12_pass e he
  · exact certRowsW_18_29_8_c13_pass e he
  · exact certRowsW_18_29_8_c14_pass e he
  · exact certRowsW_18_15_4_c0_pass e he

def certTableW_18_g13 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((15 : ℚ) / 4, certRowsW_18_15_4_c1),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c2),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c3),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c4),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c5),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c6),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c7),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c8),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c9),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c10),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c11),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c12),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c13),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c14),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c0),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c1),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c2),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c3),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c4),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c5),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c6),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c7),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c8),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c9),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c10),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c11),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c12),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c13),
  ((31 : ℚ) / 8, certRowsW_18_31_8_c14),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c0),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c1),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c2)
]

theorem certTableW_18_g13_pass :
    ∀ p ∈ certTableW_18_g13, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_15_4_c1_pass e he
  · exact certRowsW_18_15_4_c2_pass e he
  · exact certRowsW_18_15_4_c3_pass e he
  · exact certRowsW_18_15_4_c4_pass e he
  · exact certRowsW_18_15_4_c5_pass e he
  · exact certRowsW_18_15_4_c6_pass e he
  · exact certRowsW_18_15_4_c7_pass e he
  · exact certRowsW_18_15_4_c8_pass e he
  · exact certRowsW_18_15_4_c9_pass e he
  · exact certRowsW_18_15_4_c10_pass e he
  · exact certRowsW_18_15_4_c11_pass e he
  · exact certRowsW_18_15_4_c12_pass e he
  · exact certRowsW_18_15_4_c13_pass e he
  · exact certRowsW_18_15_4_c14_pass e he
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
  · exact certRowsW_18_31_8_c10_pass e he
  · exact certRowsW_18_31_8_c11_pass e he
  · exact certRowsW_18_31_8_c12_pass e he
  · exact certRowsW_18_31_8_c13_pass e he
  · exact certRowsW_18_31_8_c14_pass e he
  · exact certRowsW_18_67_16_c0_pass e he
  · exact certRowsW_18_67_16_c1_pass e he
  · exact certRowsW_18_67_16_c2_pass e he

def certTableW_18_g14 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((67 : ℚ) / 16, certRowsW_18_67_16_c3),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c4),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c5),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c6),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c7),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c8),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c9),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c10),
  ((67 : ℚ) / 16, certRowsW_18_67_16_c11),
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
  ((69 : ℚ) / 16, certRowsW_18_69_16_c11),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c12),
  ((69 : ℚ) / 16, certRowsW_18_69_16_c13),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c0),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c1),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c2),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c3),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c4),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c5),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c6),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c7),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c8)
]

theorem certTableW_18_g14_pass :
    ∀ p ∈ certTableW_18_g14, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_67_16_c3_pass e he
  · exact certRowsW_18_67_16_c4_pass e he
  · exact certRowsW_18_67_16_c5_pass e he
  · exact certRowsW_18_67_16_c6_pass e he
  · exact certRowsW_18_67_16_c7_pass e he
  · exact certRowsW_18_67_16_c8_pass e he
  · exact certRowsW_18_67_16_c9_pass e he
  · exact certRowsW_18_67_16_c10_pass e he
  · exact certRowsW_18_67_16_c11_pass e he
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
  · exact certRowsW_18_69_16_c12_pass e he
  · exact certRowsW_18_69_16_c13_pass e he
  · exact certRowsW_18_79_16_c0_pass e he
  · exact certRowsW_18_79_16_c1_pass e he
  · exact certRowsW_18_79_16_c2_pass e he
  · exact certRowsW_18_79_16_c3_pass e he
  · exact certRowsW_18_79_16_c4_pass e he
  · exact certRowsW_18_79_16_c5_pass e he
  · exact certRowsW_18_79_16_c6_pass e he
  · exact certRowsW_18_79_16_c7_pass e he
  · exact certRowsW_18_79_16_c8_pass e he

def certTableW_18_g15 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((79 : ℚ) / 16, certRowsW_18_79_16_c9),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c10),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c11),
  ((79 : ℚ) / 16, certRowsW_18_79_16_c12),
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
  ((11 : ℚ) / 2, certRowsW_18_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c1),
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
  ((6 : ℚ), certRowsW_18_6_1_c0),
  ((6 : ℚ), certRowsW_18_6_1_c1),
  ((6 : ℚ), certRowsW_18_6_1_c2),
  ((6 : ℚ), certRowsW_18_6_1_c3)
]

theorem certTableW_18_g15_pass :
    ∀ p ∈ certTableW_18_g15, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_79_16_c9_pass e he
  · exact certRowsW_18_79_16_c10_pass e he
  · exact certRowsW_18_79_16_c11_pass e he
  · exact certRowsW_18_79_16_c12_pass e he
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
  · exact certRowsW_18_11_2_c0_pass e he
  · exact certRowsW_18_11_2_c1_pass e he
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
  · exact certRowsW_18_6_1_c0_pass e he
  · exact certRowsW_18_6_1_c1_pass e he
  · exact certRowsW_18_6_1_c2_pass e he
  · exact certRowsW_18_6_1_c3_pass e he

def certTableW_18_g16 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((6 : ℚ), certRowsW_18_6_1_c4),
  ((6 : ℚ), certRowsW_18_6_1_c5),
  ((6 : ℚ), certRowsW_18_6_1_c6),
  ((6 : ℚ), certRowsW_18_6_1_c7),
  ((6 : ℚ), certRowsW_18_6_1_c8),
  ((6 : ℚ), certRowsW_18_6_1_c9),
  ((6 : ℚ), certRowsW_18_6_1_c10),
  ((6 : ℚ), certRowsW_18_6_1_c11),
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

theorem certTableW_18_g16_pass :
    ∀ p ∈ certTableW_18_g16, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_18_g16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_6_1_c4_pass e he
  · exact certRowsW_18_6_1_c5_pass e he
  · exact certRowsW_18_6_1_c6_pass e he
  · exact certRowsW_18_6_1_c7_pass e he
  · exact certRowsW_18_6_1_c8_pass e he
  · exact certRowsW_18_6_1_c9_pass e he
  · exact certRowsW_18_6_1_c10_pass e he
  · exact certRowsW_18_6_1_c11_pass e he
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
  certTableW_18_g0 ++ (certTableW_18_g1 ++ (certTableW_18_g2 ++ (certTableW_18_g3 ++ (certTableW_18_g4 ++ (certTableW_18_g5 ++ (certTableW_18_g6 ++ (certTableW_18_g7 ++ (certTableW_18_g8 ++ (certTableW_18_g9 ++ (certTableW_18_g10 ++ (certTableW_18_g11 ++ (certTableW_18_g12 ++ (certTableW_18_g13 ++ (certTableW_18_g14 ++ (certTableW_18_g15 ++ (certTableW_18_g16))))))))))))))))

theorem certTableW_18_pass :
    ∀ p ∈ certTableW_18, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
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
  exact certTableW_18_g16_pass p hp e he

/-! ## Per-Slice Tables (`n = 18`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 25/16`, `M = 512`. -/
def tableRppW_18_25_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 594), (18, 3, 1, 594),
   (18, 3, 2, 421), (18, 4, 0, 618), (18, 4, 1, 618), (18, 4, 2, 618), (18, 4, 3, 466),
   (18, 5, 0, 620), (18, 5, 1, 620), (18, 5, 2, 620), (18, 5, 3, 620), (18, 5, 4, 490),
   (18, 6, 0, 606), (18, 6, 1, 606), (18, 6, 2, 606), (18, 6, 3, 606), (18, 6, 4, 606),
   (18, 6, 5, 492), (18, 7, 0, 579), (18, 7, 1, 579), (18, 7, 2, 579), (18, 7, 3, 579),
   (18, 7, 4, 579), (18, 7, 5, 579), (18, 7, 6, 478), (18, 8, 0, 541), (18, 8, 1, 541),
   (18, 8, 2, 541), (18, 8, 3, 541), (18, 8, 4, 541), (18, 8, 5, 541), (18, 8, 6, 541),
   (18, 8, 7, 451), (18, 9, 0, 495), (18, 9, 1, 495), (18, 9, 2, 495), (18, 9, 3, 495),
   (18, 9, 4, 495), (18, 9, 5, 495), (18, 9, 6, 495), (18, 9, 7, 495), (18, 9, 8, 413),
   (18, 10, 0, 442), (18, 10, 1, 442), (18, 10, 2, 442), (18, 10, 3, 442), (18, 10, 4, 442),
   (18, 10, 5, 442), (18, 10, 6, 442), (18, 10, 7, 442), (18, 10, 8, 442), (18, 10, 9, 367),
   (18, 11, 0, 384), (18, 11, 1, 384), (18, 11, 2, 384), (18, 11, 3, 384), (18, 11, 4, 384),
   (18, 11, 5, 384), (18, 11, 6, 384), (18, 11, 7, 384), (18, 11, 8, 384), (18, 11, 9, 384),
   (18, 11, 10, 314), (18, 12, 0, 321), (18, 12, 1, 321), (18, 12, 2, 321), (18, 12, 3, 321),
   (18, 12, 4, 321), (18, 12, 5, 321), (18, 12, 6, 321), (18, 12, 7, 321), (18, 12, 8, 321),
   (18, 12, 9, 321), (18, 12, 10, 321), (18, 12, 11, 256), (18, 13, 0, 257), (18, 13, 1, 257),
   (18, 13, 2, 257), (18, 13, 3, 257), (18, 13, 4, 257), (18, 13, 5, 257), (18, 13, 6, 257),
   (18, 13, 7, 257), (18, 13, 8, 257), (18, 13, 9, 257), (18, 13, 10, 257), (18, 13, 11, 257),
   (18, 13, 12, 193), (18, 14, 0, 191), (18, 14, 1, 191), (18, 14, 2, 191), (18, 14, 3, 191),
   (18, 14, 4, 191), (18, 14, 5, 191), (18, 14, 6, 191), (18, 14, 7, 191), (18, 14, 8, 191),
   (18, 14, 9, 191), (18, 14, 10, 191), (18, 14, 11, 191), (18, 14, 12, 191), (18, 14, 13, 129),
   (18, 15, 0, 126), (18, 15, 1, 126), (18, 15, 2, 126), (18, 15, 3, 126), (18, 15, 4, 126),
   (18, 15, 5, 126), (18, 15, 6, 126), (18, 15, 7, 126), (18, 15, 8, 126), (18, 15, 9, 126),
   (18, 15, 10, 126), (18, 15, 11, 126), (18, 15, 12, 126), (18, 15, 13, 105), (18, 15, 14, 63),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 37), (18, 16, 12, 37), (18, 16, 13, 32), (18, 16, 14, 20)]

theorem tableRppW_18_25_16_pass :
    ∀ e ∈ tableRppW_18_25_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 13/8`, `M = 512`. -/
def tableRppW_18_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 593), (18, 3, 1, 593),
   (18, 3, 2, 421), (18, 4, 0, 616), (18, 4, 1, 616), (18, 4, 2, 616), (18, 4, 3, 465),
   (18, 5, 0, 618), (18, 5, 1, 618), (18, 5, 2, 618), (18, 5, 3, 618), (18, 5, 4, 488),
   (18, 6, 0, 604), (18, 6, 1, 604), (18, 6, 2, 604), (18, 6, 3, 604), (18, 6, 4, 604),
   (18, 6, 5, 490), (18, 7, 0, 577), (18, 7, 1, 577), (18, 7, 2, 577), (18, 7, 3, 577),
   (18, 7, 4, 577), (18, 7, 5, 577), (18, 7, 6, 476), (18, 8, 0, 539), (18, 8, 1, 539),
   (18, 8, 2, 539), (18, 8, 3, 539), (18, 8, 4, 539), (18, 8, 5, 539), (18, 8, 6, 539),
   (18, 8, 7, 449), (18, 9, 0, 493), (18, 9, 1, 493), (18, 9, 2, 493), (18, 9, 3, 493),
   (18, 9, 4, 493), (18, 9, 5, 493), (18, 9, 6, 493), (18, 9, 7, 493), (18, 9, 8, 411),
   (18, 10, 0, 440), (18, 10, 1, 440), (18, 10, 2, 440), (18, 10, 3, 440), (18, 10, 4, 440),
   (18, 10, 5, 440), (18, 10, 6, 440), (18, 10, 7, 440), (18, 10, 8, 440), (18, 10, 9, 365),
   (18, 11, 0, 382), (18, 11, 1, 382), (18, 11, 2, 382), (18, 11, 3, 382), (18, 11, 4, 382),
   (18, 11, 5, 382), (18, 11, 6, 382), (18, 11, 7, 382), (18, 11, 8, 382), (18, 11, 9, 382),
   (18, 11, 10, 312), (18, 12, 0, 320), (18, 12, 1, 320), (18, 12, 2, 320), (18, 12, 3, 320),
   (18, 12, 4, 320), (18, 12, 5, 320), (18, 12, 6, 320), (18, 12, 7, 320), (18, 12, 8, 320),
   (18, 12, 9, 320), (18, 12, 10, 320), (18, 12, 11, 254), (18, 13, 0, 255), (18, 13, 1, 255),
   (18, 13, 2, 255), (18, 13, 3, 255), (18, 13, 4, 255), (18, 13, 5, 255), (18, 13, 6, 255),
   (18, 13, 7, 255), (18, 13, 8, 255), (18, 13, 9, 255), (18, 13, 10, 255), (18, 13, 11, 255),
   (18, 13, 12, 192), (18, 14, 0, 189), (18, 14, 1, 189), (18, 14, 2, 189), (18, 14, 3, 189),
   (18, 14, 4, 189), (18, 14, 5, 189), (18, 14, 6, 189), (18, 14, 7, 189), (18, 14, 8, 189),
   (18, 14, 9, 189), (18, 14, 10, 189), (18, 14, 11, 189), (18, 14, 12, 189), (18, 14, 13, 127),
   (18, 15, 0, 125), (18, 15, 1, 125), (18, 15, 2, 125), (18, 15, 3, 125), (18, 15, 4, 125),
   (18, 15, 5, 125), (18, 15, 6, 125), (18, 15, 7, 125), (18, 15, 8, 125), (18, 15, 9, 125),
   (18, 15, 10, 125), (18, 15, 11, 125), (18, 15, 12, 125), (18, 15, 13, 104), (18, 15, 14, 61),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 37), (18, 16, 12, 37), (18, 16, 13, 31), (18, 16, 14, 19)]

theorem tableRppW_18_13_8_pass :
    ∀ e ∈ tableRppW_18_13_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 27/16`, `M = 512`. -/
def tableRppW_18_27_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 592), (18, 3, 1, 592),
   (18, 3, 2, 421), (18, 4, 0, 615), (18, 4, 1, 615), (18, 4, 2, 615), (18, 4, 3, 464),
   (18, 5, 0, 617), (18, 5, 1, 617), (18, 5, 2, 617), (18, 5, 3, 617), (18, 5, 4, 487),
   (18, 6, 0, 603), (18, 6, 1, 603), (18, 6, 2, 603), (18, 6, 3, 603), (18, 6, 4, 603),
   (18, 6, 5, 489), (18, 7, 0, 575), (18, 7, 1, 575), (18, 7, 2, 575), (18, 7, 3, 575),
   (18, 7, 4, 575), (18, 7, 5, 575), (18, 7, 6, 475), (18, 8, 0, 538), (18, 8, 1, 538),
   (18, 8, 2, 538), (18, 8, 3, 538), (18, 8, 4, 538), (18, 8, 5, 538), (18, 8, 6, 538),
   (18, 8, 7, 447), (18, 9, 0, 492), (18, 9, 1, 492), (18, 9, 2, 492), (18, 9, 3, 492),
   (18, 9, 4, 492), (18, 9, 5, 492), (18, 9, 6, 492), (18, 9, 7, 492), (18, 9, 8, 410),
   (18, 10, 0, 439), (18, 10, 1, 439), (18, 10, 2, 439), (18, 10, 3, 439), (18, 10, 4, 439),
   (18, 10, 5, 439), (18, 10, 6, 439), (18, 10, 7, 439), (18, 10, 8, 439), (18, 10, 9, 364),
   (18, 11, 0, 381), (18, 11, 1, 381), (18, 11, 2, 381), (18, 11, 3, 381), (18, 11, 4, 381),
   (18, 11, 5, 381), (18, 11, 6, 381), (18, 11, 7, 381), (18, 11, 8, 381), (18, 11, 9, 381),
   (18, 11, 10, 311), (18, 12, 0, 319), (18, 12, 1, 319), (18, 12, 2, 319), (18, 12, 3, 319),
   (18, 12, 4, 319), (18, 12, 5, 319), (18, 12, 6, 319), (18, 12, 7, 319), (18, 12, 8, 319),
   (18, 12, 9, 319), (18, 12, 10, 319), (18, 12, 11, 253), (18, 13, 0, 254), (18, 13, 1, 254),
   (18, 13, 2, 254), (18, 13, 3, 254), (18, 13, 4, 254), (18, 13, 5, 254), (18, 13, 6, 254),
   (18, 13, 7, 254), (18, 13, 8, 254), (18, 13, 9, 254), (18, 13, 10, 254), (18, 13, 11, 254),
   (18, 13, 12, 191), (18, 14, 0, 188), (18, 14, 1, 188), (18, 14, 2, 188), (18, 14, 3, 188),
   (18, 14, 4, 188), (18, 14, 5, 188), (18, 14, 6, 188), (18, 14, 7, 188), (18, 14, 8, 188),
   (18, 14, 9, 188), (18, 14, 10, 188), (18, 14, 11, 188), (18, 14, 12, 188), (18, 14, 13, 126),
   (18, 15, 0, 124), (18, 15, 1, 124), (18, 15, 2, 124), (18, 15, 3, 124), (18, 15, 4, 124),
   (18, 15, 5, 124), (18, 15, 6, 124), (18, 15, 7, 124), (18, 15, 8, 124), (18, 15, 9, 124),
   (18, 15, 10, 124), (18, 15, 11, 124), (18, 15, 12, 124), (18, 15, 13, 103), (18, 15, 14, 60),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 37), (18, 16, 12, 37), (18, 16, 13, 30), (18, 16, 14, 18)]

theorem tableRppW_18_27_16_pass :
    ∀ e ∈ tableRppW_18_27_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 29/16`, `M = 512`. -/
def tableRppW_18_29_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 589), (18, 3, 1, 589),
   (18, 3, 2, 421), (18, 4, 0, 612), (18, 4, 1, 612), (18, 4, 2, 612), (18, 4, 3, 461),
   (18, 5, 0, 614), (18, 5, 1, 614), (18, 5, 2, 614), (18, 5, 3, 614), (18, 5, 4, 484),
   (18, 6, 0, 600), (18, 6, 1, 600), (18, 6, 2, 600), (18, 6, 3, 600), (18, 6, 4, 600),
   (18, 6, 5, 486), (18, 7, 0, 572), (18, 7, 1, 572), (18, 7, 2, 572), (18, 7, 3, 572),
   (18, 7, 4, 572), (18, 7, 5, 572), (18, 7, 6, 472), (18, 8, 0, 535), (18, 8, 1, 535),
   (18, 8, 2, 535), (18, 8, 3, 535), (18, 8, 4, 535), (18, 8, 5, 535), (18, 8, 6, 535),
   (18, 8, 7, 444), (18, 9, 0, 489), (18, 9, 1, 489), (18, 9, 2, 489), (18, 9, 3, 489),
   (18, 9, 4, 489), (18, 9, 5, 489), (18, 9, 6, 489), (18, 9, 7, 489), (18, 9, 8, 407),
   (18, 10, 0, 436), (18, 10, 1, 436), (18, 10, 2, 436), (18, 10, 3, 436), (18, 10, 4, 436),
   (18, 10, 5, 436), (18, 10, 6, 436), (18, 10, 7, 436), (18, 10, 8, 436), (18, 10, 9, 361),
   (18, 11, 0, 378), (18, 11, 1, 378), (18, 11, 2, 378), (18, 11, 3, 378), (18, 11, 4, 378),
   (18, 11, 5, 378), (18, 11, 6, 378), (18, 11, 7, 378), (18, 11, 8, 378), (18, 11, 9, 378),
   (18, 11, 10, 308), (18, 12, 0, 316), (18, 12, 1, 316), (18, 12, 2, 316), (18, 12, 3, 316),
   (18, 12, 4, 316), (18, 12, 5, 316), (18, 12, 6, 316), (18, 12, 7, 316), (18, 12, 8, 316),
   (18, 12, 9, 316), (18, 12, 10, 316), (18, 12, 11, 250), (18, 13, 0, 251), (18, 13, 1, 251),
   (18, 13, 2, 251), (18, 13, 3, 251), (18, 13, 4, 251), (18, 13, 5, 251), (18, 13, 6, 251),
   (18, 13, 7, 251), (18, 13, 8, 251), (18, 13, 9, 251), (18, 13, 10, 251), (18, 13, 11, 251),
   (18, 13, 12, 188), (18, 14, 0, 186), (18, 14, 1, 186), (18, 14, 2, 186), (18, 14, 3, 186),
   (18, 14, 4, 186), (18, 14, 5, 186), (18, 14, 6, 186), (18, 14, 7, 186), (18, 14, 8, 186),
   (18, 14, 9, 186), (18, 14, 10, 186), (18, 14, 11, 186), (18, 14, 12, 186), (18, 14, 13, 123),
   (18, 15, 0, 122), (18, 15, 1, 122), (18, 15, 2, 122), (18, 15, 3, 122), (18, 15, 4, 122),
   (18, 15, 5, 122), (18, 15, 6, 122), (18, 15, 7, 122), (18, 15, 8, 122), (18, 15, 9, 122),
   (18, 15, 10, 122), (18, 15, 11, 122), (18, 15, 12, 122), (18, 15, 13, 101), (18, 15, 14, 58),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 37), (18, 16, 12, 35), (18, 16, 13, 28), (18, 16, 14, 17)]

theorem tableRppW_18_29_16_pass :
    ∀ e ∈ tableRppW_18_29_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 15/8`, `M = 512`. -/
def tableRppW_18_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 588), (18, 3, 1, 588),
   (18, 3, 2, 421), (18, 4, 0, 610), (18, 4, 1, 610), (18, 4, 2, 610), (18, 4, 3, 460),
   (18, 5, 0, 612), (18, 5, 1, 612), (18, 5, 2, 612), (18, 5, 3, 612), (18, 5, 4, 482),
   (18, 6, 0, 598), (18, 6, 1, 598), (18, 6, 2, 598), (18, 6, 3, 598), (18, 6, 4, 598),
   (18, 6, 5, 484), (18, 7, 0, 571), (18, 7, 1, 571), (18, 7, 2, 571), (18, 7, 3, 571),
   (18, 7, 4, 571), (18, 7, 5, 571), (18, 7, 6, 470), (18, 8, 0, 533), (18, 8, 1, 533),
   (18, 8, 2, 533), (18, 8, 3, 533), (18, 8, 4, 533), (18, 8, 5, 533), (18, 8, 6, 533),
   (18, 8, 7, 443), (18, 9, 0, 487), (18, 9, 1, 487), (18, 9, 2, 487), (18, 9, 3, 487),
   (18, 9, 4, 487), (18, 9, 5, 487), (18, 9, 6, 487), (18, 9, 7, 487), (18, 9, 8, 405),
   (18, 10, 0, 435), (18, 10, 1, 435), (18, 10, 2, 435), (18, 10, 3, 435), (18, 10, 4, 435),
   (18, 10, 5, 435), (18, 10, 6, 435), (18, 10, 7, 435), (18, 10, 8, 435), (18, 10, 9, 359),
   (18, 11, 0, 377), (18, 11, 1, 377), (18, 11, 2, 377), (18, 11, 3, 377), (18, 11, 4, 377),
   (18, 11, 5, 377), (18, 11, 6, 377), (18, 11, 7, 377), (18, 11, 8, 377), (18, 11, 9, 377),
   (18, 11, 10, 307), (18, 12, 0, 315), (18, 12, 1, 315), (18, 12, 2, 315), (18, 12, 3, 315),
   (18, 12, 4, 315), (18, 12, 5, 315), (18, 12, 6, 315), (18, 12, 7, 315), (18, 12, 8, 315),
   (18, 12, 9, 315), (18, 12, 10, 315), (18, 12, 11, 249), (18, 13, 0, 250), (18, 13, 1, 250),
   (18, 13, 2, 250), (18, 13, 3, 250), (18, 13, 4, 250), (18, 13, 5, 250), (18, 13, 6, 250),
   (18, 13, 7, 250), (18, 13, 8, 250), (18, 13, 9, 250), (18, 13, 10, 250), (18, 13, 11, 250),
   (18, 13, 12, 187), (18, 14, 0, 185), (18, 14, 1, 185), (18, 14, 2, 185), (18, 14, 3, 185),
   (18, 14, 4, 185), (18, 14, 5, 185), (18, 14, 6, 185), (18, 14, 7, 185), (18, 14, 8, 185),
   (18, 14, 9, 185), (18, 14, 10, 185), (18, 14, 11, 185), (18, 14, 12, 185), (18, 14, 13, 122),
   (18, 15, 0, 121), (18, 15, 1, 121), (18, 15, 2, 121), (18, 15, 3, 121), (18, 15, 4, 121),
   (18, 15, 5, 121), (18, 15, 6, 121), (18, 15, 7, 121), (18, 15, 8, 121), (18, 15, 9, 121),
   (18, 15, 10, 121), (18, 15, 11, 121), (18, 15, 12, 121), (18, 15, 13, 100), (18, 15, 14, 57),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 37), (18, 16, 12, 35), (18, 16, 13, 27), (18, 16, 14, 16)]

theorem tableRppW_18_15_8_pass :
    ∀ e ∈ tableRppW_18_15_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 31/16`, `M = 512`. -/
def tableRppW_18_31_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 586), (18, 3, 1, 586),
   (18, 3, 2, 421), (18, 4, 0, 609), (18, 4, 1, 609), (18, 4, 2, 609), (18, 4, 3, 458),
   (18, 5, 0, 611), (18, 5, 1, 611), (18, 5, 2, 611), (18, 5, 3, 611), (18, 5, 4, 481),
   (18, 6, 0, 597), (18, 6, 1, 597), (18, 6, 2, 597), (18, 6, 3, 597), (18, 6, 4, 597),
   (18, 6, 5, 483), (18, 7, 0, 570), (18, 7, 1, 570), (18, 7, 2, 570), (18, 7, 3, 570),
   (18, 7, 4, 570), (18, 7, 5, 570), (18, 7, 6, 469), (18, 8, 0, 532), (18, 8, 1, 532),
   (18, 8, 2, 532), (18, 8, 3, 532), (18, 8, 4, 532), (18, 8, 5, 532), (18, 8, 6, 532),
   (18, 8, 7, 442), (18, 9, 0, 486), (18, 9, 1, 486), (18, 9, 2, 486), (18, 9, 3, 486),
   (18, 9, 4, 486), (18, 9, 5, 486), (18, 9, 6, 486), (18, 9, 7, 486), (18, 9, 8, 404),
   (18, 10, 0, 433), (18, 10, 1, 433), (18, 10, 2, 433), (18, 10, 3, 433), (18, 10, 4, 433),
   (18, 10, 5, 433), (18, 10, 6, 433), (18, 10, 7, 433), (18, 10, 8, 433), (18, 10, 9, 358),
   (18, 11, 0, 375), (18, 11, 1, 375), (18, 11, 2, 375), (18, 11, 3, 375), (18, 11, 4, 375),
   (18, 11, 5, 375), (18, 11, 6, 375), (18, 11, 7, 375), (18, 11, 8, 375), (18, 11, 9, 375),
   (18, 11, 10, 305), (18, 12, 0, 313), (18, 12, 1, 313), (18, 12, 2, 313), (18, 12, 3, 313),
   (18, 12, 4, 313), (18, 12, 5, 313), (18, 12, 6, 313), (18, 12, 7, 313), (18, 12, 8, 313),
   (18, 12, 9, 313), (18, 12, 10, 313), (18, 12, 11, 247), (18, 13, 0, 249), (18, 13, 1, 249),
   (18, 13, 2, 249), (18, 13, 3, 249), (18, 13, 4, 249), (18, 13, 5, 249), (18, 13, 6, 249),
   (18, 13, 7, 249), (18, 13, 8, 249), (18, 13, 9, 249), (18, 13, 10, 249), (18, 13, 11, 249),
   (18, 13, 12, 185), (18, 14, 0, 184), (18, 14, 1, 184), (18, 14, 2, 184), (18, 14, 3, 184),
   (18, 14, 4, 184), (18, 14, 5, 184), (18, 14, 6, 184), (18, 14, 7, 184), (18, 14, 8, 184),
   (18, 14, 9, 184), (18, 14, 10, 184), (18, 14, 11, 184), (18, 14, 12, 184), (18, 14, 13, 121),
   (18, 15, 0, 121), (18, 15, 1, 121), (18, 15, 2, 121), (18, 15, 3, 121), (18, 15, 4, 121),
   (18, 15, 5, 121), (18, 15, 6, 121), (18, 15, 7, 121), (18, 15, 8, 121), (18, 15, 9, 121),
   (18, 15, 10, 121), (18, 15, 11, 121), (18, 15, 12, 121), (18, 15, 13, 99), (18, 15, 14, 56),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 37), (18, 16, 12, 34), (18, 16, 13, 27), (18, 16, 14, 15)]

theorem tableRppW_18_31_16_pass :
    ∀ e ∈ tableRppW_18_31_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 33/16`, `M = 512`. -/
def tableRppW_18_33_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 584), (18, 3, 1, 584),
   (18, 3, 2, 421), (18, 4, 0, 606), (18, 4, 1, 606), (18, 4, 2, 606), (18, 4, 3, 456),
   (18, 5, 0, 608), (18, 5, 1, 608), (18, 5, 2, 608), (18, 5, 3, 608), (18, 5, 4, 478),
   (18, 6, 0, 594), (18, 6, 1, 594), (18, 6, 2, 594), (18, 6, 3, 594), (18, 6, 4, 594),
   (18, 6, 5, 480), (18, 7, 0, 567), (18, 7, 1, 567), (18, 7, 2, 567), (18, 7, 3, 567),
   (18, 7, 4, 567), (18, 7, 5, 567), (18, 7, 6, 466), (18, 8, 0, 529), (18, 8, 1, 529),
   (18, 8, 2, 529), (18, 8, 3, 529), (18, 8, 4, 529), (18, 8, 5, 529), (18, 8, 6, 529),
   (18, 8, 7, 439), (18, 9, 0, 483), (18, 9, 1, 483), (18, 9, 2, 483), (18, 9, 3, 483),
   (18, 9, 4, 483), (18, 9, 5, 483), (18, 9, 6, 483), (18, 9, 7, 483), (18, 9, 8, 401),
   (18, 10, 0, 431), (18, 10, 1, 431), (18, 10, 2, 431), (18, 10, 3, 431), (18, 10, 4, 431),
   (18, 10, 5, 431), (18, 10, 6, 431), (18, 10, 7, 431), (18, 10, 8, 431), (18, 10, 9, 355),
   (18, 11, 0, 373), (18, 11, 1, 373), (18, 11, 2, 373), (18, 11, 3, 373), (18, 11, 4, 373),
   (18, 11, 5, 373), (18, 11, 6, 373), (18, 11, 7, 373), (18, 11, 8, 373), (18, 11, 9, 373),
   (18, 11, 10, 303), (18, 12, 0, 311), (18, 12, 1, 311), (18, 12, 2, 311), (18, 12, 3, 311),
   (18, 12, 4, 311), (18, 12, 5, 311), (18, 12, 6, 311), (18, 12, 7, 311), (18, 12, 8, 311),
   (18, 12, 9, 311), (18, 12, 10, 311), (18, 12, 11, 245), (18, 13, 0, 247), (18, 13, 1, 247),
   (18, 13, 2, 247), (18, 13, 3, 247), (18, 13, 4, 247), (18, 13, 5, 247), (18, 13, 6, 247),
   (18, 13, 7, 247), (18, 13, 8, 247), (18, 13, 9, 247), (18, 13, 10, 247), (18, 13, 11, 247),
   (18, 13, 12, 183), (18, 14, 0, 182), (18, 14, 1, 182), (18, 14, 2, 182), (18, 14, 3, 182),
   (18, 14, 4, 182), (18, 14, 5, 182), (18, 14, 6, 182), (18, 14, 7, 182), (18, 14, 8, 182),
   (18, 14, 9, 182), (18, 14, 10, 182), (18, 14, 11, 182), (18, 14, 12, 182), (18, 14, 13, 119),
   (18, 15, 0, 119), (18, 15, 1, 119), (18, 15, 2, 119), (18, 15, 3, 119), (18, 15, 4, 119),
   (18, 15, 5, 119), (18, 15, 6, 119), (18, 15, 7, 119), (18, 15, 8, 119), (18, 15, 9, 119),
   (18, 15, 10, 119), (18, 15, 11, 119), (18, 15, 12, 119), (18, 15, 13, 97), (18, 15, 14, 54),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 37), (18, 16, 12, 32), (18, 16, 13, 25), (18, 16, 14, 14)]

theorem tableRppW_18_33_16_pass :
    ∀ e ∈ tableRppW_18_33_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 17/8`, `M = 512`. -/
def tableRppW_18_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 583), (18, 3, 1, 583),
   (18, 3, 2, 421), (18, 4, 0, 605), (18, 4, 1, 605), (18, 4, 2, 605), (18, 4, 3, 455),
   (18, 5, 0, 607), (18, 5, 1, 607), (18, 5, 2, 607), (18, 5, 3, 607), (18, 5, 4, 477),
   (18, 6, 0, 593), (18, 6, 1, 593), (18, 6, 2, 593), (18, 6, 3, 593), (18, 6, 4, 593),
   (18, 6, 5, 479), (18, 7, 0, 565), (18, 7, 1, 565), (18, 7, 2, 565), (18, 7, 3, 565),
   (18, 7, 4, 565), (18, 7, 5, 565), (18, 7, 6, 465), (18, 8, 0, 528), (18, 8, 1, 528),
   (18, 8, 2, 528), (18, 8, 3, 528), (18, 8, 4, 528), (18, 8, 5, 528), (18, 8, 6, 528),
   (18, 8, 7, 437), (18, 9, 0, 482), (18, 9, 1, 482), (18, 9, 2, 482), (18, 9, 3, 482),
   (18, 9, 4, 482), (18, 9, 5, 482), (18, 9, 6, 482), (18, 9, 7, 482), (18, 9, 8, 400),
   (18, 10, 0, 429), (18, 10, 1, 429), (18, 10, 2, 429), (18, 10, 3, 429), (18, 10, 4, 429),
   (18, 10, 5, 429), (18, 10, 6, 429), (18, 10, 7, 429), (18, 10, 8, 429), (18, 10, 9, 354),
   (18, 11, 0, 372), (18, 11, 1, 372), (18, 11, 2, 372), (18, 11, 3, 372), (18, 11, 4, 372),
   (18, 11, 5, 372), (18, 11, 6, 372), (18, 11, 7, 372), (18, 11, 8, 372), (18, 11, 9, 372),
   (18, 11, 10, 301), (18, 12, 0, 310), (18, 12, 1, 310), (18, 12, 2, 310), (18, 12, 3, 310),
   (18, 12, 4, 310), (18, 12, 5, 310), (18, 12, 6, 310), (18, 12, 7, 310), (18, 12, 8, 310),
   (18, 12, 9, 310), (18, 12, 10, 310), (18, 12, 11, 244), (18, 13, 0, 246), (18, 13, 1, 246),
   (18, 13, 2, 246), (18, 13, 3, 246), (18, 13, 4, 246), (18, 13, 5, 246), (18, 13, 6, 246),
   (18, 13, 7, 246), (18, 13, 8, 246), (18, 13, 9, 246), (18, 13, 10, 246), (18, 13, 11, 246),
   (18, 13, 12, 182), (18, 14, 0, 181), (18, 14, 1, 181), (18, 14, 2, 181), (18, 14, 3, 181),
   (18, 14, 4, 181), (18, 14, 5, 181), (18, 14, 6, 181), (18, 14, 7, 181), (18, 14, 8, 181),
   (18, 14, 9, 181), (18, 14, 10, 181), (18, 14, 11, 181), (18, 14, 12, 181), (18, 14, 13, 118),
   (18, 15, 0, 118), (18, 15, 1, 118), (18, 15, 2, 118), (18, 15, 3, 118), (18, 15, 4, 118),
   (18, 15, 5, 118), (18, 15, 6, 118), (18, 15, 7, 118), (18, 15, 8, 118), (18, 15, 9, 118),
   (18, 15, 10, 118), (18, 15, 11, 118), (18, 15, 12, 118), (18, 15, 13, 96), (18, 15, 14, 53),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 37), (18, 16, 12, 32), (18, 16, 13, 25), (18, 16, 14, 13)]

theorem tableRppW_18_17_8_pass :
    ∀ e ∈ tableRppW_18_17_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 35/16`, `M = 512`. -/
def tableRppW_18_35_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 583), (18, 3, 1, 583),
   (18, 3, 2, 421), (18, 4, 0, 604), (18, 4, 1, 604), (18, 4, 2, 604), (18, 4, 3, 455),
   (18, 5, 0, 606), (18, 5, 1, 606), (18, 5, 2, 606), (18, 5, 3, 606), (18, 5, 4, 476),
   (18, 6, 0, 591), (18, 6, 1, 591), (18, 6, 2, 591), (18, 6, 3, 591), (18, 6, 4, 591),
   (18, 6, 5, 478), (18, 7, 0, 564), (18, 7, 1, 564), (18, 7, 2, 564), (18, 7, 3, 564),
   (18, 7, 4, 564), (18, 7, 5, 564), (18, 7, 6, 463), (18, 8, 0, 527), (18, 8, 1, 527),
   (18, 8, 2, 527), (18, 8, 3, 527), (18, 8, 4, 527), (18, 8, 5, 527), (18, 8, 6, 527),
   (18, 8, 7, 436), (18, 9, 0, 481), (18, 9, 1, 481), (18, 9, 2, 481), (18, 9, 3, 481),
   (18, 9, 4, 481), (18, 9, 5, 481), (18, 9, 6, 481), (18, 9, 7, 481), (18, 9, 8, 399),
   (18, 10, 0, 428), (18, 10, 1, 428), (18, 10, 2, 428), (18, 10, 3, 428), (18, 10, 4, 428),
   (18, 10, 5, 428), (18, 10, 6, 428), (18, 10, 7, 428), (18, 10, 8, 428), (18, 10, 9, 353),
   (18, 11, 0, 370), (18, 11, 1, 370), (18, 11, 2, 370), (18, 11, 3, 370), (18, 11, 4, 370),
   (18, 11, 5, 370), (18, 11, 6, 370), (18, 11, 7, 370), (18, 11, 8, 370), (18, 11, 9, 370),
   (18, 11, 10, 300), (18, 12, 0, 309), (18, 12, 1, 309), (18, 12, 2, 309), (18, 12, 3, 309),
   (18, 12, 4, 309), (18, 12, 5, 309), (18, 12, 6, 309), (18, 12, 7, 309), (18, 12, 8, 309),
   (18, 12, 9, 309), (18, 12, 10, 309), (18, 12, 11, 242), (18, 13, 0, 245), (18, 13, 1, 245),
   (18, 13, 2, 245), (18, 13, 3, 245), (18, 13, 4, 245), (18, 13, 5, 245), (18, 13, 6, 245),
   (18, 13, 7, 245), (18, 13, 8, 245), (18, 13, 9, 245), (18, 13, 10, 245), (18, 13, 11, 245),
   (18, 13, 12, 181), (18, 14, 0, 180), (18, 14, 1, 180), (18, 14, 2, 180), (18, 14, 3, 180),
   (18, 14, 4, 180), (18, 14, 5, 180), (18, 14, 6, 180), (18, 14, 7, 180), (18, 14, 8, 180),
   (18, 14, 9, 180), (18, 14, 10, 180), (18, 14, 11, 180), (18, 14, 12, 180), (18, 14, 13, 117),
   (18, 15, 0, 118), (18, 15, 1, 118), (18, 15, 2, 118), (18, 15, 3, 118), (18, 15, 4, 118),
   (18, 15, 5, 118), (18, 15, 6, 118), (18, 15, 7, 118), (18, 15, 8, 118), (18, 15, 9, 118),
   (18, 15, 10, 118), (18, 15, 11, 118), (18, 15, 12, 118), (18, 15, 13, 95), (18, 15, 14, 52),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 36), (18, 16, 12, 31), (18, 16, 13, 24), (18, 16, 14, 12)]

theorem tableRppW_18_35_16_pass :
    ∀ e ∈ tableRppW_18_35_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 37/16`, `M = 512`. -/
def tableRppW_18_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 582), (18, 3, 1, 582),
   (18, 3, 2, 421), (18, 4, 0, 601), (18, 4, 1, 601), (18, 4, 2, 601), (18, 4, 3, 454),
   (18, 5, 0, 603), (18, 5, 1, 603), (18, 5, 2, 603), (18, 5, 3, 603), (18, 5, 4, 473),
   (18, 6, 0, 589), (18, 6, 1, 589), (18, 6, 2, 589), (18, 6, 3, 589), (18, 6, 4, 589),
   (18, 6, 5, 475), (18, 7, 0, 561), (18, 7, 1, 561), (18, 7, 2, 561), (18, 7, 3, 561),
   (18, 7, 4, 561), (18, 7, 5, 561), (18, 7, 6, 461), (18, 8, 0, 524), (18, 8, 1, 524),
   (18, 8, 2, 524), (18, 8, 3, 524), (18, 8, 4, 524), (18, 8, 5, 524), (18, 8, 6, 524),
   (18, 8, 7, 433), (18, 9, 0, 478), (18, 9, 1, 478), (18, 9, 2, 478), (18, 9, 3, 478),
   (18, 9, 4, 478), (18, 9, 5, 478), (18, 9, 6, 478), (18, 9, 7, 478), (18, 9, 8, 396),
   (18, 10, 0, 426), (18, 10, 1, 426), (18, 10, 2, 426), (18, 10, 3, 426), (18, 10, 4, 426),
   (18, 10, 5, 426), (18, 10, 6, 426), (18, 10, 7, 426), (18, 10, 8, 426), (18, 10, 9, 350),
   (18, 11, 0, 368), (18, 11, 1, 368), (18, 11, 2, 368), (18, 11, 3, 368), (18, 11, 4, 368),
   (18, 11, 5, 368), (18, 11, 6, 368), (18, 11, 7, 368), (18, 11, 8, 368), (18, 11, 9, 368),
   (18, 11, 10, 298), (18, 12, 0, 307), (18, 12, 1, 307), (18, 12, 2, 307), (18, 12, 3, 307),
   (18, 12, 4, 307), (18, 12, 5, 307), (18, 12, 6, 307), (18, 12, 7, 307), (18, 12, 8, 307),
   (18, 12, 9, 307), (18, 12, 10, 307), (18, 12, 11, 240), (18, 13, 0, 243), (18, 13, 1, 243),
   (18, 13, 2, 243), (18, 13, 3, 243), (18, 13, 4, 243), (18, 13, 5, 243), (18, 13, 6, 243),
   (18, 13, 7, 243), (18, 13, 8, 243), (18, 13, 9, 243), (18, 13, 10, 243), (18, 13, 11, 243),
   (18, 13, 12, 179), (18, 14, 0, 179), (18, 14, 1, 179), (18, 14, 2, 179), (18, 14, 3, 179),
   (18, 14, 4, 179), (18, 14, 5, 179), (18, 14, 6, 179), (18, 14, 7, 179), (18, 14, 8, 179),
   (18, 14, 9, 179), (18, 14, 10, 179), (18, 14, 11, 179), (18, 14, 12, 179), (18, 14, 13, 115),
   (18, 15, 0, 116), (18, 15, 1, 116), (18, 15, 2, 116), (18, 15, 3, 116), (18, 15, 4, 116),
   (18, 15, 5, 116), (18, 15, 6, 116), (18, 15, 7, 116), (18, 15, 8, 116), (18, 15, 9, 116),
   (18, 15, 10, 116), (18, 15, 11, 116), (18, 15, 12, 116), (18, 15, 13, 94), (18, 15, 14, 51),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 35), (18, 16, 12, 30), (18, 16, 13, 23), (18, 16, 14, 11)]

theorem tableRppW_18_37_16_pass :
    ∀ e ∈ tableRppW_18_37_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 19/8`, `M = 512`. -/
def tableRppW_18_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 581), (18, 3, 1, 581),
   (18, 3, 2, 421), (18, 4, 0, 600), (18, 4, 1, 600), (18, 4, 2, 600), (18, 4, 3, 453),
   (18, 5, 0, 602), (18, 5, 1, 602), (18, 5, 2, 602), (18, 5, 3, 602), (18, 5, 4, 472),
   (18, 6, 0, 587), (18, 6, 1, 587), (18, 6, 2, 587), (18, 6, 3, 587), (18, 6, 4, 587),
   (18, 6, 5, 474), (18, 7, 0, 560), (18, 7, 1, 560), (18, 7, 2, 560), (18, 7, 3, 560),
   (18, 7, 4, 560), (18, 7, 5, 560), (18, 7, 6, 459), (18, 8, 0, 523), (18, 8, 1, 523),
   (18, 8, 2, 523), (18, 8, 3, 523), (18, 8, 4, 523), (18, 8, 5, 523), (18, 8, 6, 523),
   (18, 8, 7, 432), (18, 9, 0, 477), (18, 9, 1, 477), (18, 9, 2, 477), (18, 9, 3, 477),
   (18, 9, 4, 477), (18, 9, 5, 477), (18, 9, 6, 477), (18, 9, 7, 477), (18, 9, 8, 395),
   (18, 10, 0, 425), (18, 10, 1, 425), (18, 10, 2, 425), (18, 10, 3, 425), (18, 10, 4, 425),
   (18, 10, 5, 425), (18, 10, 6, 425), (18, 10, 7, 425), (18, 10, 8, 425), (18, 10, 9, 349),
   (18, 11, 0, 367), (18, 11, 1, 367), (18, 11, 2, 367), (18, 11, 3, 367), (18, 11, 4, 367),
   (18, 11, 5, 367), (18, 11, 6, 367), (18, 11, 7, 367), (18, 11, 8, 367), (18, 11, 9, 367),
   (18, 11, 10, 297), (18, 12, 0, 306), (18, 12, 1, 306), (18, 12, 2, 306), (18, 12, 3, 306),
   (18, 12, 4, 306), (18, 12, 5, 306), (18, 12, 6, 306), (18, 12, 7, 306), (18, 12, 8, 306),
   (18, 12, 9, 306), (18, 12, 10, 306), (18, 12, 11, 239), (18, 13, 0, 242), (18, 13, 1, 242),
   (18, 13, 2, 242), (18, 13, 3, 242), (18, 13, 4, 242), (18, 13, 5, 242), (18, 13, 6, 242),
   (18, 13, 7, 242), (18, 13, 8, 242), (18, 13, 9, 242), (18, 13, 10, 242), (18, 13, 11, 242),
   (18, 13, 12, 178), (18, 14, 0, 178), (18, 14, 1, 178), (18, 14, 2, 178), (18, 14, 3, 178),
   (18, 14, 4, 178), (18, 14, 5, 178), (18, 14, 6, 178), (18, 14, 7, 178), (18, 14, 8, 178),
   (18, 14, 9, 178), (18, 14, 10, 178), (18, 14, 11, 178), (18, 14, 12, 178), (18, 14, 13, 114),
   (18, 15, 0, 115), (18, 15, 1, 115), (18, 15, 2, 115), (18, 15, 3, 115), (18, 15, 4, 115),
   (18, 15, 5, 115), (18, 15, 6, 115), (18, 15, 7, 115), (18, 15, 8, 115), (18, 15, 9, 115),
   (18, 15, 10, 115), (18, 15, 11, 115), (18, 15, 12, 115), (18, 15, 13, 93), (18, 15, 14, 50),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 34), (18, 16, 12, 30), (18, 16, 13, 22), (18, 16, 14, 10)]

theorem tableRppW_18_19_8_pass :
    ∀ e ∈ tableRppW_18_19_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 5/2`, `M = 512`. -/
def tableRppW_18_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 581), (18, 3, 1, 581),
   (18, 3, 2, 421), (18, 4, 0, 598), (18, 4, 1, 598), (18, 4, 2, 598), (18, 4, 3, 453),
   (18, 5, 0, 599), (18, 5, 1, 599), (18, 5, 2, 599), (18, 5, 3, 599), (18, 5, 4, 470),
   (18, 6, 0, 585), (18, 6, 1, 585), (18, 6, 2, 585), (18, 6, 3, 585), (18, 6, 4, 585),
   (18, 6, 5, 471), (18, 7, 0, 558), (18, 7, 1, 558), (18, 7, 2, 558), (18, 7, 3, 558),
   (18, 7, 4, 558), (18, 7, 5, 558), (18, 7, 6, 457), (18, 8, 0, 520), (18, 8, 1, 520),
   (18, 8, 2, 520), (18, 8, 3, 520), (18, 8, 4, 520), (18, 8, 5, 520), (18, 8, 6, 520),
   (18, 8, 7, 430), (18, 9, 0, 475), (18, 9, 1, 475), (18, 9, 2, 475), (18, 9, 3, 475),
   (18, 9, 4, 475), (18, 9, 5, 475), (18, 9, 6, 475), (18, 9, 7, 475), (18, 9, 8, 392),
   (18, 10, 0, 422), (18, 10, 1, 422), (18, 10, 2, 422), (18, 10, 3, 422), (18, 10, 4, 422),
   (18, 10, 5, 422), (18, 10, 6, 422), (18, 10, 7, 422), (18, 10, 8, 422), (18, 10, 9, 347),
   (18, 11, 0, 365), (18, 11, 1, 365), (18, 11, 2, 365), (18, 11, 3, 365), (18, 11, 4, 365),
   (18, 11, 5, 365), (18, 11, 6, 365), (18, 11, 7, 365), (18, 11, 8, 365), (18, 11, 9, 365),
   (18, 11, 10, 294), (18, 12, 0, 304), (18, 12, 1, 304), (18, 12, 2, 304), (18, 12, 3, 304),
   (18, 12, 4, 304), (18, 12, 5, 304), (18, 12, 6, 304), (18, 12, 7, 304), (18, 12, 8, 304),
   (18, 12, 9, 304), (18, 12, 10, 304), (18, 12, 11, 237), (18, 13, 0, 240), (18, 13, 1, 240),
   (18, 13, 2, 240), (18, 13, 3, 240), (18, 13, 4, 240), (18, 13, 5, 240), (18, 13, 6, 240),
   (18, 13, 7, 240), (18, 13, 8, 240), (18, 13, 9, 240), (18, 13, 10, 240), (18, 13, 11, 240),
   (18, 13, 12, 176), (18, 14, 0, 176), (18, 14, 1, 176), (18, 14, 2, 176), (18, 14, 3, 176),
   (18, 14, 4, 176), (18, 14, 5, 176), (18, 14, 6, 176), (18, 14, 7, 176), (18, 14, 8, 176),
   (18, 14, 9, 176), (18, 14, 10, 176), (18, 14, 11, 176), (18, 14, 12, 176), (18, 14, 13, 112),
   (18, 15, 0, 114), (18, 15, 1, 114), (18, 15, 2, 114), (18, 15, 3, 114), (18, 15, 4, 114),
   (18, 15, 5, 114), (18, 15, 6, 114), (18, 15, 7, 114), (18, 15, 8, 114), (18, 15, 9, 114),
   (18, 15, 10, 114), (18, 15, 11, 114), (18, 15, 12, 114), (18, 15, 13, 92), (18, 15, 14, 48),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 33), (18, 16, 12, 29), (18, 16, 13, 21), (18, 16, 14, 9)]

theorem tableRppW_18_5_2_pass :
    ∀ e ∈ tableRppW_18_5_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 41/16`, `M = 512`. -/
def tableRppW_18_41_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 580), (18, 3, 1, 580),
   (18, 3, 2, 421), (18, 4, 0, 597), (18, 4, 1, 597), (18, 4, 2, 597), (18, 4, 3, 452),
   (18, 5, 0, 598), (18, 5, 1, 598), (18, 5, 2, 598), (18, 5, 3, 598), (18, 5, 4, 469),
   (18, 6, 0, 584), (18, 6, 1, 584), (18, 6, 2, 584), (18, 6, 3, 584), (18, 6, 4, 584),
   (18, 6, 5, 470), (18, 7, 0, 557), (18, 7, 1, 557), (18, 7, 2, 557), (18, 7, 3, 557),
   (18, 7, 4, 557), (18, 7, 5, 557), (18, 7, 6, 456), (18, 8, 0, 519), (18, 8, 1, 519),
   (18, 8, 2, 519), (18, 8, 3, 519), (18, 8, 4, 519), (18, 8, 5, 519), (18, 8, 6, 519),
   (18, 8, 7, 429), (18, 9, 0, 474), (18, 9, 1, 474), (18, 9, 2, 474), (18, 9, 3, 474),
   (18, 9, 4, 474), (18, 9, 5, 474), (18, 9, 6, 474), (18, 9, 7, 474), (18, 9, 8, 391),
   (18, 10, 0, 421), (18, 10, 1, 421), (18, 10, 2, 421), (18, 10, 3, 421), (18, 10, 4, 421),
   (18, 10, 5, 421), (18, 10, 6, 421), (18, 10, 7, 421), (18, 10, 8, 421), (18, 10, 9, 346),
   (18, 11, 0, 364), (18, 11, 1, 364), (18, 11, 2, 364), (18, 11, 3, 364), (18, 11, 4, 364),
   (18, 11, 5, 364), (18, 11, 6, 364), (18, 11, 7, 364), (18, 11, 8, 364), (18, 11, 9, 364),
   (18, 11, 10, 293), (18, 12, 0, 303), (18, 12, 1, 303), (18, 12, 2, 303), (18, 12, 3, 303),
   (18, 12, 4, 303), (18, 12, 5, 303), (18, 12, 6, 303), (18, 12, 7, 303), (18, 12, 8, 303),
   (18, 12, 9, 303), (18, 12, 10, 303), (18, 12, 11, 236), (18, 13, 0, 239), (18, 13, 1, 239),
   (18, 13, 2, 239), (18, 13, 3, 239), (18, 13, 4, 239), (18, 13, 5, 239), (18, 13, 6, 239),
   (18, 13, 7, 239), (18, 13, 8, 239), (18, 13, 9, 239), (18, 13, 10, 239), (18, 13, 11, 239),
   (18, 13, 12, 175), (18, 14, 0, 176), (18, 14, 1, 176), (18, 14, 2, 176), (18, 14, 3, 176),
   (18, 14, 4, 176), (18, 14, 5, 176), (18, 14, 6, 176), (18, 14, 7, 176), (18, 14, 8, 176),
   (18, 14, 9, 176), (18, 14, 10, 176), (18, 14, 11, 176), (18, 14, 12, 176), (18, 14, 13, 111),
   (18, 15, 0, 114), (18, 15, 1, 114), (18, 15, 2, 114), (18, 15, 3, 114), (18, 15, 4, 114),
   (18, 15, 5, 114), (18, 15, 6, 114), (18, 15, 7, 114), (18, 15, 8, 114), (18, 15, 9, 114),
   (18, 15, 10, 114), (18, 15, 11, 114), (18, 15, 12, 114), (18, 15, 13, 91), (18, 15, 14, 48),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 37), (18, 16, 11, 33), (18, 16, 12, 28), (18, 16, 13, 21), (18, 16, 14, 9)]

theorem tableRppW_18_41_16_pass :
    ∀ e ∈ tableRppW_18_41_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 21/8`, `M = 512`. -/
def tableRppW_18_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 580), (18, 3, 1, 580),
   (18, 3, 2, 421), (18, 4, 0, 595), (18, 4, 1, 595), (18, 4, 2, 595), (18, 4, 3, 452),
   (18, 5, 0, 597), (18, 5, 1, 597), (18, 5, 2, 597), (18, 5, 3, 597), (18, 5, 4, 467),
   (18, 6, 0, 583), (18, 6, 1, 583), (18, 6, 2, 583), (18, 6, 3, 583), (18, 6, 4, 583),
   (18, 6, 5, 469), (18, 7, 0, 555), (18, 7, 1, 555), (18, 7, 2, 555), (18, 7, 3, 555),
   (18, 7, 4, 555), (18, 7, 5, 555), (18, 7, 6, 455), (18, 8, 0, 518), (18, 8, 1, 518),
   (18, 8, 2, 518), (18, 8, 3, 518), (18, 8, 4, 518), (18, 8, 5, 518), (18, 8, 6, 518),
   (18, 8, 7, 427), (18, 9, 0, 472), (18, 9, 1, 472), (18, 9, 2, 472), (18, 9, 3, 472),
   (18, 9, 4, 472), (18, 9, 5, 472), (18, 9, 6, 472), (18, 9, 7, 472), (18, 9, 8, 390),
   (18, 10, 0, 420), (18, 10, 1, 420), (18, 10, 2, 420), (18, 10, 3, 420), (18, 10, 4, 420),
   (18, 10, 5, 420), (18, 10, 6, 420), (18, 10, 7, 420), (18, 10, 8, 420), (18, 10, 9, 344),
   (18, 11, 0, 363), (18, 11, 1, 363), (18, 11, 2, 363), (18, 11, 3, 363), (18, 11, 4, 363),
   (18, 11, 5, 363), (18, 11, 6, 363), (18, 11, 7, 363), (18, 11, 8, 363), (18, 11, 9, 363),
   (18, 11, 10, 292), (18, 12, 0, 302), (18, 12, 1, 302), (18, 12, 2, 302), (18, 12, 3, 302),
   (18, 12, 4, 302), (18, 12, 5, 302), (18, 12, 6, 302), (18, 12, 7, 302), (18, 12, 8, 302),
   (18, 12, 9, 302), (18, 12, 10, 302), (18, 12, 11, 235), (18, 13, 0, 239), (18, 13, 1, 239),
   (18, 13, 2, 239), (18, 13, 3, 239), (18, 13, 4, 239), (18, 13, 5, 239), (18, 13, 6, 239),
   (18, 13, 7, 239), (18, 13, 8, 239), (18, 13, 9, 239), (18, 13, 10, 239), (18, 13, 11, 239),
   (18, 13, 12, 174), (18, 14, 0, 175), (18, 14, 1, 175), (18, 14, 2, 175), (18, 14, 3, 175),
   (18, 14, 4, 175), (18, 14, 5, 175), (18, 14, 6, 175), (18, 14, 7, 175), (18, 14, 8, 175),
   (18, 14, 9, 175), (18, 14, 10, 175), (18, 14, 11, 175), (18, 14, 12, 175), (18, 14, 13, 111),
   (18, 15, 0, 113), (18, 15, 1, 113), (18, 15, 2, 113), (18, 15, 3, 113), (18, 15, 4, 113),
   (18, 15, 5, 113), (18, 15, 6, 113), (18, 15, 7, 113), (18, 15, 8, 113), (18, 15, 9, 113),
   (18, 15, 10, 113), (18, 15, 11, 113), (18, 15, 12, 113), (18, 15, 13, 91), (18, 15, 14, 47),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 36), (18, 16, 11, 33), (18, 16, 12, 28), (18, 16, 13, 20), (18, 16, 14, 8)]

theorem tableRppW_18_21_8_pass :
    ∀ e ∈ tableRppW_18_21_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 43/16`, `M = 512`. -/
def tableRppW_18_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 580), (18, 3, 1, 580),
   (18, 3, 2, 421), (18, 4, 0, 594), (18, 4, 1, 594), (18, 4, 2, 594), (18, 4, 3, 452),
   (18, 5, 0, 596), (18, 5, 1, 596), (18, 5, 2, 596), (18, 5, 3, 596), (18, 5, 4, 466),
   (18, 6, 0, 581), (18, 6, 1, 581), (18, 6, 2, 581), (18, 6, 3, 581), (18, 6, 4, 581),
   (18, 6, 5, 468), (18, 7, 0, 554), (18, 7, 1, 554), (18, 7, 2, 554), (18, 7, 3, 554),
   (18, 7, 4, 554), (18, 7, 5, 554), (18, 7, 6, 453), (18, 8, 0, 517), (18, 8, 1, 517),
   (18, 8, 2, 517), (18, 8, 3, 517), (18, 8, 4, 517), (18, 8, 5, 517), (18, 8, 6, 517),
   (18, 8, 7, 426), (18, 9, 0, 471), (18, 9, 1, 471), (18, 9, 2, 471), (18, 9, 3, 471),
   (18, 9, 4, 471), (18, 9, 5, 471), (18, 9, 6, 471), (18, 9, 7, 471), (18, 9, 8, 389),
   (18, 10, 0, 419), (18, 10, 1, 419), (18, 10, 2, 419), (18, 10, 3, 419), (18, 10, 4, 419),
   (18, 10, 5, 419), (18, 10, 6, 419), (18, 10, 7, 419), (18, 10, 8, 419), (18, 10, 9, 343),
   (18, 11, 0, 362), (18, 11, 1, 362), (18, 11, 2, 362), (18, 11, 3, 362), (18, 11, 4, 362),
   (18, 11, 5, 362), (18, 11, 6, 362), (18, 11, 7, 362), (18, 11, 8, 362), (18, 11, 9, 362),
   (18, 11, 10, 291), (18, 12, 0, 301), (18, 12, 1, 301), (18, 12, 2, 301), (18, 12, 3, 301),
   (18, 12, 4, 301), (18, 12, 5, 301), (18, 12, 6, 301), (18, 12, 7, 301), (18, 12, 8, 301),
   (18, 12, 9, 301), (18, 12, 10, 301), (18, 12, 11, 234), (18, 13, 0, 238), (18, 13, 1, 238),
   (18, 13, 2, 238), (18, 13, 3, 238), (18, 13, 4, 238), (18, 13, 5, 238), (18, 13, 6, 238),
   (18, 13, 7, 238), (18, 13, 8, 238), (18, 13, 9, 238), (18, 13, 10, 238), (18, 13, 11, 238),
   (18, 13, 12, 173), (18, 14, 0, 174), (18, 14, 1, 174), (18, 14, 2, 174), (18, 14, 3, 174),
   (18, 14, 4, 174), (18, 14, 5, 174), (18, 14, 6, 174), (18, 14, 7, 174), (18, 14, 8, 174),
   (18, 14, 9, 174), (18, 14, 10, 174), (18, 14, 11, 174), (18, 14, 12, 174), (18, 14, 13, 110),
   (18, 15, 0, 113), (18, 15, 1, 113), (18, 15, 2, 113), (18, 15, 3, 113), (18, 15, 4, 113),
   (18, 15, 5, 113), (18, 15, 6, 113), (18, 15, 7, 113), (18, 15, 8, 113), (18, 15, 9, 113),
   (18, 15, 10, 113), (18, 15, 11, 113), (18, 15, 12, 113), (18, 15, 13, 90), (18, 15, 14, 46),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 36), (18, 16, 11, 32), (18, 16, 12, 27), (18, 16, 13, 20), (18, 16, 14, 8)]

theorem tableRppW_18_43_16_pass :
    ∀ e ∈ tableRppW_18_43_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 11/4`, `M = 512`. -/
def tableRppW_18_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 580), (18, 3, 1, 580),
   (18, 3, 2, 421), (18, 4, 0, 593), (18, 4, 1, 593), (18, 4, 2, 593), (18, 4, 3, 452),
   (18, 5, 0, 595), (18, 5, 1, 595), (18, 5, 2, 595), (18, 5, 3, 595), (18, 5, 4, 465),
   (18, 6, 0, 580), (18, 6, 1, 580), (18, 6, 2, 580), (18, 6, 3, 580), (18, 6, 4, 580),
   (18, 6, 5, 467), (18, 7, 0, 553), (18, 7, 1, 553), (18, 7, 2, 553), (18, 7, 3, 553),
   (18, 7, 4, 553), (18, 7, 5, 553), (18, 7, 6, 452), (18, 8, 0, 516), (18, 8, 1, 516),
   (18, 8, 2, 516), (18, 8, 3, 516), (18, 8, 4, 516), (18, 8, 5, 516), (18, 8, 6, 516),
   (18, 8, 7, 425), (18, 9, 0, 470), (18, 9, 1, 470), (18, 9, 2, 470), (18, 9, 3, 470),
   (18, 9, 4, 470), (18, 9, 5, 470), (18, 9, 6, 470), (18, 9, 7, 470), (18, 9, 8, 388),
   (18, 10, 0, 418), (18, 10, 1, 418), (18, 10, 2, 418), (18, 10, 3, 418), (18, 10, 4, 418),
   (18, 10, 5, 418), (18, 10, 6, 418), (18, 10, 7, 418), (18, 10, 8, 418), (18, 10, 9, 342),
   (18, 11, 0, 361), (18, 11, 1, 361), (18, 11, 2, 361), (18, 11, 3, 361), (18, 11, 4, 361),
   (18, 11, 5, 361), (18, 11, 6, 361), (18, 11, 7, 361), (18, 11, 8, 361), (18, 11, 9, 361),
   (18, 11, 10, 290), (18, 12, 0, 300), (18, 12, 1, 300), (18, 12, 2, 300), (18, 12, 3, 300),
   (18, 12, 4, 300), (18, 12, 5, 300), (18, 12, 6, 300), (18, 12, 7, 300), (18, 12, 8, 300),
   (18, 12, 9, 300), (18, 12, 10, 300), (18, 12, 11, 233), (18, 13, 0, 237), (18, 13, 1, 237),
   (18, 13, 2, 237), (18, 13, 3, 237), (18, 13, 4, 237), (18, 13, 5, 237), (18, 13, 6, 237),
   (18, 13, 7, 237), (18, 13, 8, 237), (18, 13, 9, 237), (18, 13, 10, 237), (18, 13, 11, 237),
   (18, 13, 12, 172), (18, 14, 0, 173), (18, 14, 1, 173), (18, 14, 2, 173), (18, 14, 3, 173),
   (18, 14, 4, 173), (18, 14, 5, 173), (18, 14, 6, 173), (18, 14, 7, 173), (18, 14, 8, 173),
   (18, 14, 9, 173), (18, 14, 10, 173), (18, 14, 11, 173), (18, 14, 12, 173), (18, 14, 13, 109),
   (18, 15, 0, 112), (18, 15, 1, 112), (18, 15, 2, 112), (18, 15, 3, 112), (18, 15, 4, 112),
   (18, 15, 5, 112), (18, 15, 6, 112), (18, 15, 7, 112), (18, 15, 8, 112), (18, 15, 9, 112),
   (18, 15, 10, 112), (18, 15, 11, 112), (18, 15, 12, 112), (18, 15, 13, 89), (18, 15, 14, 45),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 35), (18, 16, 11, 32), (18, 16, 12, 27), (18, 16, 13, 19), (18, 16, 14, 7)]

theorem tableRppW_18_11_4_pass :
    ∀ e ∈ tableRppW_18_11_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 45/16`, `M = 512`. -/
def tableRppW_18_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 580), (18, 3, 1, 580),
   (18, 3, 2, 421), (18, 4, 0, 592), (18, 4, 1, 592), (18, 4, 2, 592), (18, 4, 3, 452),
   (18, 5, 0, 594), (18, 5, 1, 594), (18, 5, 2, 594), (18, 5, 3, 594), (18, 5, 4, 464),
   (18, 6, 0, 579), (18, 6, 1, 579), (18, 6, 2, 579), (18, 6, 3, 579), (18, 6, 4, 579),
   (18, 6, 5, 466), (18, 7, 0, 552), (18, 7, 1, 552), (18, 7, 2, 552), (18, 7, 3, 552),
   (18, 7, 4, 552), (18, 7, 5, 552), (18, 7, 6, 451), (18, 8, 0, 515), (18, 8, 1, 515),
   (18, 8, 2, 515), (18, 8, 3, 515), (18, 8, 4, 515), (18, 8, 5, 515), (18, 8, 6, 515),
   (18, 8, 7, 424), (18, 9, 0, 469), (18, 9, 1, 469), (18, 9, 2, 469), (18, 9, 3, 469),
   (18, 9, 4, 469), (18, 9, 5, 469), (18, 9, 6, 469), (18, 9, 7, 469), (18, 9, 8, 387),
   (18, 10, 0, 417), (18, 10, 1, 417), (18, 10, 2, 417), (18, 10, 3, 417), (18, 10, 4, 417),
   (18, 10, 5, 417), (18, 10, 6, 417), (18, 10, 7, 417), (18, 10, 8, 417), (18, 10, 9, 341),
   (18, 11, 0, 360), (18, 11, 1, 360), (18, 11, 2, 360), (18, 11, 3, 360), (18, 11, 4, 360),
   (18, 11, 5, 360), (18, 11, 6, 360), (18, 11, 7, 360), (18, 11, 8, 360), (18, 11, 9, 360),
   (18, 11, 10, 289), (18, 12, 0, 299), (18, 12, 1, 299), (18, 12, 2, 299), (18, 12, 3, 299),
   (18, 12, 4, 299), (18, 12, 5, 299), (18, 12, 6, 299), (18, 12, 7, 299), (18, 12, 8, 299),
   (18, 12, 9, 299), (18, 12, 10, 299), (18, 12, 11, 232), (18, 13, 0, 236), (18, 13, 1, 236),
   (18, 13, 2, 236), (18, 13, 3, 236), (18, 13, 4, 236), (18, 13, 5, 236), (18, 13, 6, 236),
   (18, 13, 7, 236), (18, 13, 8, 236), (18, 13, 9, 236), (18, 13, 10, 236), (18, 13, 11, 236),
   (18, 13, 12, 171), (18, 14, 0, 173), (18, 14, 1, 173), (18, 14, 2, 173), (18, 14, 3, 173),
   (18, 14, 4, 173), (18, 14, 5, 173), (18, 14, 6, 173), (18, 14, 7, 173), (18, 14, 8, 173),
   (18, 14, 9, 173), (18, 14, 10, 173), (18, 14, 11, 173), (18, 14, 12, 173), (18, 14, 13, 108),
   (18, 15, 0, 111), (18, 15, 1, 111), (18, 15, 2, 111), (18, 15, 3, 111), (18, 15, 4, 111),
   (18, 15, 5, 111), (18, 15, 6, 111), (18, 15, 7, 111), (18, 15, 8, 111), (18, 15, 9, 111),
   (18, 15, 10, 111), (18, 15, 11, 111), (18, 15, 12, 111), (18, 15, 13, 89), (18, 15, 14, 45),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 35), (18, 16, 11, 31), (18, 16, 12, 26), (18, 16, 13, 19), (18, 16, 14, 7)]

theorem tableRppW_18_45_16_pass :
    ∀ e ∈ tableRppW_18_45_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 23/8`, `M = 512`. -/
def tableRppW_18_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 580), (18, 3, 1, 580),
   (18, 3, 2, 421), (18, 4, 0, 591), (18, 4, 1, 591), (18, 4, 2, 591), (18, 4, 3, 452),
   (18, 5, 0, 593), (18, 5, 1, 593), (18, 5, 2, 593), (18, 5, 3, 593), (18, 5, 4, 463),
   (18, 6, 0, 578), (18, 6, 1, 578), (18, 6, 2, 578), (18, 6, 3, 578), (18, 6, 4, 578),
   (18, 6, 5, 465), (18, 7, 0, 551), (18, 7, 1, 551), (18, 7, 2, 551), (18, 7, 3, 551),
   (18, 7, 4, 551), (18, 7, 5, 551), (18, 7, 6, 450), (18, 8, 0, 514), (18, 8, 1, 514),
   (18, 8, 2, 514), (18, 8, 3, 514), (18, 8, 4, 514), (18, 8, 5, 514), (18, 8, 6, 514),
   (18, 8, 7, 423), (18, 9, 0, 468), (18, 9, 1, 468), (18, 9, 2, 468), (18, 9, 3, 468),
   (18, 9, 4, 468), (18, 9, 5, 468), (18, 9, 6, 468), (18, 9, 7, 468), (18, 9, 8, 386),
   (18, 10, 0, 416), (18, 10, 1, 416), (18, 10, 2, 416), (18, 10, 3, 416), (18, 10, 4, 416),
   (18, 10, 5, 416), (18, 10, 6, 416), (18, 10, 7, 416), (18, 10, 8, 416), (18, 10, 9, 340),
   (18, 11, 0, 359), (18, 11, 1, 359), (18, 11, 2, 359), (18, 11, 3, 359), (18, 11, 4, 359),
   (18, 11, 5, 359), (18, 11, 6, 359), (18, 11, 7, 359), (18, 11, 8, 359), (18, 11, 9, 359),
   (18, 11, 10, 288), (18, 12, 0, 298), (18, 12, 1, 298), (18, 12, 2, 298), (18, 12, 3, 298),
   (18, 12, 4, 298), (18, 12, 5, 298), (18, 12, 6, 298), (18, 12, 7, 298), (18, 12, 8, 298),
   (18, 12, 9, 298), (18, 12, 10, 298), (18, 12, 11, 231), (18, 13, 0, 236), (18, 13, 1, 236),
   (18, 13, 2, 236), (18, 13, 3, 236), (18, 13, 4, 236), (18, 13, 5, 236), (18, 13, 6, 236),
   (18, 13, 7, 236), (18, 13, 8, 236), (18, 13, 9, 236), (18, 13, 10, 236), (18, 13, 11, 236),
   (18, 13, 12, 170), (18, 14, 0, 172), (18, 14, 1, 172), (18, 14, 2, 172), (18, 14, 3, 172),
   (18, 14, 4, 172), (18, 14, 5, 172), (18, 14, 6, 172), (18, 14, 7, 172), (18, 14, 8, 172),
   (18, 14, 9, 172), (18, 14, 10, 172), (18, 14, 11, 172), (18, 14, 12, 172), (18, 14, 13, 108),
   (18, 15, 0, 111), (18, 15, 1, 111), (18, 15, 2, 111), (18, 15, 3, 111), (18, 15, 4, 111),
   (18, 15, 5, 111), (18, 15, 6, 111), (18, 15, 7, 111), (18, 15, 8, 111), (18, 15, 9, 111),
   (18, 15, 10, 111), (18, 15, 11, 111), (18, 15, 12, 111), (18, 15, 13, 88), (18, 15, 14, 44),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 34), (18, 16, 11, 31), (18, 16, 12, 26), (18, 16, 13, 18), (18, 16, 14, 6)]

theorem tableRppW_18_23_8_pass :
    ∀ e ∈ tableRppW_18_23_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 47/16`, `M = 512`. -/
def tableRppW_18_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 580), (18, 3, 1, 580),
   (18, 3, 2, 421), (18, 4, 0, 591), (18, 4, 1, 591), (18, 4, 2, 591), (18, 4, 3, 452),
   (18, 5, 0, 592), (18, 5, 1, 592), (18, 5, 2, 592), (18, 5, 3, 592), (18, 5, 4, 463),
   (18, 6, 0, 577), (18, 6, 1, 577), (18, 6, 2, 577), (18, 6, 3, 577), (18, 6, 4, 577),
   (18, 6, 5, 464), (18, 7, 0, 550), (18, 7, 1, 550), (18, 7, 2, 550), (18, 7, 3, 550),
   (18, 7, 4, 550), (18, 7, 5, 550), (18, 7, 6, 449), (18, 8, 0, 513), (18, 8, 1, 513),
   (18, 8, 2, 513), (18, 8, 3, 513), (18, 8, 4, 513), (18, 8, 5, 513), (18, 8, 6, 513),
   (18, 8, 7, 422), (18, 9, 0, 467), (18, 9, 1, 467), (18, 9, 2, 467), (18, 9, 3, 467),
   (18, 9, 4, 467), (18, 9, 5, 467), (18, 9, 6, 467), (18, 9, 7, 467), (18, 9, 8, 385),
   (18, 10, 0, 415), (18, 10, 1, 415), (18, 10, 2, 415), (18, 10, 3, 415), (18, 10, 4, 415),
   (18, 10, 5, 415), (18, 10, 6, 415), (18, 10, 7, 415), (18, 10, 8, 415), (18, 10, 9, 339),
   (18, 11, 0, 358), (18, 11, 1, 358), (18, 11, 2, 358), (18, 11, 3, 358), (18, 11, 4, 358),
   (18, 11, 5, 358), (18, 11, 6, 358), (18, 11, 7, 358), (18, 11, 8, 358), (18, 11, 9, 358),
   (18, 11, 10, 287), (18, 12, 0, 298), (18, 12, 1, 298), (18, 12, 2, 298), (18, 12, 3, 298),
   (18, 12, 4, 298), (18, 12, 5, 298), (18, 12, 6, 298), (18, 12, 7, 298), (18, 12, 8, 298),
   (18, 12, 9, 298), (18, 12, 10, 298), (18, 12, 11, 230), (18, 13, 0, 235), (18, 13, 1, 235),
   (18, 13, 2, 235), (18, 13, 3, 235), (18, 13, 4, 235), (18, 13, 5, 235), (18, 13, 6, 235),
   (18, 13, 7, 235), (18, 13, 8, 235), (18, 13, 9, 235), (18, 13, 10, 235), (18, 13, 11, 235),
   (18, 13, 12, 170), (18, 14, 0, 172), (18, 14, 1, 172), (18, 14, 2, 172), (18, 14, 3, 172),
   (18, 14, 4, 172), (18, 14, 5, 172), (18, 14, 6, 172), (18, 14, 7, 172), (18, 14, 8, 172),
   (18, 14, 9, 172), (18, 14, 10, 172), (18, 14, 11, 172), (18, 14, 12, 172), (18, 14, 13, 107),
   (18, 15, 0, 111), (18, 15, 1, 111), (18, 15, 2, 111), (18, 15, 3, 111), (18, 15, 4, 111),
   (18, 15, 5, 111), (18, 15, 6, 111), (18, 15, 7, 111), (18, 15, 8, 111), (18, 15, 9, 111),
   (18, 15, 10, 111), (18, 15, 11, 111), (18, 15, 12, 111), (18, 15, 13, 88), (18, 15, 14, 44),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 37),
   (18, 16, 10, 34), (18, 16, 11, 30), (18, 16, 12, 25), (18, 16, 13, 18), (18, 16, 14, 6)]

theorem tableRppW_18_47_16_pass :
    ∀ e ∈ tableRppW_18_47_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 3/1`, `M = 512`. -/
def tableRppW_18_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 590), (18, 4, 1, 590), (18, 4, 2, 590), (18, 4, 3, 451),
   (18, 5, 0, 590), (18, 5, 1, 590), (18, 5, 2, 590), (18, 5, 3, 590), (18, 5, 4, 462),
   (18, 6, 0, 576), (18, 6, 1, 576), (18, 6, 2, 576), (18, 6, 3, 576), (18, 6, 4, 576),
   (18, 6, 5, 462), (18, 7, 0, 549), (18, 7, 1, 549), (18, 7, 2, 549), (18, 7, 3, 549),
   (18, 7, 4, 549), (18, 7, 5, 549), (18, 7, 6, 448), (18, 8, 0, 512), (18, 8, 1, 512),
   (18, 8, 2, 512), (18, 8, 3, 512), (18, 8, 4, 512), (18, 8, 5, 512), (18, 8, 6, 512),
   (18, 8, 7, 421), (18, 9, 0, 466), (18, 9, 1, 466), (18, 9, 2, 466), (18, 9, 3, 466),
   (18, 9, 4, 466), (18, 9, 5, 466), (18, 9, 6, 466), (18, 9, 7, 466), (18, 9, 8, 384),
   (18, 10, 0, 414), (18, 10, 1, 414), (18, 10, 2, 414), (18, 10, 3, 414), (18, 10, 4, 414),
   (18, 10, 5, 414), (18, 10, 6, 414), (18, 10, 7, 414), (18, 10, 8, 414), (18, 10, 9, 338),
   (18, 11, 0, 357), (18, 11, 1, 357), (18, 11, 2, 357), (18, 11, 3, 357), (18, 11, 4, 357),
   (18, 11, 5, 357), (18, 11, 6, 357), (18, 11, 7, 357), (18, 11, 8, 357), (18, 11, 9, 357),
   (18, 11, 10, 286), (18, 12, 0, 297), (18, 12, 1, 297), (18, 12, 2, 297), (18, 12, 3, 297),
   (18, 12, 4, 297), (18, 12, 5, 297), (18, 12, 6, 297), (18, 12, 7, 297), (18, 12, 8, 297),
   (18, 12, 9, 297), (18, 12, 10, 297), (18, 12, 11, 229), (18, 13, 0, 234), (18, 13, 1, 234),
   (18, 13, 2, 234), (18, 13, 3, 234), (18, 13, 4, 234), (18, 13, 5, 234), (18, 13, 6, 234),
   (18, 13, 7, 234), (18, 13, 8, 234), (18, 13, 9, 234), (18, 13, 10, 234), (18, 13, 11, 234),
   (18, 13, 12, 169), (18, 14, 0, 171), (18, 14, 1, 171), (18, 14, 2, 171), (18, 14, 3, 171),
   (18, 14, 4, 171), (18, 14, 5, 171), (18, 14, 6, 171), (18, 14, 7, 171), (18, 14, 8, 171),
   (18, 14, 9, 171), (18, 14, 10, 171), (18, 14, 11, 171), (18, 14, 12, 171), (18, 14, 13, 106),
   (18, 15, 0, 110), (18, 15, 1, 110), (18, 15, 2, 110), (18, 15, 3, 110), (18, 15, 4, 110),
   (18, 15, 5, 110), (18, 15, 6, 110), (18, 15, 7, 110), (18, 15, 8, 110), (18, 15, 9, 110),
   (18, 15, 10, 110), (18, 15, 11, 110), (18, 15, 12, 110), (18, 15, 13, 87), (18, 15, 14, 43),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 36),
   (18, 16, 10, 34), (18, 16, 11, 30), (18, 16, 12, 25), (18, 16, 13, 18), (18, 16, 14, 6)]

theorem tableRppW_18_3_1_pass :
    ∀ e ∈ tableRppW_18_3_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 49/16`, `M = 512`. -/
def tableRppW_18_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 589), (18, 4, 1, 589), (18, 4, 2, 589), (18, 4, 3, 451),
   (18, 5, 0, 589), (18, 5, 1, 589), (18, 5, 2, 589), (18, 5, 3, 589), (18, 5, 4, 461),
   (18, 6, 0, 575), (18, 6, 1, 575), (18, 6, 2, 575), (18, 6, 3, 575), (18, 6, 4, 575),
   (18, 6, 5, 461), (18, 7, 0, 548), (18, 7, 1, 548), (18, 7, 2, 548), (18, 7, 3, 548),
   (18, 7, 4, 548), (18, 7, 5, 548), (18, 7, 6, 447), (18, 8, 0, 511), (18, 8, 1, 511),
   (18, 8, 2, 511), (18, 8, 3, 511), (18, 8, 4, 511), (18, 8, 5, 511), (18, 8, 6, 511),
   (18, 8, 7, 420), (18, 9, 0, 465), (18, 9, 1, 465), (18, 9, 2, 465), (18, 9, 3, 465),
   (18, 9, 4, 465), (18, 9, 5, 465), (18, 9, 6, 465), (18, 9, 7, 465), (18, 9, 8, 383),
   (18, 10, 0, 413), (18, 10, 1, 413), (18, 10, 2, 413), (18, 10, 3, 413), (18, 10, 4, 413),
   (18, 10, 5, 413), (18, 10, 6, 413), (18, 10, 7, 413), (18, 10, 8, 413), (18, 10, 9, 337),
   (18, 11, 0, 357), (18, 11, 1, 357), (18, 11, 2, 357), (18, 11, 3, 357), (18, 11, 4, 357),
   (18, 11, 5, 357), (18, 11, 6, 357), (18, 11, 7, 357), (18, 11, 8, 357), (18, 11, 9, 357),
   (18, 11, 10, 285), (18, 12, 0, 296), (18, 12, 1, 296), (18, 12, 2, 296), (18, 12, 3, 296),
   (18, 12, 4, 296), (18, 12, 5, 296), (18, 12, 6, 296), (18, 12, 7, 296), (18, 12, 8, 296),
   (18, 12, 9, 296), (18, 12, 10, 296), (18, 12, 11, 229), (18, 13, 0, 233), (18, 13, 1, 233),
   (18, 13, 2, 233), (18, 13, 3, 233), (18, 13, 4, 233), (18, 13, 5, 233), (18, 13, 6, 233),
   (18, 13, 7, 233), (18, 13, 8, 233), (18, 13, 9, 233), (18, 13, 10, 233), (18, 13, 11, 233),
   (18, 13, 12, 168), (18, 14, 0, 170), (18, 14, 1, 170), (18, 14, 2, 170), (18, 14, 3, 170),
   (18, 14, 4, 170), (18, 14, 5, 170), (18, 14, 6, 170), (18, 14, 7, 170), (18, 14, 8, 170),
   (18, 14, 9, 170), (18, 14, 10, 170), (18, 14, 11, 170), (18, 14, 12, 170), (18, 14, 13, 105),
   (18, 15, 0, 110), (18, 15, 1, 110), (18, 15, 2, 110), (18, 15, 3, 110), (18, 15, 4, 110),
   (18, 15, 5, 110), (18, 15, 6, 110), (18, 15, 7, 110), (18, 15, 8, 110), (18, 15, 9, 110),
   (18, 15, 10, 110), (18, 15, 11, 110), (18, 15, 12, 110), (18, 15, 13, 87), (18, 15, 14, 42),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 36),
   (18, 16, 10, 33), (18, 16, 11, 30), (18, 16, 12, 25), (18, 16, 13, 17), (18, 16, 14, 5)]

theorem tableRppW_18_49_16_pass :
    ∀ e ∈ tableRppW_18_49_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 25/8`, `M = 512`. -/
def tableRppW_18_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 589), (18, 4, 1, 589), (18, 4, 2, 589), (18, 4, 3, 451),
   (18, 5, 0, 588), (18, 5, 1, 588), (18, 5, 2, 588), (18, 5, 3, 588), (18, 5, 4, 461),
   (18, 6, 0, 574), (18, 6, 1, 574), (18, 6, 2, 574), (18, 6, 3, 574), (18, 6, 4, 574),
   (18, 6, 5, 460), (18, 7, 0, 547), (18, 7, 1, 547), (18, 7, 2, 547), (18, 7, 3, 547),
   (18, 7, 4, 547), (18, 7, 5, 547), (18, 7, 6, 446), (18, 8, 0, 510), (18, 8, 1, 510),
   (18, 8, 2, 510), (18, 8, 3, 510), (18, 8, 4, 510), (18, 8, 5, 510), (18, 8, 6, 510),
   (18, 8, 7, 419), (18, 9, 0, 464), (18, 9, 1, 464), (18, 9, 2, 464), (18, 9, 3, 464),
   (18, 9, 4, 464), (18, 9, 5, 464), (18, 9, 6, 464), (18, 9, 7, 464), (18, 9, 8, 382),
   (18, 10, 0, 413), (18, 10, 1, 413), (18, 10, 2, 413), (18, 10, 3, 413), (18, 10, 4, 413),
   (18, 10, 5, 413), (18, 10, 6, 413), (18, 10, 7, 413), (18, 10, 8, 413), (18, 10, 9, 336),
   (18, 11, 0, 356), (18, 11, 1, 356), (18, 11, 2, 356), (18, 11, 3, 356), (18, 11, 4, 356),
   (18, 11, 5, 356), (18, 11, 6, 356), (18, 11, 7, 356), (18, 11, 8, 356), (18, 11, 9, 356),
   (18, 11, 10, 285), (18, 12, 0, 295), (18, 12, 1, 295), (18, 12, 2, 295), (18, 12, 3, 295),
   (18, 12, 4, 295), (18, 12, 5, 295), (18, 12, 6, 295), (18, 12, 7, 295), (18, 12, 8, 295),
   (18, 12, 9, 295), (18, 12, 10, 295), (18, 12, 11, 228), (18, 13, 0, 233), (18, 13, 1, 233),
   (18, 13, 2, 233), (18, 13, 3, 233), (18, 13, 4, 233), (18, 13, 5, 233), (18, 13, 6, 233),
   (18, 13, 7, 233), (18, 13, 8, 233), (18, 13, 9, 233), (18, 13, 10, 233), (18, 13, 11, 233),
   (18, 13, 12, 167), (18, 14, 0, 170), (18, 14, 1, 170), (18, 14, 2, 170), (18, 14, 3, 170),
   (18, 14, 4, 170), (18, 14, 5, 170), (18, 14, 6, 170), (18, 14, 7, 170), (18, 14, 8, 170),
   (18, 14, 9, 170), (18, 14, 10, 170), (18, 14, 11, 170), (18, 14, 12, 170), (18, 14, 13, 105),
   (18, 15, 0, 109), (18, 15, 1, 109), (18, 15, 2, 109), (18, 15, 3, 109), (18, 15, 4, 109),
   (18, 15, 5, 109), (18, 15, 6, 109), (18, 15, 7, 109), (18, 15, 8, 109), (18, 15, 9, 109),
   (18, 15, 10, 109), (18, 15, 11, 109), (18, 15, 12, 109), (18, 15, 13, 86), (18, 15, 14, 42),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 36),
   (18, 16, 10, 33), (18, 16, 11, 29), (18, 16, 12, 24), (18, 16, 13, 17), (18, 16, 14, 5)]

theorem tableRppW_18_25_8_pass :
    ∀ e ∈ tableRppW_18_25_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 13/4`, `M = 512`. -/
def tableRppW_18_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 588), (18, 4, 1, 588), (18, 4, 2, 588), (18, 4, 3, 451),
   (18, 5, 0, 586), (18, 5, 1, 586), (18, 5, 2, 586), (18, 5, 3, 586), (18, 5, 4, 460),
   (18, 6, 0, 572), (18, 6, 1, 572), (18, 6, 2, 572), (18, 6, 3, 572), (18, 6, 4, 572),
   (18, 6, 5, 458), (18, 7, 0, 545), (18, 7, 1, 545), (18, 7, 2, 545), (18, 7, 3, 545),
   (18, 7, 4, 545), (18, 7, 5, 545), (18, 7, 6, 444), (18, 8, 0, 508), (18, 8, 1, 508),
   (18, 8, 2, 508), (18, 8, 3, 508), (18, 8, 4, 508), (18, 8, 5, 508), (18, 8, 6, 508),
   (18, 8, 7, 417), (18, 9, 0, 463), (18, 9, 1, 463), (18, 9, 2, 463), (18, 9, 3, 463),
   (18, 9, 4, 463), (18, 9, 5, 463), (18, 9, 6, 463), (18, 9, 7, 463), (18, 9, 8, 380),
   (18, 10, 0, 411), (18, 10, 1, 411), (18, 10, 2, 411), (18, 10, 3, 411), (18, 10, 4, 411),
   (18, 10, 5, 411), (18, 10, 6, 411), (18, 10, 7, 411), (18, 10, 8, 411), (18, 10, 9, 335),
   (18, 11, 0, 354), (18, 11, 1, 354), (18, 11, 2, 354), (18, 11, 3, 354), (18, 11, 4, 354),
   (18, 11, 5, 354), (18, 11, 6, 354), (18, 11, 7, 354), (18, 11, 8, 354), (18, 11, 9, 354),
   (18, 11, 10, 283), (18, 12, 0, 294), (18, 12, 1, 294), (18, 12, 2, 294), (18, 12, 3, 294),
   (18, 12, 4, 294), (18, 12, 5, 294), (18, 12, 6, 294), (18, 12, 7, 294), (18, 12, 8, 294),
   (18, 12, 9, 294), (18, 12, 10, 294), (18, 12, 11, 226), (18, 13, 0, 231), (18, 13, 1, 231),
   (18, 13, 2, 231), (18, 13, 3, 231), (18, 13, 4, 231), (18, 13, 5, 231), (18, 13, 6, 231),
   (18, 13, 7, 231), (18, 13, 8, 231), (18, 13, 9, 231), (18, 13, 10, 231), (18, 13, 11, 231),
   (18, 13, 12, 166), (18, 14, 0, 169), (18, 14, 1, 169), (18, 14, 2, 169), (18, 14, 3, 169),
   (18, 14, 4, 169), (18, 14, 5, 169), (18, 14, 6, 169), (18, 14, 7, 169), (18, 14, 8, 169),
   (18, 14, 9, 169), (18, 14, 10, 169), (18, 14, 11, 169), (18, 14, 12, 169), (18, 14, 13, 103),
   (18, 15, 0, 108), (18, 15, 1, 108), (18, 15, 2, 108), (18, 15, 3, 108), (18, 15, 4, 108),
   (18, 15, 5, 108), (18, 15, 6, 108), (18, 15, 7, 108), (18, 15, 8, 108), (18, 15, 9, 108),
   (18, 15, 10, 108), (18, 15, 11, 108), (18, 15, 12, 108), (18, 15, 13, 85), (18, 15, 14, 41),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 35),
   (18, 16, 10, 32), (18, 16, 11, 29), (18, 16, 12, 24), (18, 16, 13, 16), (18, 16, 14, 4)]

theorem tableRppW_18_13_4_pass :
    ∀ e ∈ tableRppW_18_13_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 53/16`, `M = 512`. -/
def tableRppW_18_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 588), (18, 4, 1, 588), (18, 4, 2, 588), (18, 4, 3, 451),
   (18, 5, 0, 586), (18, 5, 1, 586), (18, 5, 2, 586), (18, 5, 3, 586), (18, 5, 4, 460),
   (18, 6, 0, 571), (18, 6, 1, 571), (18, 6, 2, 571), (18, 6, 3, 571), (18, 6, 4, 571),
   (18, 6, 5, 458), (18, 7, 0, 544), (18, 7, 1, 544), (18, 7, 2, 544), (18, 7, 3, 544),
   (18, 7, 4, 544), (18, 7, 5, 544), (18, 7, 6, 443), (18, 8, 0, 507), (18, 8, 1, 507),
   (18, 8, 2, 507), (18, 8, 3, 507), (18, 8, 4, 507), (18, 8, 5, 507), (18, 8, 6, 507),
   (18, 8, 7, 416), (18, 9, 0, 462), (18, 9, 1, 462), (18, 9, 2, 462), (18, 9, 3, 462),
   (18, 9, 4, 462), (18, 9, 5, 462), (18, 9, 6, 462), (18, 9, 7, 462), (18, 9, 8, 379),
   (18, 10, 0, 410), (18, 10, 1, 410), (18, 10, 2, 410), (18, 10, 3, 410), (18, 10, 4, 410),
   (18, 10, 5, 410), (18, 10, 6, 410), (18, 10, 7, 410), (18, 10, 8, 410), (18, 10, 9, 334),
   (18, 11, 0, 353), (18, 11, 1, 353), (18, 11, 2, 353), (18, 11, 3, 353), (18, 11, 4, 353),
   (18, 11, 5, 353), (18, 11, 6, 353), (18, 11, 7, 353), (18, 11, 8, 353), (18, 11, 9, 353),
   (18, 11, 10, 282), (18, 12, 0, 293), (18, 12, 1, 293), (18, 12, 2, 293), (18, 12, 3, 293),
   (18, 12, 4, 293), (18, 12, 5, 293), (18, 12, 6, 293), (18, 12, 7, 293), (18, 12, 8, 293),
   (18, 12, 9, 293), (18, 12, 10, 293), (18, 12, 11, 225), (18, 13, 0, 231), (18, 13, 1, 231),
   (18, 13, 2, 231), (18, 13, 3, 231), (18, 13, 4, 231), (18, 13, 5, 231), (18, 13, 6, 231),
   (18, 13, 7, 231), (18, 13, 8, 231), (18, 13, 9, 231), (18, 13, 10, 231), (18, 13, 11, 231),
   (18, 13, 12, 165), (18, 14, 0, 168), (18, 14, 1, 168), (18, 14, 2, 168), (18, 14, 3, 168),
   (18, 14, 4, 168), (18, 14, 5, 168), (18, 14, 6, 168), (18, 14, 7, 168), (18, 14, 8, 168),
   (18, 14, 9, 168), (18, 14, 10, 168), (18, 14, 11, 168), (18, 14, 12, 168), (18, 14, 13, 103),
   (18, 15, 0, 108), (18, 15, 1, 108), (18, 15, 2, 108), (18, 15, 3, 108), (18, 15, 4, 108),
   (18, 15, 5, 108), (18, 15, 6, 108), (18, 15, 7, 108), (18, 15, 8, 108), (18, 15, 9, 108),
   (18, 15, 10, 108), (18, 15, 11, 108), (18, 15, 12, 108), (18, 15, 13, 85), (18, 15, 14, 40),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 35),
   (18, 16, 10, 32), (18, 16, 11, 28), (18, 16, 12, 23), (18, 16, 13, 16), (18, 16, 14, 4)]

theorem tableRppW_18_53_16_pass :
    ∀ e ∈ tableRppW_18_53_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 27/8`, `M = 512`. -/
def tableRppW_18_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 588), (18, 4, 1, 588), (18, 4, 2, 588), (18, 4, 3, 451),
   (18, 5, 0, 585), (18, 5, 1, 585), (18, 5, 2, 585), (18, 5, 3, 585), (18, 5, 4, 460),
   (18, 6, 0, 570), (18, 6, 1, 570), (18, 6, 2, 570), (18, 6, 3, 570), (18, 6, 4, 570),
   (18, 6, 5, 457), (18, 7, 0, 543), (18, 7, 1, 543), (18, 7, 2, 543), (18, 7, 3, 543),
   (18, 7, 4, 543), (18, 7, 5, 543), (18, 7, 6, 442), (18, 8, 0, 506), (18, 8, 1, 506),
   (18, 8, 2, 506), (18, 8, 3, 506), (18, 8, 4, 506), (18, 8, 5, 506), (18, 8, 6, 506),
   (18, 8, 7, 415), (18, 9, 0, 461), (18, 9, 1, 461), (18, 9, 2, 461), (18, 9, 3, 461),
   (18, 9, 4, 461), (18, 9, 5, 461), (18, 9, 6, 461), (18, 9, 7, 461), (18, 9, 8, 378),
   (18, 10, 0, 409), (18, 10, 1, 409), (18, 10, 2, 409), (18, 10, 3, 409), (18, 10, 4, 409),
   (18, 10, 5, 409), (18, 10, 6, 409), (18, 10, 7, 409), (18, 10, 8, 409), (18, 10, 9, 333),
   (18, 11, 0, 353), (18, 11, 1, 353), (18, 11, 2, 353), (18, 11, 3, 353), (18, 11, 4, 353),
   (18, 11, 5, 353), (18, 11, 6, 353), (18, 11, 7, 353), (18, 11, 8, 353), (18, 11, 9, 353),
   (18, 11, 10, 281), (18, 12, 0, 292), (18, 12, 1, 292), (18, 12, 2, 292), (18, 12, 3, 292),
   (18, 12, 4, 292), (18, 12, 5, 292), (18, 12, 6, 292), (18, 12, 7, 292), (18, 12, 8, 292),
   (18, 12, 9, 292), (18, 12, 10, 292), (18, 12, 11, 225), (18, 13, 0, 230), (18, 13, 1, 230),
   (18, 13, 2, 230), (18, 13, 3, 230), (18, 13, 4, 230), (18, 13, 5, 230), (18, 13, 6, 230),
   (18, 13, 7, 230), (18, 13, 8, 230), (18, 13, 9, 230), (18, 13, 10, 230), (18, 13, 11, 230),
   (18, 13, 12, 164), (18, 14, 0, 168), (18, 14, 1, 168), (18, 14, 2, 168), (18, 14, 3, 168),
   (18, 14, 4, 168), (18, 14, 5, 168), (18, 14, 6, 168), (18, 14, 7, 168), (18, 14, 8, 168),
   (18, 14, 9, 168), (18, 14, 10, 168), (18, 14, 11, 168), (18, 14, 12, 168), (18, 14, 13, 102),
   (18, 15, 0, 107), (18, 15, 1, 107), (18, 15, 2, 107), (18, 15, 3, 107), (18, 15, 4, 107),
   (18, 15, 5, 107), (18, 15, 6, 107), (18, 15, 7, 107), (18, 15, 8, 107), (18, 15, 9, 107),
   (18, 15, 10, 107), (18, 15, 11, 107), (18, 15, 12, 107), (18, 15, 13, 84), (18, 15, 14, 40),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 37), (18, 16, 9, 34),
   (18, 16, 10, 32), (18, 16, 11, 28), (18, 16, 12, 23), (18, 16, 13, 16), (18, 16, 14, 3)]

theorem tableRppW_18_27_8_pass :
    ∀ e ∈ tableRppW_18_27_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 7/2`, `M = 512`. -/
def tableRppW_18_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 587), (18, 4, 1, 587), (18, 4, 2, 587), (18, 4, 3, 451),
   (18, 5, 0, 583), (18, 5, 1, 583), (18, 5, 2, 583), (18, 5, 3, 583), (18, 5, 4, 459),
   (18, 6, 0, 568), (18, 6, 1, 568), (18, 6, 2, 568), (18, 6, 3, 568), (18, 6, 4, 568),
   (18, 6, 5, 455), (18, 7, 0, 541), (18, 7, 1, 541), (18, 7, 2, 541), (18, 7, 3, 541),
   (18, 7, 4, 541), (18, 7, 5, 541), (18, 7, 6, 440), (18, 8, 0, 504), (18, 8, 1, 504),
   (18, 8, 2, 504), (18, 8, 3, 504), (18, 8, 4, 504), (18, 8, 5, 504), (18, 8, 6, 504),
   (18, 8, 7, 413), (18, 9, 0, 459), (18, 9, 1, 459), (18, 9, 2, 459), (18, 9, 3, 459),
   (18, 9, 4, 459), (18, 9, 5, 459), (18, 9, 6, 459), (18, 9, 7, 459), (18, 9, 8, 376),
   (18, 10, 0, 408), (18, 10, 1, 408), (18, 10, 2, 408), (18, 10, 3, 408), (18, 10, 4, 408),
   (18, 10, 5, 408), (18, 10, 6, 408), (18, 10, 7, 408), (18, 10, 8, 408), (18, 10, 9, 331),
   (18, 11, 0, 351), (18, 11, 1, 351), (18, 11, 2, 351), (18, 11, 3, 351), (18, 11, 4, 351),
   (18, 11, 5, 351), (18, 11, 6, 351), (18, 11, 7, 351), (18, 11, 8, 351), (18, 11, 9, 351),
   (18, 11, 10, 280), (18, 12, 0, 291), (18, 12, 1, 291), (18, 12, 2, 291), (18, 12, 3, 291),
   (18, 12, 4, 291), (18, 12, 5, 291), (18, 12, 6, 291), (18, 12, 7, 291), (18, 12, 8, 291),
   (18, 12, 9, 291), (18, 12, 10, 291), (18, 12, 11, 223), (18, 13, 0, 229), (18, 13, 1, 229),
   (18, 13, 2, 229), (18, 13, 3, 229), (18, 13, 4, 229), (18, 13, 5, 229), (18, 13, 6, 229),
   (18, 13, 7, 229), (18, 13, 8, 229), (18, 13, 9, 229), (18, 13, 10, 229), (18, 13, 11, 229),
   (18, 13, 12, 163), (18, 14, 0, 167), (18, 14, 1, 167), (18, 14, 2, 167), (18, 14, 3, 167),
   (18, 14, 4, 167), (18, 14, 5, 167), (18, 14, 6, 167), (18, 14, 7, 167), (18, 14, 8, 167),
   (18, 14, 9, 167), (18, 14, 10, 167), (18, 14, 11, 167), (18, 14, 12, 167), (18, 14, 13, 101),
   (18, 15, 0, 107), (18, 15, 1, 107), (18, 15, 2, 107), (18, 15, 3, 107), (18, 15, 4, 107),
   (18, 15, 5, 107), (18, 15, 6, 107), (18, 15, 7, 107), (18, 15, 8, 107), (18, 15, 9, 107),
   (18, 15, 10, 107), (18, 15, 11, 107), (18, 15, 12, 107), (18, 15, 13, 84), (18, 15, 14, 39),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 36), (18, 16, 9, 34),
   (18, 16, 10, 31), (18, 16, 11, 27), (18, 16, 12, 22), (18, 16, 13, 15), (18, 16, 14, 3)]

theorem tableRppW_18_7_2_pass :
    ∀ e ∈ tableRppW_18_7_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 29/8`, `M = 512`. -/
def tableRppW_18_29_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 587), (18, 4, 1, 587), (18, 4, 2, 587), (18, 4, 3, 451),
   (18, 5, 0, 581), (18, 5, 1, 581), (18, 5, 2, 581), (18, 5, 3, 581), (18, 5, 4, 459),
   (18, 6, 0, 566), (18, 6, 1, 566), (18, 6, 2, 566), (18, 6, 3, 566), (18, 6, 4, 566),
   (18, 6, 5, 453), (18, 7, 0, 540), (18, 7, 1, 540), (18, 7, 2, 540), (18, 7, 3, 540),
   (18, 7, 4, 540), (18, 7, 5, 540), (18, 7, 6, 438), (18, 8, 0, 503), (18, 8, 1, 503),
   (18, 8, 2, 503), (18, 8, 3, 503), (18, 8, 4, 503), (18, 8, 5, 503), (18, 8, 6, 503),
   (18, 8, 7, 412), (18, 9, 0, 458), (18, 9, 1, 458), (18, 9, 2, 458), (18, 9, 3, 458),
   (18, 9, 4, 458), (18, 9, 5, 458), (18, 9, 6, 458), (18, 9, 7, 458), (18, 9, 8, 375),
   (18, 10, 0, 406), (18, 10, 1, 406), (18, 10, 2, 406), (18, 10, 3, 406), (18, 10, 4, 406),
   (18, 10, 5, 406), (18, 10, 6, 406), (18, 10, 7, 406), (18, 10, 8, 406), (18, 10, 9, 330),
   (18, 11, 0, 350), (18, 11, 1, 350), (18, 11, 2, 350), (18, 11, 3, 350), (18, 11, 4, 350),
   (18, 11, 5, 350), (18, 11, 6, 350), (18, 11, 7, 350), (18, 11, 8, 350), (18, 11, 9, 350),
   (18, 11, 10, 278), (18, 12, 0, 290), (18, 12, 1, 290), (18, 12, 2, 290), (18, 12, 3, 290),
   (18, 12, 4, 290), (18, 12, 5, 290), (18, 12, 6, 290), (18, 12, 7, 290), (18, 12, 8, 290),
   (18, 12, 9, 290), (18, 12, 10, 290), (18, 12, 11, 222), (18, 13, 0, 228), (18, 13, 1, 228),
   (18, 13, 2, 228), (18, 13, 3, 228), (18, 13, 4, 228), (18, 13, 5, 228), (18, 13, 6, 228),
   (18, 13, 7, 228), (18, 13, 8, 228), (18, 13, 9, 228), (18, 13, 10, 228), (18, 13, 11, 228),
   (18, 13, 12, 162), (18, 14, 0, 166), (18, 14, 1, 166), (18, 14, 2, 166), (18, 14, 3, 166),
   (18, 14, 4, 166), (18, 14, 5, 166), (18, 14, 6, 166), (18, 14, 7, 166), (18, 14, 8, 166),
   (18, 14, 9, 166), (18, 14, 10, 166), (18, 14, 11, 166), (18, 14, 12, 166), (18, 14, 13, 100),
   (18, 15, 0, 106), (18, 15, 1, 106), (18, 15, 2, 106), (18, 15, 3, 106), (18, 15, 4, 106),
   (18, 15, 5, 106), (18, 15, 6, 106), (18, 15, 7, 106), (18, 15, 8, 106), (18, 15, 9, 106),
   (18, 15, 10, 106), (18, 15, 11, 106), (18, 15, 12, 106), (18, 15, 13, 83), (18, 15, 14, 38),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 35), (18, 16, 9, 33),
   (18, 16, 10, 31), (18, 16, 11, 27), (18, 16, 12, 22), (18, 16, 13, 14), (18, 16, 14, 2)]

theorem tableRppW_18_29_8_pass :
    ∀ e ∈ tableRppW_18_29_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 15/4`, `M = 512`. -/
def tableRppW_18_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 587), (18, 4, 1, 587), (18, 4, 2, 587), (18, 4, 3, 451),
   (18, 5, 0, 580), (18, 5, 1, 580), (18, 5, 2, 580), (18, 5, 3, 580), (18, 5, 4, 459),
   (18, 6, 0, 565), (18, 6, 1, 565), (18, 6, 2, 565), (18, 6, 3, 565), (18, 6, 4, 565),
   (18, 6, 5, 452), (18, 7, 0, 538), (18, 7, 1, 538), (18, 7, 2, 538), (18, 7, 3, 538),
   (18, 7, 4, 538), (18, 7, 5, 538), (18, 7, 6, 437), (18, 8, 0, 501), (18, 8, 1, 501),
   (18, 8, 2, 501), (18, 8, 3, 501), (18, 8, 4, 501), (18, 8, 5, 501), (18, 8, 6, 501),
   (18, 8, 7, 410), (18, 9, 0, 456), (18, 9, 1, 456), (18, 9, 2, 456), (18, 9, 3, 456),
   (18, 9, 4, 456), (18, 9, 5, 456), (18, 9, 6, 456), (18, 9, 7, 456), (18, 9, 8, 373),
   (18, 10, 0, 405), (18, 10, 1, 405), (18, 10, 2, 405), (18, 10, 3, 405), (18, 10, 4, 405),
   (18, 10, 5, 405), (18, 10, 6, 405), (18, 10, 7, 405), (18, 10, 8, 405), (18, 10, 9, 328),
   (18, 11, 0, 348), (18, 11, 1, 348), (18, 11, 2, 348), (18, 11, 3, 348), (18, 11, 4, 348),
   (18, 11, 5, 348), (18, 11, 6, 348), (18, 11, 7, 348), (18, 11, 8, 348), (18, 11, 9, 348),
   (18, 11, 10, 277), (18, 12, 0, 289), (18, 12, 1, 289), (18, 12, 2, 289), (18, 12, 3, 289),
   (18, 12, 4, 289), (18, 12, 5, 289), (18, 12, 6, 289), (18, 12, 7, 289), (18, 12, 8, 289),
   (18, 12, 9, 289), (18, 12, 10, 289), (18, 12, 11, 220), (18, 13, 0, 227), (18, 13, 1, 227),
   (18, 13, 2, 227), (18, 13, 3, 227), (18, 13, 4, 227), (18, 13, 5, 227), (18, 13, 6, 227),
   (18, 13, 7, 227), (18, 13, 8, 227), (18, 13, 9, 227), (18, 13, 10, 227), (18, 13, 11, 227),
   (18, 13, 12, 161), (18, 14, 0, 165), (18, 14, 1, 165), (18, 14, 2, 165), (18, 14, 3, 165),
   (18, 14, 4, 165), (18, 14, 5, 165), (18, 14, 6, 165), (18, 14, 7, 165), (18, 14, 8, 165),
   (18, 14, 9, 165), (18, 14, 10, 165), (18, 14, 11, 165), (18, 14, 12, 165), (18, 14, 13, 99),
   (18, 15, 0, 105), (18, 15, 1, 105), (18, 15, 2, 105), (18, 15, 3, 105), (18, 15, 4, 105),
   (18, 15, 5, 105), (18, 15, 6, 105), (18, 15, 7, 105), (18, 15, 8, 105), (18, 15, 9, 105),
   (18, 15, 10, 105), (18, 15, 11, 105), (18, 15, 12, 105), (18, 15, 13, 82), (18, 15, 14, 37),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 37), (18, 16, 8, 35), (18, 16, 9, 33),
   (18, 16, 10, 30), (18, 16, 11, 26), (18, 16, 12, 21), (18, 16, 13, 14), (18, 16, 14, 1)]

theorem tableRppW_18_15_4_pass :
    ∀ e ∈ tableRppW_18_15_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 31/8`, `M = 512`. -/
def tableRppW_18_31_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451),
   (18, 5, 0, 579), (18, 5, 1, 579), (18, 5, 2, 579), (18, 5, 3, 579), (18, 5, 4, 458),
   (18, 6, 0, 563), (18, 6, 1, 563), (18, 6, 2, 563), (18, 6, 3, 563), (18, 6, 4, 563),
   (18, 6, 5, 451), (18, 7, 0, 536), (18, 7, 1, 536), (18, 7, 2, 536), (18, 7, 3, 536),
   (18, 7, 4, 536), (18, 7, 5, 536), (18, 7, 6, 435), (18, 8, 0, 499), (18, 8, 1, 499),
   (18, 8, 2, 499), (18, 8, 3, 499), (18, 8, 4, 499), (18, 8, 5, 499), (18, 8, 6, 499),
   (18, 8, 7, 408), (18, 9, 0, 454), (18, 9, 1, 454), (18, 9, 2, 454), (18, 9, 3, 454),
   (18, 9, 4, 454), (18, 9, 5, 454), (18, 9, 6, 454), (18, 9, 7, 454), (18, 9, 8, 371),
   (18, 10, 0, 403), (18, 10, 1, 403), (18, 10, 2, 403), (18, 10, 3, 403), (18, 10, 4, 403),
   (18, 10, 5, 403), (18, 10, 6, 403), (18, 10, 7, 403), (18, 10, 8, 403), (18, 10, 9, 326),
   (18, 11, 0, 347), (18, 11, 1, 347), (18, 11, 2, 347), (18, 11, 3, 347), (18, 11, 4, 347),
   (18, 11, 5, 347), (18, 11, 6, 347), (18, 11, 7, 347), (18, 11, 8, 347), (18, 11, 9, 347),
   (18, 11, 10, 275), (18, 12, 0, 287), (18, 12, 1, 287), (18, 12, 2, 287), (18, 12, 3, 287),
   (18, 12, 4, 287), (18, 12, 5, 287), (18, 12, 6, 287), (18, 12, 7, 287), (18, 12, 8, 287),
   (18, 12, 9, 287), (18, 12, 10, 287), (18, 12, 11, 219), (18, 13, 0, 226), (18, 13, 1, 226),
   (18, 13, 2, 226), (18, 13, 3, 226), (18, 13, 4, 226), (18, 13, 5, 226), (18, 13, 6, 226),
   (18, 13, 7, 226), (18, 13, 8, 226), (18, 13, 9, 226), (18, 13, 10, 226), (18, 13, 11, 226),
   (18, 13, 12, 159), (18, 14, 0, 164), (18, 14, 1, 164), (18, 14, 2, 164), (18, 14, 3, 164),
   (18, 14, 4, 164), (18, 14, 5, 164), (18, 14, 6, 164), (18, 14, 7, 164), (18, 14, 8, 164),
   (18, 14, 9, 164), (18, 14, 10, 164), (18, 14, 11, 164), (18, 14, 12, 164), (18, 14, 13, 98),
   (18, 15, 0, 105), (18, 15, 1, 105), (18, 15, 2, 105), (18, 15, 3, 105), (18, 15, 4, 105),
   (18, 15, 5, 105), (18, 15, 6, 105), (18, 15, 7, 105), (18, 15, 8, 105), (18, 15, 9, 105),
   (18, 15, 10, 105), (18, 15, 11, 105), (18, 15, 12, 105), (18, 15, 13, 81), (18, 15, 14, 36),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 36), (18, 16, 8, 35), (18, 16, 9, 32),
   (18, 16, 10, 30), (18, 16, 11, 26), (18, 16, 12, 21), (18, 16, 13, 13), (18, 16, 14, 1)]

theorem tableRppW_18_31_8_pass :
    ∀ e ∈ tableRppW_18_31_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 67/16`, `M = 512`. -/
def tableRppW_18_67_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451),
   (18, 5, 0, 577), (18, 5, 1, 577), (18, 5, 2, 577), (18, 5, 3, 577), (18, 5, 4, 458),
   (18, 6, 0, 559), (18, 6, 1, 559), (18, 6, 2, 559), (18, 6, 3, 559), (18, 6, 4, 559),
   (18, 6, 5, 449), (18, 7, 0, 532), (18, 7, 1, 532), (18, 7, 2, 532), (18, 7, 3, 532),
   (18, 7, 4, 532), (18, 7, 5, 532), (18, 7, 6, 431), (18, 8, 0, 496), (18, 8, 1, 496),
   (18, 8, 2, 496), (18, 8, 3, 496), (18, 8, 4, 496), (18, 8, 5, 496), (18, 8, 6, 496),
   (18, 8, 7, 404), (18, 9, 0, 451), (18, 9, 1, 451), (18, 9, 2, 451), (18, 9, 3, 451),
   (18, 9, 4, 451), (18, 9, 5, 451), (18, 9, 6, 451), (18, 9, 7, 451), (18, 9, 8, 368),
   (18, 10, 0, 400), (18, 10, 1, 400), (18, 10, 2, 400), (18, 10, 3, 400), (18, 10, 4, 400),
   (18, 10, 5, 400), (18, 10, 6, 400), (18, 10, 7, 400), (18, 10, 8, 400), (18, 10, 9, 323),
   (18, 11, 0, 344), (18, 11, 1, 344), (18, 11, 2, 344), (18, 11, 3, 344), (18, 11, 4, 344),
   (18, 11, 5, 344), (18, 11, 6, 344), (18, 11, 7, 344), (18, 11, 8, 344), (18, 11, 9, 344),
   (18, 11, 10, 272), (18, 12, 0, 285), (18, 12, 1, 285), (18, 12, 2, 285), (18, 12, 3, 285),
   (18, 12, 4, 285), (18, 12, 5, 285), (18, 12, 6, 285), (18, 12, 7, 285), (18, 12, 8, 285),
   (18, 12, 9, 285), (18, 12, 10, 285), (18, 12, 11, 216), (18, 13, 0, 223), (18, 13, 1, 223),
   (18, 13, 2, 223), (18, 13, 3, 223), (18, 13, 4, 223), (18, 13, 5, 223), (18, 13, 6, 223),
   (18, 13, 7, 223), (18, 13, 8, 223), (18, 13, 9, 223), (18, 13, 10, 223), (18, 13, 11, 223),
   (18, 13, 12, 157), (18, 14, 0, 162), (18, 14, 1, 162), (18, 14, 2, 162), (18, 14, 3, 162),
   (18, 14, 4, 162), (18, 14, 5, 162), (18, 14, 6, 162), (18, 14, 7, 162), (18, 14, 8, 162),
   (18, 14, 9, 162), (18, 14, 10, 162), (18, 14, 11, 162), (18, 14, 12, 162), (18, 14, 13, 95),
   (18, 15, 0, 103), (18, 15, 1, 103), (18, 15, 2, 103), (18, 15, 3, 103), (18, 15, 4, 103),
   (18, 15, 5, 103), (18, 15, 6, 103), (18, 15, 7, 103), (18, 15, 8, 103), (18, 15, 9, 103),
   (18, 15, 10, 103), (18, 15, 11, 103), (18, 15, 12, 103), (18, 15, 13, 80), (18, 15, 14, 34),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 37), (18, 16, 7, 35), (18, 16, 8, 33), (18, 16, 9, 31),
   (18, 16, 10, 28), (18, 16, 11, 25), (18, 16, 12, 20), (18, 16, 13, 12)]

theorem tableRppW_18_67_16_pass :
    ∀ e ∈ tableRppW_18_67_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((67 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 69/16`, `M = 512`. -/
def tableRppW_18_69_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451),
   (18, 5, 0, 577), (18, 5, 1, 577), (18, 5, 2, 577), (18, 5, 3, 577), (18, 5, 4, 458),
   (18, 6, 0, 558), (18, 6, 1, 558), (18, 6, 2, 558), (18, 6, 3, 558), (18, 6, 4, 558),
   (18, 6, 5, 449), (18, 7, 0, 531), (18, 7, 1, 531), (18, 7, 2, 531), (18, 7, 3, 531),
   (18, 7, 4, 531), (18, 7, 5, 531), (18, 7, 6, 430), (18, 8, 0, 494), (18, 8, 1, 494),
   (18, 8, 2, 494), (18, 8, 3, 494), (18, 8, 4, 494), (18, 8, 5, 494), (18, 8, 6, 494),
   (18, 8, 7, 403), (18, 9, 0, 450), (18, 9, 1, 450), (18, 9, 2, 450), (18, 9, 3, 450),
   (18, 9, 4, 450), (18, 9, 5, 450), (18, 9, 6, 450), (18, 9, 7, 450), (18, 9, 8, 366),
   (18, 10, 0, 399), (18, 10, 1, 399), (18, 10, 2, 399), (18, 10, 3, 399), (18, 10, 4, 399),
   (18, 10, 5, 399), (18, 10, 6, 399), (18, 10, 7, 399), (18, 10, 8, 399), (18, 10, 9, 322),
   (18, 11, 0, 343), (18, 11, 1, 343), (18, 11, 2, 343), (18, 11, 3, 343), (18, 11, 4, 343),
   (18, 11, 5, 343), (18, 11, 6, 343), (18, 11, 7, 343), (18, 11, 8, 343), (18, 11, 9, 343),
   (18, 11, 10, 271), (18, 12, 0, 284), (18, 12, 1, 284), (18, 12, 2, 284), (18, 12, 3, 284),
   (18, 12, 4, 284), (18, 12, 5, 284), (18, 12, 6, 284), (18, 12, 7, 284), (18, 12, 8, 284),
   (18, 12, 9, 284), (18, 12, 10, 284), (18, 12, 11, 215), (18, 13, 0, 223), (18, 13, 1, 223),
   (18, 13, 2, 223), (18, 13, 3, 223), (18, 13, 4, 223), (18, 13, 5, 223), (18, 13, 6, 223),
   (18, 13, 7, 223), (18, 13, 8, 223), (18, 13, 9, 223), (18, 13, 10, 223), (18, 13, 11, 223),
   (18, 13, 12, 156), (18, 14, 0, 161), (18, 14, 1, 161), (18, 14, 2, 161), (18, 14, 3, 161),
   (18, 14, 4, 161), (18, 14, 5, 161), (18, 14, 6, 161), (18, 14, 7, 161), (18, 14, 8, 161),
   (18, 14, 9, 161), (18, 14, 10, 161), (18, 14, 11, 161), (18, 14, 12, 161), (18, 14, 13, 95),
   (18, 15, 0, 103), (18, 15, 1, 103), (18, 15, 2, 103), (18, 15, 3, 103), (18, 15, 4, 103),
   (18, 15, 5, 103), (18, 15, 6, 103), (18, 15, 7, 103), (18, 15, 8, 103), (18, 15, 9, 103),
   (18, 15, 10, 103), (18, 15, 11, 103), (18, 15, 12, 103), (18, 15, 13, 79), (18, 15, 14, 33),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 37), (18, 16, 6, 36), (18, 16, 7, 35), (18, 16, 8, 33), (18, 16, 9, 31),
   (18, 16, 10, 28), (18, 16, 11, 24), (18, 16, 12, 19), (18, 16, 13, 11)]

theorem tableRppW_18_69_16_pass :
    ∀ e ∈ tableRppW_18_69_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 79/16`, `M = 512`. -/
def tableRppW_18_79_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451),
   (18, 5, 0, 577), (18, 5, 1, 577), (18, 5, 2, 577), (18, 5, 3, 577), (18, 5, 4, 458),
   (18, 6, 0, 554), (18, 6, 1, 554), (18, 6, 2, 554), (18, 6, 3, 554), (18, 6, 4, 554),
   (18, 6, 5, 449), (18, 7, 0, 524), (18, 7, 1, 524), (18, 7, 2, 524), (18, 7, 3, 524),
   (18, 7, 4, 524), (18, 7, 5, 524), (18, 7, 6, 426), (18, 8, 0, 488), (18, 8, 1, 488),
   (18, 8, 2, 488), (18, 8, 3, 488), (18, 8, 4, 488), (18, 8, 5, 488), (18, 8, 6, 488),
   (18, 8, 7, 396), (18, 9, 0, 443), (18, 9, 1, 443), (18, 9, 2, 443), (18, 9, 3, 443),
   (18, 9, 4, 443), (18, 9, 5, 443), (18, 9, 6, 443), (18, 9, 7, 443), (18, 9, 8, 360),
   (18, 10, 0, 393), (18, 10, 1, 393), (18, 10, 2, 393), (18, 10, 3, 393), (18, 10, 4, 393),
   (18, 10, 5, 393), (18, 10, 6, 393), (18, 10, 7, 393), (18, 10, 8, 393), (18, 10, 9, 315),
   (18, 11, 0, 338), (18, 11, 1, 338), (18, 11, 2, 338), (18, 11, 3, 338), (18, 11, 4, 338),
   (18, 11, 5, 338), (18, 11, 6, 338), (18, 11, 7, 338), (18, 11, 8, 338), (18, 11, 9, 338),
   (18, 11, 10, 265), (18, 12, 0, 279), (18, 12, 1, 279), (18, 12, 2, 279), (18, 12, 3, 279),
   (18, 12, 4, 279), (18, 12, 5, 279), (18, 12, 6, 279), (18, 12, 7, 279), (18, 12, 8, 279),
   (18, 12, 9, 279), (18, 12, 10, 279), (18, 12, 11, 210), (18, 13, 0, 219), (18, 13, 1, 219),
   (18, 13, 2, 219), (18, 13, 3, 219), (18, 13, 4, 219), (18, 13, 5, 219), (18, 13, 6, 219),
   (18, 13, 7, 219), (18, 13, 8, 219), (18, 13, 9, 219), (18, 13, 10, 219), (18, 13, 11, 219),
   (18, 13, 12, 151), (18, 14, 0, 158), (18, 14, 1, 158), (18, 14, 2, 158), (18, 14, 3, 158),
   (18, 14, 4, 158), (18, 14, 5, 158), (18, 14, 6, 158), (18, 14, 7, 158), (18, 14, 8, 158),
   (18, 14, 9, 158), (18, 14, 10, 158), (18, 14, 11, 158), (18, 14, 12, 158), (18, 14, 13, 91),
   (18, 15, 0, 100), (18, 15, 1, 100), (18, 15, 2, 100), (18, 15, 3, 100), (18, 15, 4, 100),
   (18, 15, 5, 100), (18, 15, 6, 100), (18, 15, 7, 100), (18, 15, 8, 100), (18, 15, 9, 100),
   (18, 15, 10, 100), (18, 15, 11, 100), (18, 15, 12, 100), (18, 15, 13, 76), (18, 15, 14, 30),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 37),
   (18, 16, 5, 36), (18, 16, 6, 34), (18, 16, 7, 33), (18, 16, 8, 31), (18, 16, 9, 29),
   (18, 16, 10, 26), (18, 16, 11, 22), (18, 16, 12, 17), (18, 16, 13, 9)]

theorem tableRppW_18_79_16_pass :
    ∀ e ∈ tableRppW_18_79_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 85/16`, `M = 512`. -/
def tableRppW_18_85_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451),
   (18, 5, 0, 577), (18, 5, 1, 577), (18, 5, 2, 577), (18, 5, 3, 577), (18, 5, 4, 458),
   (18, 6, 0, 554), (18, 6, 1, 554), (18, 6, 2, 554), (18, 6, 3, 554), (18, 6, 4, 554),
   (18, 6, 5, 449), (18, 7, 0, 522), (18, 7, 1, 522), (18, 7, 2, 522), (18, 7, 3, 522),
   (18, 7, 4, 522), (18, 7, 5, 522), (18, 7, 6, 426), (18, 8, 0, 484), (18, 8, 1, 484),
   (18, 8, 2, 484), (18, 8, 3, 484), (18, 8, 4, 484), (18, 8, 5, 484), (18, 8, 6, 484),
   (18, 8, 7, 394), (18, 9, 0, 440), (18, 9, 1, 440), (18, 9, 2, 440), (18, 9, 3, 440),
   (18, 9, 4, 440), (18, 9, 5, 440), (18, 9, 6, 440), (18, 9, 7, 440), (18, 9, 8, 356),
   (18, 10, 0, 390), (18, 10, 1, 390), (18, 10, 2, 390), (18, 10, 3, 390), (18, 10, 4, 390),
   (18, 10, 5, 390), (18, 10, 6, 390), (18, 10, 7, 390), (18, 10, 8, 390), (18, 10, 9, 312),
   (18, 11, 0, 335), (18, 11, 1, 335), (18, 11, 2, 335), (18, 11, 3, 335), (18, 11, 4, 335),
   (18, 11, 5, 335), (18, 11, 6, 335), (18, 11, 7, 335), (18, 11, 8, 335), (18, 11, 9, 335),
   (18, 11, 10, 262), (18, 12, 0, 277), (18, 12, 1, 277), (18, 12, 2, 277), (18, 12, 3, 277),
   (18, 12, 4, 277), (18, 12, 5, 277), (18, 12, 6, 277), (18, 12, 7, 277), (18, 12, 8, 277),
   (18, 12, 9, 277), (18, 12, 10, 277), (18, 12, 11, 207), (18, 13, 0, 217), (18, 13, 1, 217),
   (18, 13, 2, 217), (18, 13, 3, 217), (18, 13, 4, 217), (18, 13, 5, 217), (18, 13, 6, 217),
   (18, 13, 7, 217), (18, 13, 8, 217), (18, 13, 9, 217), (18, 13, 10, 217), (18, 13, 11, 217),
   (18, 13, 12, 149), (18, 14, 0, 156), (18, 14, 1, 156), (18, 14, 2, 156), (18, 14, 3, 156),
   (18, 14, 4, 156), (18, 14, 5, 156), (18, 14, 6, 156), (18, 14, 7, 156), (18, 14, 8, 156),
   (18, 14, 9, 156), (18, 14, 10, 156), (18, 14, 11, 156), (18, 14, 12, 156), (18, 14, 13, 89),
   (18, 15, 0, 99), (18, 15, 1, 99), (18, 15, 2, 99), (18, 15, 3, 99), (18, 15, 4, 99),
   (18, 15, 5, 99), (18, 15, 6, 99), (18, 15, 7, 99), (18, 15, 8, 99), (18, 15, 9, 99),
   (18, 15, 10, 99), (18, 15, 11, 99), (18, 15, 12, 99), (18, 15, 13, 75), (18, 15, 14, 28),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 37), (18, 16, 4, 36),
   (18, 16, 5, 35), (18, 16, 6, 34), (18, 16, 7, 32), (18, 16, 8, 30), (18, 16, 9, 28),
   (18, 16, 10, 25), (18, 16, 11, 21), (18, 16, 12, 16), (18, 16, 13, 8)]

theorem tableRppW_18_85_16_pass :
    ∀ e ∈ tableRppW_18_85_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((85 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 11/2`, `M = 512`. -/
def tableRppW_18_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451),
   (18, 5, 0, 577), (18, 5, 1, 577), (18, 5, 2, 577), (18, 5, 3, 577), (18, 5, 4, 458),
   (18, 6, 0, 554), (18, 6, 1, 554), (18, 6, 2, 554), (18, 6, 3, 554), (18, 6, 4, 554),
   (18, 6, 5, 449), (18, 7, 0, 521), (18, 7, 1, 521), (18, 7, 2, 521), (18, 7, 3, 521),
   (18, 7, 4, 521), (18, 7, 5, 521), (18, 7, 6, 426), (18, 8, 0, 483), (18, 8, 1, 483),
   (18, 8, 2, 483), (18, 8, 3, 483), (18, 8, 4, 483), (18, 8, 5, 483), (18, 8, 6, 483),
   (18, 8, 7, 393), (18, 9, 0, 439), (18, 9, 1, 439), (18, 9, 2, 439), (18, 9, 3, 439),
   (18, 9, 4, 439), (18, 9, 5, 439), (18, 9, 6, 439), (18, 9, 7, 439), (18, 9, 8, 355),
   (18, 10, 0, 389), (18, 10, 1, 389), (18, 10, 2, 389), (18, 10, 3, 389), (18, 10, 4, 389),
   (18, 10, 5, 389), (18, 10, 6, 389), (18, 10, 7, 389), (18, 10, 8, 389), (18, 10, 9, 311),
   (18, 11, 0, 334), (18, 11, 1, 334), (18, 11, 2, 334), (18, 11, 3, 334), (18, 11, 4, 334),
   (18, 11, 5, 334), (18, 11, 6, 334), (18, 11, 7, 334), (18, 11, 8, 334), (18, 11, 9, 334),
   (18, 11, 10, 261), (18, 12, 0, 276), (18, 12, 1, 276), (18, 12, 2, 276), (18, 12, 3, 276),
   (18, 12, 4, 276), (18, 12, 5, 276), (18, 12, 6, 276), (18, 12, 7, 276), (18, 12, 8, 276),
   (18, 12, 9, 276), (18, 12, 10, 276), (18, 12, 11, 206), (18, 13, 0, 216), (18, 13, 1, 216),
   (18, 13, 2, 216), (18, 13, 3, 216), (18, 13, 4, 216), (18, 13, 5, 216), (18, 13, 6, 216),
   (18, 13, 7, 216), (18, 13, 8, 216), (18, 13, 9, 216), (18, 13, 10, 216), (18, 13, 11, 216),
   (18, 13, 12, 148), (18, 14, 0, 156), (18, 14, 1, 156), (18, 14, 2, 156), (18, 14, 3, 156),
   (18, 14, 4, 156), (18, 14, 5, 156), (18, 14, 6, 156), (18, 14, 7, 156), (18, 14, 8, 156),
   (18, 14, 9, 156), (18, 14, 10, 156), (18, 14, 11, 156), (18, 14, 12, 156), (18, 14, 13, 88),
   (18, 15, 0, 98), (18, 15, 1, 98), (18, 15, 2, 98), (18, 15, 3, 98), (18, 15, 4, 98),
   (18, 15, 5, 98), (18, 15, 6, 98), (18, 15, 7, 98), (18, 15, 8, 98), (18, 15, 9, 98),
   (18, 15, 10, 98), (18, 15, 11, 98), (18, 15, 12, 98), (18, 15, 13, 74), (18, 15, 14, 28),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 37), (18, 16, 3, 36), (18, 16, 4, 36),
   (18, 16, 5, 34), (18, 16, 6, 33), (18, 16, 7, 32), (18, 16, 8, 30), (18, 16, 9, 28),
   (18, 16, 10, 25), (18, 16, 11, 21), (18, 16, 12, 16), (18, 16, 13, 8)]

theorem tableRppW_18_11_2_pass :
    ∀ e ∈ tableRppW_18_11_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 6/1`, `M = 512`. -/
def tableRppW_18_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451),
   (18, 5, 0, 577), (18, 5, 1, 577), (18, 5, 2, 577), (18, 5, 3, 577), (18, 5, 4, 458),
   (18, 6, 0, 554), (18, 6, 1, 554), (18, 6, 2, 554), (18, 6, 3, 554), (18, 6, 4, 554),
   (18, 6, 5, 449), (18, 7, 0, 521), (18, 7, 1, 521), (18, 7, 2, 521), (18, 7, 3, 521),
   (18, 7, 4, 521), (18, 7, 5, 521), (18, 7, 6, 426), (18, 8, 0, 480), (18, 8, 1, 480),
   (18, 8, 2, 480), (18, 8, 3, 480), (18, 8, 4, 480), (18, 8, 5, 480), (18, 8, 6, 480),
   (18, 8, 7, 393), (18, 9, 0, 435), (18, 9, 1, 435), (18, 9, 2, 435), (18, 9, 3, 435),
   (18, 9, 4, 435), (18, 9, 5, 435), (18, 9, 6, 435), (18, 9, 7, 435), (18, 9, 8, 352),
   (18, 10, 0, 385), (18, 10, 1, 385), (18, 10, 2, 385), (18, 10, 3, 385), (18, 10, 4, 385),
   (18, 10, 5, 385), (18, 10, 6, 385), (18, 10, 7, 385), (18, 10, 8, 385), (18, 10, 9, 307),
   (18, 11, 0, 331), (18, 11, 1, 331), (18, 11, 2, 331), (18, 11, 3, 331), (18, 11, 4, 331),
   (18, 11, 5, 331), (18, 11, 6, 331), (18, 11, 7, 331), (18, 11, 8, 331), (18, 11, 9, 331),
   (18, 11, 10, 257), (18, 12, 0, 273), (18, 12, 1, 273), (18, 12, 2, 273), (18, 12, 3, 273),
   (18, 12, 4, 273), (18, 12, 5, 273), (18, 12, 6, 273), (18, 12, 7, 273), (18, 12, 8, 273),
   (18, 12, 9, 273), (18, 12, 10, 273), (18, 12, 11, 203), (18, 13, 0, 213), (18, 13, 1, 213),
   (18, 13, 2, 213), (18, 13, 3, 213), (18, 13, 4, 213), (18, 13, 5, 213), (18, 13, 6, 213),
   (18, 13, 7, 213), (18, 13, 8, 213), (18, 13, 9, 213), (18, 13, 10, 213), (18, 13, 11, 213),
   (18, 13, 12, 145), (18, 14, 0, 154), (18, 14, 1, 154), (18, 14, 2, 154), (18, 14, 3, 154),
   (18, 14, 4, 154), (18, 14, 5, 154), (18, 14, 6, 154), (18, 14, 7, 154), (18, 14, 8, 154),
   (18, 14, 9, 154), (18, 14, 10, 154), (18, 14, 11, 154), (18, 14, 12, 154), (18, 14, 13, 85),
   (18, 15, 0, 97), (18, 15, 1, 97), (18, 15, 2, 97), (18, 15, 3, 97), (18, 15, 4, 97),
   (18, 15, 5, 97), (18, 15, 6, 97), (18, 15, 7, 97), (18, 15, 8, 97), (18, 15, 9, 97),
   (18, 15, 10, 97), (18, 15, 11, 97), (18, 15, 12, 97), (18, 15, 13, 73), (18, 15, 14, 26),
   (18, 16, 0, 35), (18, 16, 1, 37), (18, 16, 2, 36), (18, 16, 3, 35), (18, 16, 4, 35),
   (18, 16, 5, 34), (18, 16, 6, 32), (18, 16, 7, 31), (18, 16, 8, 29), (18, 16, 9, 27),
   (18, 16, 10, 24), (18, 16, 11, 20), (18, 16, 12, 15), (18, 16, 13, 7)]

theorem tableRppW_18_6_1_pass :
    ∀ e ∈ tableRppW_18_6_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 18`, `W_hi = 9/1`, `M = 512`. -/
def tableRppW_18_9_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 219), (18, 2, 0, 549), (18, 2, 1, 350), (18, 3, 0, 579), (18, 3, 1, 579),
   (18, 3, 2, 421), (18, 4, 0, 586), (18, 4, 1, 586), (18, 4, 2, 586), (18, 4, 3, 451),
   (18, 5, 0, 577), (18, 5, 1, 577), (18, 5, 2, 577), (18, 5, 3, 577), (18, 5, 4, 458),
   (18, 6, 0, 554), (18, 6, 1, 554), (18, 6, 2, 554), (18, 6, 3, 554), (18, 6, 4, 554),
   (18, 6, 5, 449), (18, 7, 0, 521), (18, 7, 1, 521), (18, 7, 2, 521), (18, 7, 3, 521),
   (18, 7, 4, 521), (18, 7, 5, 521), (18, 7, 6, 426), (18, 8, 0, 480), (18, 8, 1, 480),
   (18, 8, 2, 480), (18, 8, 3, 480), (18, 8, 4, 480), (18, 8, 5, 480), (18, 8, 6, 480),
   (18, 8, 7, 393), (18, 9, 0, 432), (18, 9, 1, 432), (18, 9, 2, 432), (18, 9, 3, 432),
   (18, 9, 4, 432), (18, 9, 5, 432), (18, 9, 6, 432), (18, 9, 7, 432), (18, 9, 8, 352),
   (18, 10, 0, 380), (18, 10, 1, 380), (18, 10, 2, 380), (18, 10, 3, 380), (18, 10, 4, 380),
   (18, 10, 5, 380), (18, 10, 6, 380), (18, 10, 7, 380), (18, 10, 8, 380), (18, 10, 9, 304),
   (18, 11, 0, 324), (18, 11, 1, 324), (18, 11, 2, 324), (18, 11, 3, 324), (18, 11, 4, 324),
   (18, 11, 5, 324), (18, 11, 6, 324), (18, 11, 7, 324), (18, 11, 8, 324), (18, 11, 9, 324),
   (18, 11, 10, 252), (18, 12, 0, 266), (18, 12, 1, 266), (18, 12, 2, 266), (18, 12, 3, 266),
   (18, 12, 4, 266), (18, 12, 5, 266), (18, 12, 6, 266), (18, 12, 7, 266), (18, 12, 8, 266),
   (18, 12, 9, 266), (18, 12, 10, 266), (18, 12, 11, 196), (18, 13, 0, 206), (18, 13, 1, 206),
   (18, 13, 2, 206), (18, 13, 3, 206), (18, 13, 4, 206), (18, 13, 5, 206), (18, 13, 6, 206),
   (18, 13, 7, 206), (18, 13, 8, 206), (18, 13, 9, 206), (18, 13, 10, 206), (18, 13, 11, 206),
   (18, 13, 12, 138), (18, 14, 0, 148), (18, 14, 1, 148), (18, 14, 2, 148), (18, 14, 3, 148),
   (18, 14, 4, 148), (18, 14, 5, 148), (18, 14, 6, 148), (18, 14, 7, 148), (18, 14, 8, 148),
   (18, 14, 9, 148), (18, 14, 10, 148), (18, 14, 11, 148), (18, 14, 12, 148), (18, 14, 13, 78),
   (18, 15, 0, 92), (18, 15, 1, 92), (18, 15, 2, 92), (18, 15, 3, 92), (18, 15, 4, 92),
   (18, 15, 5, 92), (18, 15, 6, 92), (18, 15, 7, 92), (18, 15, 8, 92), (18, 15, 9, 92),
   (18, 15, 10, 92), (18, 15, 11, 92), (18, 15, 12, 92), (18, 15, 13, 68), (18, 15, 14, 20),
   (18, 16, 0, 35), (18, 16, 1, 34), (18, 16, 2, 34), (18, 16, 3, 33), (18, 16, 4, 32),
   (18, 16, 5, 31), (18, 16, 6, 30), (18, 16, 7, 28), (18, 16, 8, 26), (18, 16, 9, 24),
   (18, 16, 10, 21), (18, 16, 11, 17), (18, 16, 12, 11), (18, 16, 13, 3)]

theorem tableRppW_18_9_1_pass :
    ∀ e ∈ tableRppW_18_9_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 18..18`, `M = 512`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (18, (25 : ℚ) / 16, tableRppW_18_25_16),
  (18, (13 : ℚ) / 8, tableRppW_18_13_8),
  (18, (27 : ℚ) / 16, tableRppW_18_27_16),
  (18, (29 : ℚ) / 16, tableRppW_18_29_16),
  (18, (15 : ℚ) / 8, tableRppW_18_15_8),
  (18, (31 : ℚ) / 16, tableRppW_18_31_16),
  (18, (33 : ℚ) / 16, tableRppW_18_33_16),
  (18, (17 : ℚ) / 8, tableRppW_18_17_8),
  (18, (35 : ℚ) / 16, tableRppW_18_35_16),
  (18, (37 : ℚ) / 16, tableRppW_18_37_16),
  (18, (19 : ℚ) / 8, tableRppW_18_19_8),
  (18, (5 : ℚ) / 2, tableRppW_18_5_2),
  (18, (41 : ℚ) / 16, tableRppW_18_41_16),
  (18, (21 : ℚ) / 8, tableRppW_18_21_8),
  (18, (43 : ℚ) / 16, tableRppW_18_43_16),
  (18, (11 : ℚ) / 4, tableRppW_18_11_4),
  (18, (45 : ℚ) / 16, tableRppW_18_45_16),
  (18, (23 : ℚ) / 8, tableRppW_18_23_8),
  (18, (47 : ℚ) / 16, tableRppW_18_47_16),
  (18, (3 : ℚ), tableRppW_18_3_1),
  (18, (49 : ℚ) / 16, tableRppW_18_49_16),
  (18, (25 : ℚ) / 8, tableRppW_18_25_8),
  (18, (13 : ℚ) / 4, tableRppW_18_13_4),
  (18, (53 : ℚ) / 16, tableRppW_18_53_16),
  (18, (27 : ℚ) / 8, tableRppW_18_27_8),
  (18, (7 : ℚ) / 2, tableRppW_18_7_2),
  (18, (29 : ℚ) / 8, tableRppW_18_29_8),
  (18, (15 : ℚ) / 4, tableRppW_18_15_4),
  (18, (31 : ℚ) / 8, tableRppW_18_31_8),
  (18, (67 : ℚ) / 16, tableRppW_18_67_16),
  (18, (69 : ℚ) / 16, tableRppW_18_69_16),
  (18, (79 : ℚ) / 16, tableRppW_18_79_16),
  (18, (85 : ℚ) / 16, tableRppW_18_85_16),
  (18, (11 : ℚ) / 2, tableRppW_18_11_2),
  (18, (6 : ℚ), tableRppW_18_6_1),
  (18, (9 : ℚ), tableRppW_18_9_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 128 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_18_25_16_pass e he
  · exact tableRppW_18_13_8_pass e he
  · exact tableRppW_18_27_16_pass e he
  · exact tableRppW_18_29_16_pass e he
  · exact tableRppW_18_15_8_pass e he
  · exact tableRppW_18_31_16_pass e he
  · exact tableRppW_18_33_16_pass e he
  · exact tableRppW_18_17_8_pass e he
  · exact tableRppW_18_35_16_pass e he
  · exact tableRppW_18_37_16_pass e he
  · exact tableRppW_18_19_8_pass e he
  · exact tableRppW_18_5_2_pass e he
  · exact tableRppW_18_41_16_pass e he
  · exact tableRppW_18_21_8_pass e he
  · exact tableRppW_18_43_16_pass e he
  · exact tableRppW_18_11_4_pass e he
  · exact tableRppW_18_45_16_pass e he
  · exact tableRppW_18_23_8_pass e he
  · exact tableRppW_18_47_16_pass e he
  · exact tableRppW_18_3_1_pass e he
  · exact tableRppW_18_49_16_pass e he
  · exact tableRppW_18_25_8_pass e he
  · exact tableRppW_18_13_4_pass e he
  · exact tableRppW_18_53_16_pass e he
  · exact tableRppW_18_27_8_pass e he
  · exact tableRppW_18_7_2_pass e he
  · exact tableRppW_18_29_8_pass e he
  · exact tableRppW_18_15_4_pass e he
  · exact tableRppW_18_31_8_pass e he
  · exact tableRppW_18_67_16_pass e he
  · exact tableRppW_18_69_16_pass e he
  · exact tableRppW_18_79_16_pass e he
  · exact tableRppW_18_85_16_pass e he
  · exact tableRppW_18_11_2_pass e he
  · exact tableRppW_18_6_1_pass e he
  · exact tableRppW_18_9_1_pass e he

/-- Lookup maximal shift `a` for `(n, j, s, W_hi)` in `rppWSliceTables`. -/
def lookupRppWShift (n j s : ℕ) (W_hi : ℚ) : Option ℕ :=
  match rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with
  | none => none
  | some entry =>
    match entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => none
    | some e => some e.2.2.2

/-- Soundness of `lookupRppWShift`: any `some a` yields `RppAllOKWQ 128 2 n j s a 512 W_hi`. -/
theorem rppAllOKWQ_of_lookup {n j s a : ℕ} {W_hi : ℚ}
    (h : lookupRppWShift n j s W_hi = some a) :
    RppAllOKWQ 128 2 n j s a 512 W_hi := by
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
    RppAllOKWQ 128 2 n j 0 a 512 W_hi :=
  rppAllOKWQ_of_lookup h

end LonelyRunner.BudgetTablesW18
