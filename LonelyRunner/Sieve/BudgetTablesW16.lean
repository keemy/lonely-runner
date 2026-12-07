module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 16..16`, `Q = 128`, `ρmin = 2`, `M = 512`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 128 2 n j s a 512 W_hi` shifts across `n = 16..16` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQ` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW16

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 16`) -/

def certRowsW_16_25_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 524), (16, 3, 1, 524)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c0_pass :
    ∀ e ∈ certRowsW_16_25_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 535), (16, 4, 1, 535), (16, 4, 2, 535), (16, 4, 3, 396)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c1_pass :
    ∀ e ∈ certRowsW_16_25_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 526), (16, 5, 1, 526), (16, 5, 2, 526), (16, 5, 3, 526), (16, 5, 4, 407)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c2_pass :
    ∀ e ∈ certRowsW_16_25_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 503), (16, 6, 1, 503), (16, 6, 2, 503), (16, 6, 3, 503), (16, 6, 4, 503),
   (16, 6, 5, 398)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c3_pass :
    ∀ e ∈ certRowsW_16_25_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 467), (16, 7, 1, 467), (16, 7, 2, 467), (16, 7, 3, 467), (16, 7, 4, 467),
   (16, 7, 5, 467), (16, 7, 6, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c4_pass :
    ∀ e ∈ certRowsW_16_25_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 423), (16, 8, 1, 423), (16, 8, 2, 423), (16, 8, 3, 423), (16, 8, 4, 423),
   (16, 8, 5, 423), (16, 8, 6, 423), (16, 8, 7, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c5_pass :
    ∀ e ∈ certRowsW_16_25_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 371), (16, 9, 1, 371), (16, 9, 2, 371), (16, 9, 3, 371), (16, 9, 4, 371),
   (16, 9, 5, 371), (16, 9, 6, 371), (16, 9, 7, 371), (16, 9, 8, 295)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c6_pass :
    ∀ e ∈ certRowsW_16_25_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 313), (16, 10, 1, 313), (16, 10, 2, 313), (16, 10, 3, 313), (16, 10, 4, 313),
   (16, 10, 5, 313), (16, 10, 6, 313), (16, 10, 7, 313), (16, 10, 8, 313), (16, 10, 9, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c7_pass :
    ∀ e ∈ certRowsW_16_25_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 252), (16, 11, 1, 252), (16, 11, 2, 252), (16, 11, 3, 252), (16, 11, 4, 252),
   (16, 11, 5, 252), (16, 11, 6, 252), (16, 11, 7, 252), (16, 11, 8, 252), (16, 11, 9, 252),
   (16, 11, 10, 185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c8_pass :
    ∀ e ∈ certRowsW_16_25_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 189), (16, 12, 1, 189), (16, 12, 2, 189), (16, 12, 3, 189), (16, 12, 4, 189),
   (16, 12, 5, 189), (16, 12, 6, 189), (16, 12, 7, 189), (16, 12, 8, 189), (16, 12, 9, 189),
   (16, 12, 10, 189), (16, 12, 11, 124)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c9_pass :
    ∀ e ∈ certRowsW_16_25_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 126), (16, 13, 1, 126), (16, 13, 2, 126), (16, 13, 3, 126), (16, 13, 4, 126),
   (16, 13, 5, 126), (16, 13, 6, 126), (16, 13, 7, 126), (16, 13, 8, 126), (16, 13, 9, 126),
   (16, 13, 10, 126), (16, 13, 11, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c10_pass :
    ∀ e ∈ certRowsW_16_25_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 61)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c11_pass :
    ∀ e ∈ certRowsW_16_25_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 11, 32), (16, 14, 12, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_16_c12_pass :
    ∀ e ∈ certRowsW_16_25_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_16_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_16_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 523), (16, 3, 1, 523)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c0_pass :
    ∀ e ∈ certRowsW_16_13_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 533), (16, 4, 1, 533), (16, 4, 2, 533), (16, 4, 3, 395)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c1_pass :
    ∀ e ∈ certRowsW_16_13_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 525), (16, 5, 1, 525), (16, 5, 2, 525), (16, 5, 3, 525), (16, 5, 4, 405)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c2_pass :
    ∀ e ∈ certRowsW_16_13_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 501), (16, 6, 1, 501), (16, 6, 2, 501), (16, 6, 3, 501), (16, 6, 4, 501),
   (16, 6, 5, 397)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c3_pass :
    ∀ e ∈ certRowsW_16_13_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 466), (16, 7, 1, 466), (16, 7, 2, 466), (16, 7, 3, 466), (16, 7, 4, 466),
   (16, 7, 5, 466), (16, 7, 6, 373)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c4_pass :
    ∀ e ∈ certRowsW_16_13_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 421), (16, 8, 1, 421), (16, 8, 2, 421), (16, 8, 3, 421), (16, 8, 4, 421),
   (16, 8, 5, 421), (16, 8, 6, 421), (16, 8, 7, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c5_pass :
    ∀ e ∈ certRowsW_16_13_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 369), (16, 9, 1, 369), (16, 9, 2, 369), (16, 9, 3, 369), (16, 9, 4, 369),
   (16, 9, 5, 369), (16, 9, 6, 369), (16, 9, 7, 369), (16, 9, 8, 293)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c6_pass :
    ∀ e ∈ certRowsW_16_13_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 312), (16, 10, 1, 312), (16, 10, 2, 312), (16, 10, 3, 312), (16, 10, 4, 312),
   (16, 10, 5, 312), (16, 10, 6, 312), (16, 10, 7, 312), (16, 10, 8, 312), (16, 10, 9, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c7_pass :
    ∀ e ∈ certRowsW_16_13_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 251), (16, 11, 1, 251), (16, 11, 2, 251), (16, 11, 3, 251), (16, 11, 4, 251),
   (16, 11, 5, 251), (16, 11, 6, 251), (16, 11, 7, 251), (16, 11, 8, 251), (16, 11, 9, 251),
   (16, 11, 10, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c8_pass :
    ∀ e ∈ certRowsW_16_13_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 188), (16, 12, 1, 188), (16, 12, 2, 188), (16, 12, 3, 188), (16, 12, 4, 188),
   (16, 12, 5, 188), (16, 12, 6, 188), (16, 12, 7, 188), (16, 12, 8, 188), (16, 12, 9, 188),
   (16, 12, 10, 188), (16, 12, 11, 123)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c9_pass :
    ∀ e ∈ certRowsW_16_13_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 125), (16, 13, 1, 125), (16, 13, 2, 125), (16, 13, 3, 125), (16, 13, 4, 125),
   (16, 13, 5, 125), (16, 13, 6, 125), (16, 13, 7, 125), (16, 13, 8, 125), (16, 13, 9, 125),
   (16, 13, 10, 125), (16, 13, 11, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c10_pass :
    ∀ e ∈ certRowsW_16_13_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 60)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c11_pass :
    ∀ e ∈ certRowsW_16_13_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 12, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_8_c12_pass :
    ∀ e ∈ certRowsW_16_13_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_27_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 522), (16, 3, 1, 522)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c0_pass :
    ∀ e ∈ certRowsW_16_27_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 532), (16, 4, 1, 532), (16, 4, 2, 532), (16, 4, 3, 394)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c1_pass :
    ∀ e ∈ certRowsW_16_27_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 523), (16, 5, 1, 523), (16, 5, 2, 523), (16, 5, 3, 523), (16, 5, 4, 404)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c2_pass :
    ∀ e ∈ certRowsW_16_27_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 500), (16, 6, 1, 500), (16, 6, 2, 500), (16, 6, 3, 500), (16, 6, 4, 500),
   (16, 6, 5, 395)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c3_pass :
    ∀ e ∈ certRowsW_16_27_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 464), (16, 7, 1, 464), (16, 7, 2, 464), (16, 7, 3, 464), (16, 7, 4, 464),
   (16, 7, 5, 464), (16, 7, 6, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c4_pass :
    ∀ e ∈ certRowsW_16_27_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 420), (16, 8, 1, 420), (16, 8, 2, 420), (16, 8, 3, 420), (16, 8, 4, 420),
   (16, 8, 5, 420), (16, 8, 6, 420), (16, 8, 7, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c5_pass :
    ∀ e ∈ certRowsW_16_27_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 368), (16, 9, 1, 368), (16, 9, 2, 368), (16, 9, 3, 368), (16, 9, 4, 368),
   (16, 9, 5, 368), (16, 9, 6, 368), (16, 9, 7, 368), (16, 9, 8, 292)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c6_pass :
    ∀ e ∈ certRowsW_16_27_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 311), (16, 10, 1, 311), (16, 10, 2, 311), (16, 10, 3, 311), (16, 10, 4, 311),
   (16, 10, 5, 311), (16, 10, 6, 311), (16, 10, 7, 311), (16, 10, 8, 311), (16, 10, 9, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c7_pass :
    ∀ e ∈ certRowsW_16_27_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 250), (16, 11, 1, 250), (16, 11, 2, 250), (16, 11, 3, 250), (16, 11, 4, 250),
   (16, 11, 5, 250), (16, 11, 6, 250), (16, 11, 7, 250), (16, 11, 8, 250), (16, 11, 9, 250),
   (16, 11, 10, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c8_pass :
    ∀ e ∈ certRowsW_16_27_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 187), (16, 12, 1, 187), (16, 12, 2, 187), (16, 12, 3, 187), (16, 12, 4, 187),
   (16, 12, 5, 187), (16, 12, 6, 187), (16, 12, 7, 187), (16, 12, 8, 187), (16, 12, 9, 187),
   (16, 12, 10, 187), (16, 12, 11, 122)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c9_pass :
    ∀ e ∈ certRowsW_16_27_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 124), (16, 13, 1, 124), (16, 13, 2, 124), (16, 13, 3, 124), (16, 13, 4, 124),
   (16, 13, 5, 124), (16, 13, 6, 124), (16, 13, 7, 124), (16, 13, 8, 124), (16, 13, 9, 124),
   (16, 13, 10, 124), (16, 13, 11, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c10_pass :
    ∀ e ∈ certRowsW_16_27_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 59)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c11_pass :
    ∀ e ∈ certRowsW_16_27_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_27_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 38), (16, 14, 11, 31), (16, 14, 12, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_27_16_c12_pass :
    ∀ e ∈ certRowsW_16_27_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_27_16_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_16_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 520), (16, 3, 1, 520)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c0_pass :
    ∀ e ∈ certRowsW_16_7_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 531), (16, 4, 1, 531), (16, 4, 2, 531), (16, 4, 3, 392)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c1_pass :
    ∀ e ∈ certRowsW_16_7_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 522), (16, 5, 1, 522), (16, 5, 2, 522), (16, 5, 3, 522), (16, 5, 4, 403)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c2_pass :
    ∀ e ∈ certRowsW_16_7_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 498), (16, 6, 1, 498), (16, 6, 2, 498), (16, 6, 3, 498), (16, 6, 4, 498),
   (16, 6, 5, 394)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c3_pass :
    ∀ e ∈ certRowsW_16_7_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 463), (16, 7, 1, 463), (16, 7, 2, 463), (16, 7, 3, 463), (16, 7, 4, 463),
   (16, 7, 5, 463), (16, 7, 6, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c4_pass :
    ∀ e ∈ certRowsW_16_7_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 418), (16, 8, 1, 418), (16, 8, 2, 418), (16, 8, 3, 418), (16, 8, 4, 418),
   (16, 8, 5, 418), (16, 8, 6, 418), (16, 8, 7, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c5_pass :
    ∀ e ∈ certRowsW_16_7_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 367), (16, 9, 1, 367), (16, 9, 2, 367), (16, 9, 3, 367), (16, 9, 4, 367),
   (16, 9, 5, 367), (16, 9, 6, 367), (16, 9, 7, 367), (16, 9, 8, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c6_pass :
    ∀ e ∈ certRowsW_16_7_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 309), (16, 10, 1, 309), (16, 10, 2, 309), (16, 10, 3, 309), (16, 10, 4, 309),
   (16, 10, 5, 309), (16, 10, 6, 309), (16, 10, 7, 309), (16, 10, 8, 309), (16, 10, 9, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c7_pass :
    ∀ e ∈ certRowsW_16_7_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 248), (16, 11, 1, 248), (16, 11, 2, 248), (16, 11, 3, 248), (16, 11, 4, 248),
   (16, 11, 5, 248), (16, 11, 6, 248), (16, 11, 7, 248), (16, 11, 8, 248), (16, 11, 9, 248),
   (16, 11, 10, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c8_pass :
    ∀ e ∈ certRowsW_16_7_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 185), (16, 12, 1, 185), (16, 12, 2, 185), (16, 12, 3, 185), (16, 12, 4, 185),
   (16, 12, 5, 185), (16, 12, 6, 185), (16, 12, 7, 185), (16, 12, 8, 185), (16, 12, 9, 185),
   (16, 12, 10, 185), (16, 12, 11, 120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c9_pass :
    ∀ e ∈ certRowsW_16_7_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 123), (16, 13, 1, 123), (16, 13, 2, 123), (16, 13, 3, 123), (16, 13, 4, 123),
   (16, 13, 5, 123), (16, 13, 6, 123), (16, 13, 7, 123), (16, 13, 8, 123), (16, 13, 9, 123),
   (16, 13, 10, 123), (16, 13, 11, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c10_pass :
    ∀ e ∈ certRowsW_16_7_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 57)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c11_pass :
    ∀ e ∈ certRowsW_16_7_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 37), (16, 14, 11, 30), (16, 14, 12, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_7_4_c12_pass :
    ∀ e ∈ certRowsW_16_7_4_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_4_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_16_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 518), (16, 3, 1, 518)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c0_pass :
    ∀ e ∈ certRowsW_16_15_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 528), (16, 4, 1, 528), (16, 4, 2, 528), (16, 4, 3, 390)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c1_pass :
    ∀ e ∈ certRowsW_16_15_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 519), (16, 5, 1, 519), (16, 5, 2, 519), (16, 5, 3, 519), (16, 5, 4, 400)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c2_pass :
    ∀ e ∈ certRowsW_16_15_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 496), (16, 6, 1, 496), (16, 6, 2, 496), (16, 6, 3, 496), (16, 6, 4, 496),
   (16, 6, 5, 391)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c3_pass :
    ∀ e ∈ certRowsW_16_15_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 460), (16, 7, 1, 460), (16, 7, 2, 460), (16, 7, 3, 460), (16, 7, 4, 460),
   (16, 7, 5, 460), (16, 7, 6, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c4_pass :
    ∀ e ∈ certRowsW_16_15_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 416), (16, 8, 1, 416), (16, 8, 2, 416), (16, 8, 3, 416), (16, 8, 4, 416),
   (16, 8, 5, 416), (16, 8, 6, 416), (16, 8, 7, 332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c5_pass :
    ∀ e ∈ certRowsW_16_15_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 364), (16, 9, 1, 364), (16, 9, 2, 364), (16, 9, 3, 364), (16, 9, 4, 364),
   (16, 9, 5, 364), (16, 9, 6, 364), (16, 9, 7, 364), (16, 9, 8, 288)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c6_pass :
    ∀ e ∈ certRowsW_16_15_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 307), (16, 10, 1, 307), (16, 10, 2, 307), (16, 10, 3, 307), (16, 10, 4, 307),
   (16, 10, 5, 307), (16, 10, 6, 307), (16, 10, 7, 307), (16, 10, 8, 307), (16, 10, 9, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c7_pass :
    ∀ e ∈ certRowsW_16_15_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 246), (16, 11, 1, 246), (16, 11, 2, 246), (16, 11, 3, 246), (16, 11, 4, 246),
   (16, 11, 5, 246), (16, 11, 6, 246), (16, 11, 7, 246), (16, 11, 8, 246), (16, 11, 9, 246),
   (16, 11, 10, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c8_pass :
    ∀ e ∈ certRowsW_16_15_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 183), (16, 12, 1, 183), (16, 12, 2, 183), (16, 12, 3, 183), (16, 12, 4, 183),
   (16, 12, 5, 183), (16, 12, 6, 183), (16, 12, 7, 183), (16, 12, 8, 183), (16, 12, 9, 183),
   (16, 12, 10, 183), (16, 12, 11, 118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c9_pass :
    ∀ e ∈ certRowsW_16_15_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 122), (16, 13, 1, 122), (16, 13, 2, 122), (16, 13, 3, 122), (16, 13, 4, 122),
   (16, 13, 5, 122), (16, 13, 6, 122), (16, 13, 7, 122), (16, 13, 8, 122), (16, 13, 9, 122),
   (16, 13, 10, 122), (16, 13, 11, 99)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c10_pass :
    ∀ e ∈ certRowsW_16_15_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 55)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c11_pass :
    ∀ e ∈ certRowsW_16_15_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 35), (16, 14, 11, 28), (16, 14, 12, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_15_8_c12_pass :
    ∀ e ∈ certRowsW_16_15_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 515), (16, 3, 1, 515)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c0_pass :
    ∀ e ∈ certRowsW_16_2_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 525), (16, 4, 1, 525), (16, 4, 2, 525), (16, 4, 3, 387)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c1_pass :
    ∀ e ∈ certRowsW_16_2_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 517), (16, 5, 1, 517), (16, 5, 2, 517), (16, 5, 3, 517), (16, 5, 4, 397)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c2_pass :
    ∀ e ∈ certRowsW_16_2_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 493), (16, 6, 1, 493), (16, 6, 2, 493), (16, 6, 3, 493), (16, 6, 4, 493),
   (16, 6, 5, 389)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c3_pass :
    ∀ e ∈ certRowsW_16_2_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c3 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 458), (16, 7, 1, 458), (16, 7, 2, 458), (16, 7, 3, 458), (16, 7, 4, 458),
   (16, 7, 5, 458), (16, 7, 6, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c4_pass :
    ∀ e ∈ certRowsW_16_2_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c4 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 413), (16, 8, 1, 413), (16, 8, 2, 413), (16, 8, 3, 413), (16, 8, 4, 413),
   (16, 8, 5, 413), (16, 8, 6, 413), (16, 8, 7, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c5_pass :
    ∀ e ∈ certRowsW_16_2_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c5 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 361), (16, 9, 1, 361), (16, 9, 2, 361), (16, 9, 3, 361), (16, 9, 4, 361),
   (16, 9, 5, 361), (16, 9, 6, 361), (16, 9, 7, 361), (16, 9, 8, 285)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c6_pass :
    ∀ e ∈ certRowsW_16_2_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c6 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 304), (16, 10, 1, 304), (16, 10, 2, 304), (16, 10, 3, 304), (16, 10, 4, 304),
   (16, 10, 5, 304), (16, 10, 6, 304), (16, 10, 7, 304), (16, 10, 8, 304), (16, 10, 9, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c7_pass :
    ∀ e ∈ certRowsW_16_2_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c7 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 244), (16, 11, 1, 244), (16, 11, 2, 244), (16, 11, 3, 244), (16, 11, 4, 244),
   (16, 11, 5, 244), (16, 11, 6, 244), (16, 11, 7, 244), (16, 11, 8, 244), (16, 11, 9, 244),
   (16, 11, 10, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c8_pass :
    ∀ e ∈ certRowsW_16_2_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c8 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 181), (16, 12, 1, 181), (16, 12, 2, 181), (16, 12, 3, 181), (16, 12, 4, 181),
   (16, 12, 5, 181), (16, 12, 6, 181), (16, 12, 7, 181), (16, 12, 8, 181), (16, 12, 9, 181),
   (16, 12, 10, 181), (16, 12, 11, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c9_pass :
    ∀ e ∈ certRowsW_16_2_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c9 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 120), (16, 13, 1, 120), (16, 13, 2, 120), (16, 13, 3, 120), (16, 13, 4, 120),
   (16, 13, 5, 120), (16, 13, 6, 120), (16, 13, 7, 120), (16, 13, 8, 120), (16, 13, 9, 120),
   (16, 13, 10, 120), (16, 13, 11, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c10_pass :
    ∀ e ∈ certRowsW_16_2_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c10 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 53)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c11_pass :
    ∀ e ∈ certRowsW_16_2_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c11 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 34), (16, 14, 11, 27), (16, 14, 12, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_2_1_c12_pass :
    ∀ e ∈ certRowsW_16_2_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c12 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 513), (16, 3, 1, 513)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c0_pass :
    ∀ e ∈ certRowsW_16_17_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 523), (16, 4, 1, 523), (16, 4, 2, 523), (16, 4, 3, 385)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c1_pass :
    ∀ e ∈ certRowsW_16_17_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 514), (16, 5, 1, 514), (16, 5, 2, 514), (16, 5, 3, 514), (16, 5, 4, 395)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c2_pass :
    ∀ e ∈ certRowsW_16_17_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 490), (16, 6, 1, 490), (16, 6, 2, 490), (16, 6, 3, 490), (16, 6, 4, 490),
   (16, 6, 5, 386)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c3_pass :
    ∀ e ∈ certRowsW_16_17_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 455), (16, 7, 1, 455), (16, 7, 2, 455), (16, 7, 3, 455), (16, 7, 4, 455),
   (16, 7, 5, 455), (16, 7, 6, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c4_pass :
    ∀ e ∈ certRowsW_16_17_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 411), (16, 8, 1, 411), (16, 8, 2, 411), (16, 8, 3, 411), (16, 8, 4, 411),
   (16, 8, 5, 411), (16, 8, 6, 411), (16, 8, 7, 327)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c5_pass :
    ∀ e ∈ certRowsW_16_17_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 359), (16, 9, 1, 359), (16, 9, 2, 359), (16, 9, 3, 359), (16, 9, 4, 359),
   (16, 9, 5, 359), (16, 9, 6, 359), (16, 9, 7, 359), (16, 9, 8, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c6_pass :
    ∀ e ∈ certRowsW_16_17_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 302), (16, 10, 1, 302), (16, 10, 2, 302), (16, 10, 3, 302), (16, 10, 4, 302),
   (16, 10, 5, 302), (16, 10, 6, 302), (16, 10, 7, 302), (16, 10, 8, 302), (16, 10, 9, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c7_pass :
    ∀ e ∈ certRowsW_16_17_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 242), (16, 11, 1, 242), (16, 11, 2, 242), (16, 11, 3, 242), (16, 11, 4, 242),
   (16, 11, 5, 242), (16, 11, 6, 242), (16, 11, 7, 242), (16, 11, 8, 242), (16, 11, 9, 242),
   (16, 11, 10, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c8_pass :
    ∀ e ∈ certRowsW_16_17_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 180), (16, 12, 1, 180), (16, 12, 2, 180), (16, 12, 3, 180), (16, 12, 4, 180),
   (16, 12, 5, 180), (16, 12, 6, 180), (16, 12, 7, 180), (16, 12, 8, 180), (16, 12, 9, 180),
   (16, 12, 10, 180), (16, 12, 11, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c9_pass :
    ∀ e ∈ certRowsW_16_17_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 118), (16, 13, 1, 118), (16, 13, 2, 118), (16, 13, 3, 118), (16, 13, 4, 118),
   (16, 13, 5, 118), (16, 13, 6, 118), (16, 13, 7, 118), (16, 13, 8, 118), (16, 13, 9, 118),
   (16, 13, 10, 118), (16, 13, 11, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c10_pass :
    ∀ e ∈ certRowsW_16_17_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 52)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c11_pass :
    ∀ e ∈ certRowsW_16_17_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 9, 38), (16, 14, 10, 33), (16, 14, 11, 25), (16, 14, 12, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_17_8_c12_pass :
    ∀ e ∈ certRowsW_16_17_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 511), (16, 3, 1, 511)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c0_pass :
    ∀ e ∈ certRowsW_16_37_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 519), (16, 4, 1, 519), (16, 4, 2, 519), (16, 4, 3, 383)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c1_pass :
    ∀ e ∈ certRowsW_16_37_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 510), (16, 5, 1, 510), (16, 5, 2, 510), (16, 5, 3, 510), (16, 5, 4, 391)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c2_pass :
    ∀ e ∈ certRowsW_16_37_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 487), (16, 6, 1, 487), (16, 6, 2, 487), (16, 6, 3, 487), (16, 6, 4, 487),
   (16, 6, 5, 382)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c3_pass :
    ∀ e ∈ certRowsW_16_37_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 451), (16, 7, 1, 451), (16, 7, 2, 451), (16, 7, 3, 451), (16, 7, 4, 451),
   (16, 7, 5, 451), (16, 7, 6, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c4_pass :
    ∀ e ∈ certRowsW_16_37_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 407), (16, 8, 1, 407), (16, 8, 2, 407), (16, 8, 3, 407), (16, 8, 4, 407),
   (16, 8, 5, 407), (16, 8, 6, 407), (16, 8, 7, 323)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c5_pass :
    ∀ e ∈ certRowsW_16_37_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 356), (16, 9, 1, 356), (16, 9, 2, 356), (16, 9, 3, 356), (16, 9, 4, 356),
   (16, 9, 5, 356), (16, 9, 6, 356), (16, 9, 7, 356), (16, 9, 8, 279)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c6_pass :
    ∀ e ∈ certRowsW_16_37_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 299), (16, 10, 1, 299), (16, 10, 2, 299), (16, 10, 3, 299), (16, 10, 4, 299),
   (16, 10, 5, 299), (16, 10, 6, 299), (16, 10, 7, 299), (16, 10, 8, 299), (16, 10, 9, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c7_pass :
    ∀ e ∈ certRowsW_16_37_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 239), (16, 11, 1, 239), (16, 11, 2, 239), (16, 11, 3, 239), (16, 11, 4, 239),
   (16, 11, 5, 239), (16, 11, 6, 239), (16, 11, 7, 239), (16, 11, 8, 239), (16, 11, 9, 239),
   (16, 11, 10, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c8_pass :
    ∀ e ∈ certRowsW_16_37_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 177), (16, 12, 1, 177), (16, 12, 2, 177), (16, 12, 3, 177), (16, 12, 4, 177),
   (16, 12, 5, 177), (16, 12, 6, 177), (16, 12, 7, 177), (16, 12, 8, 177), (16, 12, 9, 177),
   (16, 12, 10, 177), (16, 12, 11, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c9_pass :
    ∀ e ∈ certRowsW_16_37_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 116), (16, 13, 1, 116), (16, 13, 2, 116), (16, 13, 3, 116), (16, 13, 4, 116),
   (16, 13, 5, 116), (16, 13, 6, 116), (16, 13, 7, 116), (16, 13, 8, 116), (16, 13, 9, 116),
   (16, 13, 10, 116), (16, 13, 11, 94)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c10_pass :
    ∀ e ∈ certRowsW_16_37_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 49)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c11_pass :
    ∀ e ∈ certRowsW_16_37_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_37_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 9, 36), (16, 14, 10, 31), (16, 14, 11, 24), (16, 14, 12, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_37_16_c12_pass :
    ∀ e ∈ certRowsW_16_37_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_37_16_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 510), (16, 3, 1, 510)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c0_pass :
    ∀ e ∈ certRowsW_16_41_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c0 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 515), (16, 4, 1, 515), (16, 4, 2, 515), (16, 4, 3, 382)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c1_pass :
    ∀ e ∈ certRowsW_16_41_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c1 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 506), (16, 5, 1, 506), (16, 5, 2, 506), (16, 5, 3, 506), (16, 5, 4, 387)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c2_pass :
    ∀ e ∈ certRowsW_16_41_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c2 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 482), (16, 6, 1, 482), (16, 6, 2, 482), (16, 6, 3, 482), (16, 6, 4, 482),
   (16, 6, 5, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c3_pass :
    ∀ e ∈ certRowsW_16_41_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c3 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 447), (16, 7, 1, 447), (16, 7, 2, 447), (16, 7, 3, 447), (16, 7, 4, 447),
   (16, 7, 5, 447), (16, 7, 6, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c4_pass :
    ∀ e ∈ certRowsW_16_41_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c4 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 403), (16, 8, 1, 403), (16, 8, 2, 403), (16, 8, 3, 403), (16, 8, 4, 403),
   (16, 8, 5, 403), (16, 8, 6, 403), (16, 8, 7, 319)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c5_pass :
    ∀ e ∈ certRowsW_16_41_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c5 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 352), (16, 9, 1, 352), (16, 9, 2, 352), (16, 9, 3, 352), (16, 9, 4, 352),
   (16, 9, 5, 352), (16, 9, 6, 352), (16, 9, 7, 352), (16, 9, 8, 275)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c6_pass :
    ∀ e ∈ certRowsW_16_41_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c6 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 295), (16, 10, 1, 295), (16, 10, 2, 295), (16, 10, 3, 295), (16, 10, 4, 295),
   (16, 10, 5, 295), (16, 10, 6, 295), (16, 10, 7, 295), (16, 10, 8, 295), (16, 10, 9, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c7_pass :
    ∀ e ∈ certRowsW_16_41_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c7 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 236), (16, 11, 1, 236), (16, 11, 2, 236), (16, 11, 3, 236), (16, 11, 4, 236),
   (16, 11, 5, 236), (16, 11, 6, 236), (16, 11, 7, 236), (16, 11, 8, 236), (16, 11, 9, 236),
   (16, 11, 10, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c8_pass :
    ∀ e ∈ certRowsW_16_41_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c8 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 174), (16, 12, 1, 174), (16, 12, 2, 174), (16, 12, 3, 174), (16, 12, 4, 174),
   (16, 12, 5, 174), (16, 12, 6, 174), (16, 12, 7, 174), (16, 12, 8, 174), (16, 12, 9, 174),
   (16, 12, 10, 174), (16, 12, 11, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c9_pass :
    ∀ e ∈ certRowsW_16_41_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c9 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 114), (16, 13, 1, 114), (16, 13, 2, 114), (16, 13, 3, 114), (16, 13, 4, 114),
   (16, 13, 5, 114), (16, 13, 6, 114), (16, 13, 7, 114), (16, 13, 8, 114), (16, 13, 9, 114),
   (16, 13, 10, 114), (16, 13, 11, 91)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c10_pass :
    ∀ e ∈ certRowsW_16_41_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c10 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c11_pass :
    ∀ e ∈ certRowsW_16_41_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c11 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_41_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 8, 38), (16, 14, 9, 34), (16, 14, 10, 29), (16, 14, 11, 22), (16, 14, 12, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_41_16_c12_pass :
    ∀ e ∈ certRowsW_16_41_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_41_16_c12 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 511), (16, 4, 1, 511), (16, 4, 2, 511)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c0_pass :
    ∀ e ∈ certRowsW_16_45_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 502), (16, 5, 1, 502), (16, 5, 2, 502), (16, 5, 3, 502), (16, 5, 4, 383)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c1_pass :
    ∀ e ∈ certRowsW_16_45_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 478), (16, 6, 1, 478), (16, 6, 2, 478), (16, 6, 3, 478), (16, 6, 4, 478),
   (16, 6, 5, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c2_pass :
    ∀ e ∈ certRowsW_16_45_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 443), (16, 7, 1, 443), (16, 7, 2, 443), (16, 7, 3, 443), (16, 7, 4, 443),
   (16, 7, 5, 443), (16, 7, 6, 350)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c3_pass :
    ∀ e ∈ certRowsW_16_45_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 399), (16, 8, 1, 399), (16, 8, 2, 399), (16, 8, 3, 399), (16, 8, 4, 399),
   (16, 8, 5, 399), (16, 8, 6, 399), (16, 8, 7, 315)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c4_pass :
    ∀ e ∈ certRowsW_16_45_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 348), (16, 9, 1, 348), (16, 9, 2, 348), (16, 9, 3, 348), (16, 9, 4, 348),
   (16, 9, 5, 348), (16, 9, 6, 348), (16, 9, 7, 348), (16, 9, 8, 271)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c5_pass :
    ∀ e ∈ certRowsW_16_45_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 292), (16, 10, 1, 292), (16, 10, 2, 292), (16, 10, 3, 292), (16, 10, 4, 292),
   (16, 10, 5, 292), (16, 10, 6, 292), (16, 10, 7, 292), (16, 10, 8, 292), (16, 10, 9, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c6_pass :
    ∀ e ∈ certRowsW_16_45_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 10, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c7_pass :
    ∀ e ∈ certRowsW_16_45_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 172), (16, 12, 1, 172), (16, 12, 2, 172), (16, 12, 3, 172), (16, 12, 4, 172),
   (16, 12, 5, 172), (16, 12, 6, 172), (16, 12, 7, 172), (16, 12, 8, 172), (16, 12, 9, 172),
   (16, 12, 10, 172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c8_pass :
    ∀ e ∈ certRowsW_16_45_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 112), (16, 13, 1, 112), (16, 13, 2, 112), (16, 13, 3, 112), (16, 13, 4, 112),
   (16, 13, 5, 112), (16, 13, 6, 112), (16, 13, 7, 112), (16, 13, 8, 112), (16, 13, 9, 112),
   (16, 13, 10, 112), (16, 13, 11, 89)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c9_pass :
    ∀ e ∈ certRowsW_16_45_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 44)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c10_pass :
    ∀ e ∈ certRowsW_16_45_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c10 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_45_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 8, 36), (16, 14, 11, 20), (16, 14, 12, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_45_16_c11_pass :
    ∀ e ∈ certRowsW_16_45_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_45_16_c11 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_16_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 510), (16, 4, 1, 510), (16, 4, 2, 510)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c0_pass :
    ∀ e ∈ certRowsW_16_23_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 501), (16, 5, 1, 501), (16, 5, 2, 501), (16, 5, 3, 501), (16, 5, 4, 382)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c1_pass :
    ∀ e ∈ certRowsW_16_23_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 477), (16, 6, 1, 477), (16, 6, 2, 477), (16, 6, 3, 477), (16, 6, 4, 477),
   (16, 6, 5, 373)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c2_pass :
    ∀ e ∈ certRowsW_16_23_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 442), (16, 7, 1, 442), (16, 7, 2, 442), (16, 7, 3, 442), (16, 7, 4, 442),
   (16, 7, 5, 442), (16, 7, 6, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c3_pass :
    ∀ e ∈ certRowsW_16_23_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 398), (16, 8, 1, 398), (16, 8, 2, 398), (16, 8, 3, 398), (16, 8, 4, 398),
   (16, 8, 5, 398), (16, 8, 6, 398), (16, 8, 7, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c4_pass :
    ∀ e ∈ certRowsW_16_23_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 347), (16, 9, 1, 347), (16, 9, 2, 347), (16, 9, 3, 347), (16, 9, 4, 347),
   (16, 9, 5, 347), (16, 9, 6, 347), (16, 9, 7, 347), (16, 9, 8, 270)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c5_pass :
    ∀ e ∈ certRowsW_16_23_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 291), (16, 10, 1, 291), (16, 10, 2, 291), (16, 10, 3, 291), (16, 10, 4, 291),
   (16, 10, 5, 291), (16, 10, 6, 291), (16, 10, 7, 291), (16, 10, 8, 291), (16, 10, 9, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c6_pass :
    ∀ e ∈ certRowsW_16_23_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 232), (16, 11, 1, 232), (16, 11, 2, 232), (16, 11, 3, 232), (16, 11, 4, 232),
   (16, 11, 5, 232), (16, 11, 6, 232), (16, 11, 7, 232), (16, 11, 8, 232), (16, 11, 9, 232),
   (16, 11, 10, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c7_pass :
    ∀ e ∈ certRowsW_16_23_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 171), (16, 12, 1, 171), (16, 12, 2, 171), (16, 12, 3, 171), (16, 12, 4, 171),
   (16, 12, 5, 171), (16, 12, 6, 171), (16, 12, 7, 171), (16, 12, 8, 171), (16, 12, 9, 171),
   (16, 12, 10, 171), (16, 12, 11, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c8_pass :
    ∀ e ∈ certRowsW_16_23_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c9_pass :
    ∀ e ∈ certRowsW_16_23_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_23_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 9, 32), (16, 14, 10, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_23_8_c10_pass :
    ∀ e ∈ certRowsW_16_23_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_23_8_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_16_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 500), (16, 5, 1, 500), (16, 5, 2, 500), (16, 5, 3, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c0_pass :
    ∀ e ∈ certRowsW_16_47_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 476), (16, 6, 1, 476), (16, 6, 2, 476), (16, 6, 3, 476), (16, 6, 4, 476),
   (16, 6, 5, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c1_pass :
    ∀ e ∈ certRowsW_16_47_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 441), (16, 7, 1, 441), (16, 7, 2, 441), (16, 7, 3, 441), (16, 7, 4, 441),
   (16, 7, 5, 441), (16, 7, 6, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c2_pass :
    ∀ e ∈ certRowsW_16_47_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 397), (16, 8, 1, 397), (16, 8, 2, 397), (16, 8, 3, 397), (16, 8, 4, 397),
   (16, 8, 5, 397), (16, 8, 6, 397), (16, 8, 7, 313)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c3_pass :
    ∀ e ∈ certRowsW_16_47_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 346), (16, 9, 1, 346), (16, 9, 2, 346), (16, 9, 3, 346), (16, 9, 4, 346),
   (16, 9, 5, 346), (16, 9, 6, 346), (16, 9, 7, 346), (16, 9, 8, 269)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c4_pass :
    ∀ e ∈ certRowsW_16_47_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 9, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c5_pass :
    ∀ e ∈ certRowsW_16_47_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 231), (16, 11, 1, 231), (16, 11, 2, 231), (16, 11, 3, 231), (16, 11, 4, 231),
   (16, 11, 5, 231), (16, 11, 6, 231), (16, 11, 7, 231), (16, 11, 8, 231), (16, 11, 9, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c6_pass :
    ∀ e ∈ certRowsW_16_47_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 11, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c7_pass :
    ∀ e ∈ certRowsW_16_47_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c7 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 111), (16, 13, 1, 111), (16, 13, 2, 111), (16, 13, 3, 111), (16, 13, 4, 111),
   (16, 13, 5, 111), (16, 13, 6, 111), (16, 13, 7, 111), (16, 13, 8, 111), (16, 13, 9, 111),
   (16, 13, 10, 111), (16, 13, 11, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c8_pass :
    ∀ e ∈ certRowsW_16_47_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c8 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_47_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 12, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_47_16_c9_pass :
    ∀ e ∈ certRowsW_16_47_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_47_16_c9 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_16_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 509), (16, 4, 1, 509), (16, 4, 2, 509)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c0_pass :
    ∀ e ∈ certRowsW_16_3_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 499), (16, 5, 1, 499), (16, 5, 2, 499), (16, 5, 3, 499), (16, 5, 4, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c1_pass :
    ∀ e ∈ certRowsW_16_3_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 475), (16, 6, 1, 475), (16, 6, 2, 475), (16, 6, 3, 475), (16, 6, 4, 475),
   (16, 6, 5, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c2_pass :
    ∀ e ∈ certRowsW_16_3_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 440), (16, 7, 1, 440), (16, 7, 2, 440), (16, 7, 3, 440), (16, 7, 4, 440),
   (16, 7, 5, 440), (16, 7, 6, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c3_pass :
    ∀ e ∈ certRowsW_16_3_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 396), (16, 8, 1, 396), (16, 8, 2, 396), (16, 8, 3, 396), (16, 8, 4, 396),
   (16, 8, 5, 396), (16, 8, 6, 396), (16, 8, 7, 312)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c4_pass :
    ∀ e ∈ certRowsW_16_3_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 8, 268)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c5_pass :
    ∀ e ∈ certRowsW_16_3_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 290), (16, 10, 1, 290), (16, 10, 2, 290), (16, 10, 3, 290), (16, 10, 4, 290),
   (16, 10, 5, 290), (16, 10, 6, 290), (16, 10, 7, 290), (16, 10, 8, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c6_pass :
    ∀ e ∈ certRowsW_16_3_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 10, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c7_pass :
    ∀ e ∈ certRowsW_16_3_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 170), (16, 12, 1, 170), (16, 12, 2, 170), (16, 12, 3, 170), (16, 12, 4, 170),
   (16, 12, 5, 170), (16, 12, 6, 170), (16, 12, 7, 170), (16, 12, 8, 170), (16, 12, 9, 170),
   (16, 12, 10, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c8_pass :
    ∀ e ∈ certRowsW_16_3_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c9_pass :
    ∀ e ∈ certRowsW_16_3_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 7, 38), (16, 14, 8, 35), (16, 14, 11, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_3_1_c10_pass :
    ∀ e ∈ certRowsW_16_3_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 498), (16, 5, 1, 498), (16, 5, 2, 498), (16, 5, 3, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c0_pass :
    ∀ e ∈ certRowsW_16_49_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 474), (16, 6, 1, 474), (16, 6, 2, 474), (16, 6, 3, 474), (16, 6, 4, 474),
   (16, 6, 5, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c1_pass :
    ∀ e ∈ certRowsW_16_49_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 439), (16, 7, 1, 439), (16, 7, 2, 439), (16, 7, 3, 439), (16, 7, 4, 439),
   (16, 7, 5, 439), (16, 7, 6, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c2_pass :
    ∀ e ∈ certRowsW_16_49_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 7, 311)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c3_pass :
    ∀ e ∈ certRowsW_16_49_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 345), (16, 9, 1, 345), (16, 9, 2, 345), (16, 9, 3, 345), (16, 9, 4, 345),
   (16, 9, 5, 345), (16, 9, 6, 345), (16, 9, 7, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c4_pass :
    ∀ e ∈ certRowsW_16_49_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 289), (16, 10, 1, 289), (16, 10, 2, 289), (16, 10, 3, 289), (16, 10, 4, 289),
   (16, 10, 5, 289), (16, 10, 6, 289), (16, 10, 7, 289), (16, 10, 8, 289), (16, 10, 9, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c5_pass :
    ∀ e ∈ certRowsW_16_49_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 230), (16, 11, 1, 230), (16, 11, 2, 230), (16, 11, 3, 230), (16, 11, 4, 230),
   (16, 11, 5, 230), (16, 11, 6, 230), (16, 11, 7, 230), (16, 11, 8, 230), (16, 11, 9, 230),
   (16, 11, 10, 161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c6_pass :
    ∀ e ∈ certRowsW_16_49_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 11, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c7_pass :
    ∀ e ∈ certRowsW_16_49_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 11, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c8_pass :
    ∀ e ∈ certRowsW_16_49_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 9, 31), (16, 14, 10, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_49_16_c9_pass :
    ∀ e ∈ certRowsW_16_49_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_16_25_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 508), (16, 4, 1, 508), (16, 4, 2, 508)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c0_pass :
    ∀ e ∈ certRowsW_16_25_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 497), (16, 5, 1, 497), (16, 5, 2, 497), (16, 5, 3, 497), (16, 5, 4, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c1_pass :
    ∀ e ∈ certRowsW_16_25_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 473), (16, 6, 1, 473), (16, 6, 2, 473), (16, 6, 3, 473), (16, 6, 4, 473),
   (16, 6, 5, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c2_pass :
    ∀ e ∈ certRowsW_16_25_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 438), (16, 7, 1, 438), (16, 7, 2, 438), (16, 7, 3, 438), (16, 7, 4, 438),
   (16, 7, 5, 438), (16, 7, 6, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c3_pass :
    ∀ e ∈ certRowsW_16_25_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 395), (16, 8, 1, 395), (16, 8, 2, 395), (16, 8, 3, 395), (16, 8, 4, 395),
   (16, 8, 5, 395), (16, 8, 6, 395), (16, 8, 7, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c4_pass :
    ∀ e ∈ certRowsW_16_25_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 344), (16, 9, 1, 344), (16, 9, 2, 344), (16, 9, 3, 344), (16, 9, 4, 344),
   (16, 9, 5, 344), (16, 9, 6, 344), (16, 9, 7, 344), (16, 9, 8, 267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c5_pass :
    ∀ e ∈ certRowsW_16_25_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 288), (16, 10, 1, 288), (16, 10, 2, 288), (16, 10, 3, 288), (16, 10, 4, 288),
   (16, 10, 5, 288), (16, 10, 6, 288), (16, 10, 7, 288), (16, 10, 8, 288), (16, 10, 9, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c6_pass :
    ∀ e ∈ certRowsW_16_25_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 229), (16, 11, 1, 229), (16, 11, 2, 229), (16, 11, 3, 229), (16, 11, 4, 229),
   (16, 11, 5, 229), (16, 11, 6, 229), (16, 11, 7, 229), (16, 11, 8, 229), (16, 11, 9, 229),
   (16, 11, 10, 160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c7_pass :
    ∀ e ∈ certRowsW_16_25_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 169), (16, 12, 1, 169), (16, 12, 2, 169), (16, 12, 3, 169), (16, 12, 4, 169),
   (16, 12, 5, 169), (16, 12, 6, 169), (16, 12, 7, 169), (16, 12, 8, 169), (16, 12, 9, 169),
   (16, 12, 10, 169), (16, 12, 11, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c8_pass :
    ∀ e ∈ certRowsW_16_25_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 110), (16, 13, 1, 110), (16, 13, 2, 110), (16, 13, 3, 110), (16, 13, 4, 110),
   (16, 13, 5, 110), (16, 13, 6, 110), (16, 13, 7, 110), (16, 13, 8, 110), (16, 13, 9, 110),
   (16, 13, 10, 110), (16, 13, 11, 86)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c9_pass :
    ∀ e ∈ certRowsW_16_25_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c10_pass :
    ∀ e ∈ certRowsW_16_25_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_25_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 7, 37), (16, 14, 8, 34), (16, 14, 11, 18), (16, 14, 12, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_25_8_c11_pass :
    ∀ e ∈ certRowsW_16_25_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_25_8_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 507), (16, 4, 1, 507), (16, 4, 2, 507)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c0_pass :
    ∀ e ∈ certRowsW_16_13_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 495), (16, 5, 1, 495), (16, 5, 2, 495), (16, 5, 3, 495), (16, 5, 4, 379)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c1_pass :
    ∀ e ∈ certRowsW_16_13_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 472), (16, 6, 1, 472), (16, 6, 2, 472), (16, 6, 3, 472), (16, 6, 4, 472),
   (16, 6, 5, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c2_pass :
    ∀ e ∈ certRowsW_16_13_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 437), (16, 7, 1, 437), (16, 7, 2, 437), (16, 7, 3, 437), (16, 7, 4, 437),
   (16, 7, 5, 437), (16, 7, 6, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c3_pass :
    ∀ e ∈ certRowsW_16_13_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 393), (16, 8, 1, 393), (16, 8, 2, 393), (16, 8, 3, 393), (16, 8, 4, 393),
   (16, 8, 5, 393), (16, 8, 6, 393), (16, 8, 7, 309)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c4_pass :
    ∀ e ∈ certRowsW_16_13_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 342), (16, 9, 1, 342), (16, 9, 2, 342), (16, 9, 3, 342), (16, 9, 4, 342),
   (16, 9, 5, 342), (16, 9, 6, 342), (16, 9, 7, 342), (16, 9, 8, 265)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c5_pass :
    ∀ e ∈ certRowsW_16_13_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 287), (16, 10, 1, 287), (16, 10, 2, 287), (16, 10, 3, 287), (16, 10, 4, 287),
   (16, 10, 5, 287), (16, 10, 6, 287), (16, 10, 7, 287), (16, 10, 8, 287), (16, 10, 9, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c6_pass :
    ∀ e ∈ certRowsW_16_13_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 228), (16, 11, 1, 228), (16, 11, 2, 228), (16, 11, 3, 228), (16, 11, 4, 228),
   (16, 11, 5, 228), (16, 11, 6, 228), (16, 11, 7, 228), (16, 11, 8, 228), (16, 11, 9, 228),
   (16, 11, 10, 159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c7_pass :
    ∀ e ∈ certRowsW_16_13_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 168), (16, 12, 1, 168), (16, 12, 2, 168), (16, 12, 3, 168), (16, 12, 4, 168),
   (16, 12, 5, 168), (16, 12, 6, 168), (16, 12, 7, 168), (16, 12, 8, 168), (16, 12, 9, 168),
   (16, 12, 10, 168), (16, 12, 11, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c8_pass :
    ∀ e ∈ certRowsW_16_13_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 109), (16, 13, 1, 109), (16, 13, 2, 109), (16, 13, 3, 109), (16, 13, 4, 109),
   (16, 13, 5, 109), (16, 13, 6, 109), (16, 13, 7, 109), (16, 13, 8, 109), (16, 13, 9, 109),
   (16, 13, 10, 109), (16, 13, 11, 85)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c9_pass :
    ∀ e ∈ certRowsW_16_13_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c10_pass :
    ∀ e ∈ certRowsW_16_13_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 6, 38), (16, 14, 7, 36), (16, 14, 8, 33), (16, 14, 9, 30), (16, 14, 10, 25),
   (16, 14, 11, 17), (16, 14, 12, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_13_4_c11_pass :
    ∀ e ∈ certRowsW_16_13_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_29_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 490), (16, 5, 1, 490), (16, 5, 2, 490), (16, 5, 3, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c0_pass :
    ∀ e ∈ certRowsW_16_29_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 467), (16, 6, 1, 467), (16, 6, 2, 467), (16, 6, 3, 467), (16, 6, 4, 467),
   (16, 6, 5, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c1_pass :
    ∀ e ∈ certRowsW_16_29_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 432), (16, 7, 1, 432), (16, 7, 2, 432), (16, 7, 3, 432), (16, 7, 4, 432),
   (16, 7, 5, 432), (16, 7, 6, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c2_pass :
    ∀ e ∈ certRowsW_16_29_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 388), (16, 8, 1, 388), (16, 8, 2, 388), (16, 8, 3, 388), (16, 8, 4, 388),
   (16, 8, 5, 388), (16, 8, 6, 388), (16, 8, 7, 304)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c3_pass :
    ∀ e ∈ certRowsW_16_29_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 338), (16, 9, 1, 338), (16, 9, 2, 338), (16, 9, 3, 338), (16, 9, 4, 338),
   (16, 9, 5, 338), (16, 9, 6, 338), (16, 9, 7, 338), (16, 9, 8, 260)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c4_pass :
    ∀ e ∈ certRowsW_16_29_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 283), (16, 10, 1, 283), (16, 10, 2, 283), (16, 10, 3, 283), (16, 10, 4, 283),
   (16, 10, 5, 283), (16, 10, 6, 283), (16, 10, 7, 283), (16, 10, 8, 283), (16, 10, 9, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c5_pass :
    ∀ e ∈ certRowsW_16_29_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 224), (16, 11, 1, 224), (16, 11, 2, 224), (16, 11, 3, 224), (16, 11, 4, 224),
   (16, 11, 5, 224), (16, 11, 6, 224), (16, 11, 7, 224), (16, 11, 8, 224), (16, 11, 9, 224),
   (16, 11, 10, 155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c6_pass :
    ∀ e ∈ certRowsW_16_29_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 165), (16, 12, 1, 165), (16, 12, 2, 165), (16, 12, 3, 165), (16, 12, 4, 165),
   (16, 12, 5, 165), (16, 12, 6, 165), (16, 12, 7, 165), (16, 12, 8, 165), (16, 12, 9, 165),
   (16, 12, 10, 165), (16, 12, 11, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c7_pass :
    ∀ e ∈ certRowsW_16_29_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 107), (16, 13, 1, 107), (16, 13, 2, 107), (16, 13, 3, 107), (16, 13, 4, 107),
   (16, 13, 5, 107), (16, 13, 6, 107), (16, 13, 7, 107), (16, 13, 8, 107), (16, 13, 9, 107),
   (16, 13, 10, 107), (16, 13, 11, 83)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c8_pass :
    ∀ e ∈ certRowsW_16_29_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 37)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c9_pass :
    ∀ e ∈ certRowsW_16_29_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_29_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 5, 38), (16, 14, 6, 37), (16, 14, 7, 35), (16, 14, 8, 32), (16, 14, 9, 28),
   (16, 14, 10, 23), (16, 14, 11, 15), (16, 14, 12, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_29_8_c10_pass :
    ∀ e ∈ certRowsW_16_29_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_29_8_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_16_65_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 461), (16, 6, 1, 461), (16, 6, 2, 461), (16, 6, 3, 461), (16, 6, 4, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c0_pass :
    ∀ e ∈ certRowsW_16_65_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c0 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 427), (16, 7, 1, 427), (16, 7, 2, 427), (16, 7, 3, 427), (16, 7, 4, 427),
   (16, 7, 5, 427), (16, 7, 6, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c1_pass :
    ∀ e ∈ certRowsW_16_65_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c1 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 384), (16, 8, 1, 384), (16, 8, 2, 384), (16, 8, 3, 384), (16, 8, 4, 384),
   (16, 8, 5, 384), (16, 8, 6, 384), (16, 8, 7, 299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c2_pass :
    ∀ e ∈ certRowsW_16_65_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c2 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 334), (16, 9, 1, 334), (16, 9, 2, 334), (16, 9, 3, 334), (16, 9, 4, 334),
   (16, 9, 5, 334), (16, 9, 6, 334), (16, 9, 7, 334), (16, 9, 8, 256)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c3_pass :
    ∀ e ∈ certRowsW_16_65_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c3 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 279), (16, 10, 1, 279), (16, 10, 2, 279), (16, 10, 3, 279), (16, 10, 4, 279),
   (16, 10, 5, 279), (16, 10, 6, 279), (16, 10, 7, 279), (16, 10, 8, 279), (16, 10, 9, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c4_pass :
    ∀ e ∈ certRowsW_16_65_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c4 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 221), (16, 11, 1, 221), (16, 11, 2, 221), (16, 11, 3, 221), (16, 11, 4, 221),
   (16, 11, 5, 221), (16, 11, 6, 221), (16, 11, 7, 221), (16, 11, 8, 221), (16, 11, 9, 221),
   (16, 11, 10, 151)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c5_pass :
    ∀ e ∈ certRowsW_16_65_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c5 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 162), (16, 12, 1, 162), (16, 12, 2, 162), (16, 12, 3, 162), (16, 12, 4, 162),
   (16, 12, 5, 162), (16, 12, 6, 162), (16, 12, 7, 162), (16, 12, 8, 162), (16, 12, 9, 162),
   (16, 12, 10, 162), (16, 12, 11, 93)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c6_pass :
    ∀ e ∈ certRowsW_16_65_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c6 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 104), (16, 13, 1, 104), (16, 13, 2, 104), (16, 13, 3, 104), (16, 13, 4, 104),
   (16, 13, 5, 104), (16, 13, 6, 104), (16, 13, 7, 104), (16, 13, 8, 104), (16, 13, 9, 104),
   (16, 13, 10, 104), (16, 13, 11, 80)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c7_pass :
    ∀ e ∈ certRowsW_16_65_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c7 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c8_pass :
    ∀ e ∈ certRowsW_16_65_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c8 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_65_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 4, 38), (16, 14, 5, 37), (16, 14, 6, 35), (16, 14, 7, 33), (16, 14, 8, 30),
   (16, 14, 9, 26), (16, 14, 10, 21), (16, 14, 11, 13), (16, 14, 12, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_65_16_c9_pass :
    ∀ e ∈ certRowsW_16_65_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_65_16_c9 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_16_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 457), (16, 6, 1, 457), (16, 6, 2, 457), (16, 6, 3, 457), (16, 6, 4, 457)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c0_pass :
    ∀ e ∈ certRowsW_16_9_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 422), (16, 7, 1, 422), (16, 7, 2, 422), (16, 7, 3, 422), (16, 7, 4, 422),
   (16, 7, 5, 422), (16, 7, 6, 329)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c1_pass :
    ∀ e ∈ certRowsW_16_9_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 379), (16, 8, 1, 379), (16, 8, 2, 379), (16, 8, 3, 379), (16, 8, 4, 379),
   (16, 8, 5, 379), (16, 8, 6, 379), (16, 8, 7, 294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c2_pass :
    ∀ e ∈ certRowsW_16_9_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 330), (16, 9, 1, 330), (16, 9, 2, 330), (16, 9, 3, 330), (16, 9, 4, 330),
   (16, 9, 5, 330), (16, 9, 6, 330), (16, 9, 7, 330), (16, 9, 8, 251)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c3_pass :
    ∀ e ∈ certRowsW_16_9_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 275), (16, 10, 1, 275), (16, 10, 2, 275), (16, 10, 3, 275), (16, 10, 4, 275),
   (16, 10, 5, 275), (16, 10, 6, 275), (16, 10, 7, 275), (16, 10, 8, 275), (16, 10, 9, 202)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c4_pass :
    ∀ e ∈ certRowsW_16_9_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 218), (16, 11, 1, 218), (16, 11, 2, 218), (16, 11, 3, 218), (16, 11, 4, 218),
   (16, 11, 5, 218), (16, 11, 6, 218), (16, 11, 7, 218), (16, 11, 8, 218), (16, 11, 9, 218),
   (16, 11, 10, 147)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c5_pass :
    ∀ e ∈ certRowsW_16_9_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 159), (16, 12, 1, 159), (16, 12, 2, 159), (16, 12, 3, 159), (16, 12, 4, 159),
   (16, 12, 5, 159), (16, 12, 6, 159), (16, 12, 7, 159), (16, 12, 8, 159), (16, 12, 9, 159),
   (16, 12, 10, 159), (16, 12, 11, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c6_pass :
    ∀ e ∈ certRowsW_16_9_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 102), (16, 13, 1, 102), (16, 13, 2, 102), (16, 13, 3, 102), (16, 13, 4, 102),
   (16, 13, 5, 102), (16, 13, 6, 102), (16, 13, 7, 102), (16, 13, 8, 102), (16, 13, 9, 102),
   (16, 13, 10, 102), (16, 13, 11, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c7_pass :
    ∀ e ∈ certRowsW_16_9_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c8_pass :
    ∀ e ∈ certRowsW_16_9_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_9_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 3, 38), (16, 14, 4, 37), (16, 14, 5, 35), (16, 14, 6, 34), (16, 14, 7, 31),
   (16, 14, 8, 29), (16, 14, 9, 25), (16, 14, 10, 20), (16, 14, 11, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_9_2_c9_pass :
    ∀ e ∈ certRowsW_16_9_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_81_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 418), (16, 7, 1, 418), (16, 7, 2, 418), (16, 7, 3, 418), (16, 7, 4, 418),
   (16, 7, 5, 418)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c0_pass :
    ∀ e ∈ certRowsW_16_81_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c0 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_81_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 375), (16, 8, 1, 375), (16, 8, 2, 375), (16, 8, 3, 375), (16, 8, 4, 375),
   (16, 8, 5, 375), (16, 8, 6, 375), (16, 8, 7, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c1_pass :
    ∀ e ∈ certRowsW_16_81_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c1 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_81_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 326), (16, 9, 1, 326), (16, 9, 2, 326), (16, 9, 3, 326), (16, 9, 4, 326),
   (16, 9, 5, 326), (16, 9, 6, 326), (16, 9, 7, 326), (16, 9, 8, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c2_pass :
    ∀ e ∈ certRowsW_16_81_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c2 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_81_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 272), (16, 10, 1, 272), (16, 10, 2, 272), (16, 10, 3, 272), (16, 10, 4, 272),
   (16, 10, 5, 272), (16, 10, 6, 272), (16, 10, 7, 272), (16, 10, 8, 272), (16, 10, 9, 198)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c3_pass :
    ∀ e ∈ certRowsW_16_81_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c3 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_81_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 215), (16, 11, 1, 215), (16, 11, 2, 215), (16, 11, 3, 215), (16, 11, 4, 215),
   (16, 11, 5, 215), (16, 11, 6, 215), (16, 11, 7, 215), (16, 11, 8, 215), (16, 11, 9, 215),
   (16, 11, 10, 144)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c4_pass :
    ∀ e ∈ certRowsW_16_81_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c4 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_81_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 157), (16, 12, 1, 157), (16, 12, 2, 157), (16, 12, 3, 157), (16, 12, 4, 157),
   (16, 12, 5, 157), (16, 12, 6, 157), (16, 12, 7, 157), (16, 12, 8, 157), (16, 12, 9, 157),
   (16, 12, 10, 157), (16, 12, 11, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c5_pass :
    ∀ e ∈ certRowsW_16_81_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c5 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_81_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 100), (16, 13, 1, 100), (16, 13, 2, 100), (16, 13, 3, 100), (16, 13, 4, 100),
   (16, 13, 5, 100), (16, 13, 6, 100), (16, 13, 7, 100), (16, 13, 8, 100), (16, 13, 9, 100),
   (16, 13, 10, 100), (16, 13, 11, 76)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c6_pass :
    ∀ e ∈ certRowsW_16_81_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c6 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_81_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c7_pass :
    ∀ e ∈ certRowsW_16_81_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c7 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_81_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 37), (16, 14, 4, 36), (16, 14, 5, 34),
   (16, 14, 6, 32), (16, 14, 7, 30), (16, 14, 8, 27), (16, 14, 9, 23), (16, 14, 10, 18),
   (16, 14, 11, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_81_16_c8_pass :
    ∀ e ∈ certRowsW_16_81_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_81_16_c8 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_16_8_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c0_pass :
    ∀ e ∈ certRowsW_16_8_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 2, 0, 492), (16, 2, 1, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c1_pass :
    ∀ e ∈ certRowsW_16_8_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 509), (16, 3, 1, 509), (16, 3, 2, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c2_pass :
    ∀ e ∈ certRowsW_16_8_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 506), (16, 4, 1, 506), (16, 4, 2, 506), (16, 4, 3, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c3_pass :
    ∀ e ∈ certRowsW_16_8_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 487), (16, 5, 1, 487), (16, 5, 2, 487), (16, 5, 3, 487), (16, 5, 4, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c4_pass :
    ∀ e ∈ certRowsW_16_8_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 456), (16, 6, 1, 456), (16, 6, 2, 456), (16, 6, 3, 456), (16, 6, 4, 456),
   (16, 6, 5, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c5_pass :
    ∀ e ∈ certRowsW_16_8_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 417), (16, 7, 1, 417), (16, 7, 2, 417), (16, 7, 3, 417), (16, 7, 4, 417),
   (16, 7, 5, 417), (16, 7, 6, 328)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c6_pass :
    ∀ e ∈ certRowsW_16_8_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 370), (16, 8, 1, 370), (16, 8, 2, 370), (16, 8, 3, 370), (16, 8, 4, 370),
   (16, 8, 5, 370), (16, 8, 6, 370), (16, 8, 7, 289)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c7_pass :
    ∀ e ∈ certRowsW_16_8_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c7 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 319), (16, 9, 1, 319), (16, 9, 2, 319), (16, 9, 3, 319), (16, 9, 4, 319),
   (16, 9, 5, 319), (16, 9, 6, 319), (16, 9, 7, 319), (16, 9, 8, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c8_pass :
    ∀ e ∈ certRowsW_16_8_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c8 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 264), (16, 10, 1, 264), (16, 10, 2, 264), (16, 10, 3, 264), (16, 10, 4, 264),
   (16, 10, 5, 264), (16, 10, 6, 264), (16, 10, 7, 264), (16, 10, 8, 264), (16, 10, 9, 191)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c9_pass :
    ∀ e ∈ certRowsW_16_8_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c9 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 207), (16, 11, 1, 207), (16, 11, 2, 207), (16, 11, 3, 207), (16, 11, 4, 207),
   (16, 11, 5, 207), (16, 11, 6, 207), (16, 11, 7, 207), (16, 11, 8, 207), (16, 11, 9, 207),
   (16, 11, 10, 136)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c10_pass :
    ∀ e ∈ certRowsW_16_8_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c10 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 149), (16, 12, 1, 149), (16, 12, 2, 149), (16, 12, 3, 149), (16, 12, 4, 149),
   (16, 12, 5, 149), (16, 12, 6, 149), (16, 12, 7, 149), (16, 12, 8, 149), (16, 12, 9, 149),
   (16, 12, 10, 149), (16, 12, 11, 79)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c11_pass :
    ∀ e ∈ certRowsW_16_8_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c11 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 95), (16, 13, 1, 95), (16, 13, 2, 95), (16, 13, 3, 95), (16, 13, 4, 95),
   (16, 13, 5, 95), (16, 13, 6, 95), (16, 13, 7, 95), (16, 13, 8, 95), (16, 13, 9, 95),
   (16, 13, 10, 95), (16, 13, 11, 70)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c12_pass :
    ∀ e ∈ certRowsW_16_8_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c12 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c13_pass :
    ∀ e ∈ certRowsW_16_8_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c13 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 0, 36), (16, 14, 1, 36), (16, 14, 2, 35), (16, 14, 3, 34), (16, 14, 4, 32),
   (16, 14, 5, 31), (16, 14, 6, 29), (16, 14, 7, 26), (16, 14, 8, 23), (16, 14, 9, 19),
   (16, 14, 10, 14), (16, 14, 11, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_16_8_1_c14_pass :
    ∀ e ∈ certRowsW_16_8_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c14 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certTableW_16 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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
  ((27 : ℚ) / 16, certRowsW_16_27_16_c5),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c6),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c7),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c8),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c9),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c10),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c11),
  ((27 : ℚ) / 16, certRowsW_16_27_16_c12),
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
  ((2 : ℚ), certRowsW_16_2_1_c0),
  ((2 : ℚ), certRowsW_16_2_1_c1),
  ((2 : ℚ), certRowsW_16_2_1_c2),
  ((2 : ℚ), certRowsW_16_2_1_c3),
  ((2 : ℚ), certRowsW_16_2_1_c4),
  ((2 : ℚ), certRowsW_16_2_1_c5),
  ((2 : ℚ), certRowsW_16_2_1_c6),
  ((2 : ℚ), certRowsW_16_2_1_c7),
  ((2 : ℚ), certRowsW_16_2_1_c8),
  ((2 : ℚ), certRowsW_16_2_1_c9),
  ((2 : ℚ), certRowsW_16_2_1_c10),
  ((2 : ℚ), certRowsW_16_2_1_c11),
  ((2 : ℚ), certRowsW_16_2_1_c12),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c1),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c2),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c3),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c4),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c5),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c6),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c7),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c8),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c9),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c10),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c11),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c12),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c0),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c1),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c2),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c3),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c4),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c5),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c6),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c7),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c8),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c9),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c10),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c11),
  ((37 : ℚ) / 16, certRowsW_16_37_16_c12),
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
  ((45 : ℚ) / 16, certRowsW_16_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c8),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c9),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c10),
  ((45 : ℚ) / 16, certRowsW_16_45_16_c11),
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
  ((25 : ℚ) / 8, certRowsW_16_25_8_c0),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c1),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c2),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c3),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c4),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c5),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c6),
  ((25 : ℚ) / 8, certRowsW_16_25_8_c7),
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
  ((29 : ℚ) / 8, certRowsW_16_29_8_c0),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c1),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c2),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c3),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c4),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c5),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c6),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c7),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c8),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c9),
  ((29 : ℚ) / 8, certRowsW_16_29_8_c10),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c0),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c1),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c2),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c3),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c4),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c5),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c6),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c7),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c8),
  ((65 : ℚ) / 16, certRowsW_16_65_16_c9),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c1),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c2),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c3),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c4),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c5),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c6),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c7),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c8),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c9),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c0),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c1),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c2),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c3),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c4),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c5),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c6),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c7),
  ((81 : ℚ) / 16, certRowsW_16_81_16_c8),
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

theorem certTableW_16_pass :
    ∀ p ∈ certTableW_16, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  unfold certTableW_16 at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_8_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_27_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_7_4_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_15_8_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_2_1_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_17_8_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_37_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_41_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_45_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_23_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_47_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_3_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_49_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_25_8_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_13_4_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_29_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_65_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_9_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_81_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_16_8_1_c14_pass e he
  cases hp

/-! ## Per-Slice Tables (`n = 16`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 25/16`, `M = 512`. -/
def tableRppW_16_25_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 524), (16, 3, 1, 524),
   (16, 3, 2, 364), (16, 4, 0, 535), (16, 4, 1, 535), (16, 4, 2, 535), (16, 4, 3, 396),
   (16, 5, 0, 526), (16, 5, 1, 526), (16, 5, 2, 526), (16, 5, 3, 526), (16, 5, 4, 407),
   (16, 6, 0, 503), (16, 6, 1, 503), (16, 6, 2, 503), (16, 6, 3, 503), (16, 6, 4, 503),
   (16, 6, 5, 398), (16, 7, 0, 467), (16, 7, 1, 467), (16, 7, 2, 467), (16, 7, 3, 467),
   (16, 7, 4, 467), (16, 7, 5, 467), (16, 7, 6, 375), (16, 8, 0, 423), (16, 8, 1, 423),
   (16, 8, 2, 423), (16, 8, 3, 423), (16, 8, 4, 423), (16, 8, 5, 423), (16, 8, 6, 423),
   (16, 8, 7, 339), (16, 9, 0, 371), (16, 9, 1, 371), (16, 9, 2, 371), (16, 9, 3, 371),
   (16, 9, 4, 371), (16, 9, 5, 371), (16, 9, 6, 371), (16, 9, 7, 371), (16, 9, 8, 295),
   (16, 10, 0, 313), (16, 10, 1, 313), (16, 10, 2, 313), (16, 10, 3, 313), (16, 10, 4, 313),
   (16, 10, 5, 313), (16, 10, 6, 313), (16, 10, 7, 313), (16, 10, 8, 313), (16, 10, 9, 243),
   (16, 11, 0, 252), (16, 11, 1, 252), (16, 11, 2, 252), (16, 11, 3, 252), (16, 11, 4, 252),
   (16, 11, 5, 252), (16, 11, 6, 252), (16, 11, 7, 252), (16, 11, 8, 252), (16, 11, 9, 252),
   (16, 11, 10, 185), (16, 12, 0, 189), (16, 12, 1, 189), (16, 12, 2, 189), (16, 12, 3, 189),
   (16, 12, 4, 189), (16, 12, 5, 189), (16, 12, 6, 189), (16, 12, 7, 189), (16, 12, 8, 189),
   (16, 12, 9, 189), (16, 12, 10, 189), (16, 12, 11, 124), (16, 13, 0, 126), (16, 13, 1, 126),
   (16, 13, 2, 126), (16, 13, 3, 126), (16, 13, 4, 126), (16, 13, 5, 126), (16, 13, 6, 126),
   (16, 13, 7, 126), (16, 13, 8, 126), (16, 13, 9, 126), (16, 13, 10, 126), (16, 13, 11, 104),
   (16, 13, 12, 61), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 38), (16, 14, 10, 38), (16, 14, 11, 32), (16, 14, 12, 21)]

theorem tableRppW_16_25_16_pass :
    ∀ e ∈ tableRppW_16_25_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 13/8`, `M = 512`. -/
def tableRppW_16_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 523), (16, 3, 1, 523),
   (16, 3, 2, 364), (16, 4, 0, 533), (16, 4, 1, 533), (16, 4, 2, 533), (16, 4, 3, 395),
   (16, 5, 0, 525), (16, 5, 1, 525), (16, 5, 2, 525), (16, 5, 3, 525), (16, 5, 4, 405),
   (16, 6, 0, 501), (16, 6, 1, 501), (16, 6, 2, 501), (16, 6, 3, 501), (16, 6, 4, 501),
   (16, 6, 5, 397), (16, 7, 0, 466), (16, 7, 1, 466), (16, 7, 2, 466), (16, 7, 3, 466),
   (16, 7, 4, 466), (16, 7, 5, 466), (16, 7, 6, 373), (16, 8, 0, 421), (16, 8, 1, 421),
   (16, 8, 2, 421), (16, 8, 3, 421), (16, 8, 4, 421), (16, 8, 5, 421), (16, 8, 6, 421),
   (16, 8, 7, 338), (16, 9, 0, 369), (16, 9, 1, 369), (16, 9, 2, 369), (16, 9, 3, 369),
   (16, 9, 4, 369), (16, 9, 5, 369), (16, 9, 6, 369), (16, 9, 7, 369), (16, 9, 8, 293),
   (16, 10, 0, 312), (16, 10, 1, 312), (16, 10, 2, 312), (16, 10, 3, 312), (16, 10, 4, 312),
   (16, 10, 5, 312), (16, 10, 6, 312), (16, 10, 7, 312), (16, 10, 8, 312), (16, 10, 9, 241),
   (16, 11, 0, 251), (16, 11, 1, 251), (16, 11, 2, 251), (16, 11, 3, 251), (16, 11, 4, 251),
   (16, 11, 5, 251), (16, 11, 6, 251), (16, 11, 7, 251), (16, 11, 8, 251), (16, 11, 9, 251),
   (16, 11, 10, 184), (16, 12, 0, 188), (16, 12, 1, 188), (16, 12, 2, 188), (16, 12, 3, 188),
   (16, 12, 4, 188), (16, 12, 5, 188), (16, 12, 6, 188), (16, 12, 7, 188), (16, 12, 8, 188),
   (16, 12, 9, 188), (16, 12, 10, 188), (16, 12, 11, 123), (16, 13, 0, 125), (16, 13, 1, 125),
   (16, 13, 2, 125), (16, 13, 3, 125), (16, 13, 4, 125), (16, 13, 5, 125), (16, 13, 6, 125),
   (16, 13, 7, 125), (16, 13, 8, 125), (16, 13, 9, 125), (16, 13, 10, 125), (16, 13, 11, 103),
   (16, 13, 12, 60), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 38), (16, 14, 10, 38), (16, 14, 11, 31), (16, 14, 12, 20)]

theorem tableRppW_16_13_8_pass :
    ∀ e ∈ tableRppW_16_13_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 27/16`, `M = 512`. -/
def tableRppW_16_27_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 522), (16, 3, 1, 522),
   (16, 3, 2, 364), (16, 4, 0, 532), (16, 4, 1, 532), (16, 4, 2, 532), (16, 4, 3, 394),
   (16, 5, 0, 523), (16, 5, 1, 523), (16, 5, 2, 523), (16, 5, 3, 523), (16, 5, 4, 404),
   (16, 6, 0, 500), (16, 6, 1, 500), (16, 6, 2, 500), (16, 6, 3, 500), (16, 6, 4, 500),
   (16, 6, 5, 395), (16, 7, 0, 464), (16, 7, 1, 464), (16, 7, 2, 464), (16, 7, 3, 464),
   (16, 7, 4, 464), (16, 7, 5, 464), (16, 7, 6, 372), (16, 8, 0, 420), (16, 8, 1, 420),
   (16, 8, 2, 420), (16, 8, 3, 420), (16, 8, 4, 420), (16, 8, 5, 420), (16, 8, 6, 420),
   (16, 8, 7, 336), (16, 9, 0, 368), (16, 9, 1, 368), (16, 9, 2, 368), (16, 9, 3, 368),
   (16, 9, 4, 368), (16, 9, 5, 368), (16, 9, 6, 368), (16, 9, 7, 368), (16, 9, 8, 292),
   (16, 10, 0, 311), (16, 10, 1, 311), (16, 10, 2, 311), (16, 10, 3, 311), (16, 10, 4, 311),
   (16, 10, 5, 311), (16, 10, 6, 311), (16, 10, 7, 311), (16, 10, 8, 311), (16, 10, 9, 240),
   (16, 11, 0, 250), (16, 11, 1, 250), (16, 11, 2, 250), (16, 11, 3, 250), (16, 11, 4, 250),
   (16, 11, 5, 250), (16, 11, 6, 250), (16, 11, 7, 250), (16, 11, 8, 250), (16, 11, 9, 250),
   (16, 11, 10, 183), (16, 12, 0, 187), (16, 12, 1, 187), (16, 12, 2, 187), (16, 12, 3, 187),
   (16, 12, 4, 187), (16, 12, 5, 187), (16, 12, 6, 187), (16, 12, 7, 187), (16, 12, 8, 187),
   (16, 12, 9, 187), (16, 12, 10, 187), (16, 12, 11, 122), (16, 13, 0, 124), (16, 13, 1, 124),
   (16, 13, 2, 124), (16, 13, 3, 124), (16, 13, 4, 124), (16, 13, 5, 124), (16, 13, 6, 124),
   (16, 13, 7, 124), (16, 13, 8, 124), (16, 13, 9, 124), (16, 13, 10, 124), (16, 13, 11, 102),
   (16, 13, 12, 59), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 38), (16, 14, 10, 38), (16, 14, 11, 31), (16, 14, 12, 19)]

theorem tableRppW_16_27_16_pass :
    ∀ e ∈ tableRppW_16_27_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 7/4`, `M = 512`. -/
def tableRppW_16_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 520), (16, 3, 1, 520),
   (16, 3, 2, 364), (16, 4, 0, 531), (16, 4, 1, 531), (16, 4, 2, 531), (16, 4, 3, 392),
   (16, 5, 0, 522), (16, 5, 1, 522), (16, 5, 2, 522), (16, 5, 3, 522), (16, 5, 4, 403),
   (16, 6, 0, 498), (16, 6, 1, 498), (16, 6, 2, 498), (16, 6, 3, 498), (16, 6, 4, 498),
   (16, 6, 5, 394), (16, 7, 0, 463), (16, 7, 1, 463), (16, 7, 2, 463), (16, 7, 3, 463),
   (16, 7, 4, 463), (16, 7, 5, 463), (16, 7, 6, 370), (16, 8, 0, 418), (16, 8, 1, 418),
   (16, 8, 2, 418), (16, 8, 3, 418), (16, 8, 4, 418), (16, 8, 5, 418), (16, 8, 6, 418),
   (16, 8, 7, 335), (16, 9, 0, 367), (16, 9, 1, 367), (16, 9, 2, 367), (16, 9, 3, 367),
   (16, 9, 4, 367), (16, 9, 5, 367), (16, 9, 6, 367), (16, 9, 7, 367), (16, 9, 8, 290),
   (16, 10, 0, 309), (16, 10, 1, 309), (16, 10, 2, 309), (16, 10, 3, 309), (16, 10, 4, 309),
   (16, 10, 5, 309), (16, 10, 6, 309), (16, 10, 7, 309), (16, 10, 8, 309), (16, 10, 9, 239),
   (16, 11, 0, 248), (16, 11, 1, 248), (16, 11, 2, 248), (16, 11, 3, 248), (16, 11, 4, 248),
   (16, 11, 5, 248), (16, 11, 6, 248), (16, 11, 7, 248), (16, 11, 8, 248), (16, 11, 9, 248),
   (16, 11, 10, 181), (16, 12, 0, 185), (16, 12, 1, 185), (16, 12, 2, 185), (16, 12, 3, 185),
   (16, 12, 4, 185), (16, 12, 5, 185), (16, 12, 6, 185), (16, 12, 7, 185), (16, 12, 8, 185),
   (16, 12, 9, 185), (16, 12, 10, 185), (16, 12, 11, 120), (16, 13, 0, 123), (16, 13, 1, 123),
   (16, 13, 2, 123), (16, 13, 3, 123), (16, 13, 4, 123), (16, 13, 5, 123), (16, 13, 6, 123),
   (16, 13, 7, 123), (16, 13, 8, 123), (16, 13, 9, 123), (16, 13, 10, 123), (16, 13, 11, 101),
   (16, 13, 12, 57), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 38), (16, 14, 10, 37), (16, 14, 11, 30), (16, 14, 12, 18)]

theorem tableRppW_16_7_4_pass :
    ∀ e ∈ tableRppW_16_7_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 15/8`, `M = 512`. -/
def tableRppW_16_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 518), (16, 3, 1, 518),
   (16, 3, 2, 364), (16, 4, 0, 528), (16, 4, 1, 528), (16, 4, 2, 528), (16, 4, 3, 390),
   (16, 5, 0, 519), (16, 5, 1, 519), (16, 5, 2, 519), (16, 5, 3, 519), (16, 5, 4, 400),
   (16, 6, 0, 496), (16, 6, 1, 496), (16, 6, 2, 496), (16, 6, 3, 496), (16, 6, 4, 496),
   (16, 6, 5, 391), (16, 7, 0, 460), (16, 7, 1, 460), (16, 7, 2, 460), (16, 7, 3, 460),
   (16, 7, 4, 460), (16, 7, 5, 460), (16, 7, 6, 368), (16, 8, 0, 416), (16, 8, 1, 416),
   (16, 8, 2, 416), (16, 8, 3, 416), (16, 8, 4, 416), (16, 8, 5, 416), (16, 8, 6, 416),
   (16, 8, 7, 332), (16, 9, 0, 364), (16, 9, 1, 364), (16, 9, 2, 364), (16, 9, 3, 364),
   (16, 9, 4, 364), (16, 9, 5, 364), (16, 9, 6, 364), (16, 9, 7, 364), (16, 9, 8, 288),
   (16, 10, 0, 307), (16, 10, 1, 307), (16, 10, 2, 307), (16, 10, 3, 307), (16, 10, 4, 307),
   (16, 10, 5, 307), (16, 10, 6, 307), (16, 10, 7, 307), (16, 10, 8, 307), (16, 10, 9, 236),
   (16, 11, 0, 246), (16, 11, 1, 246), (16, 11, 2, 246), (16, 11, 3, 246), (16, 11, 4, 246),
   (16, 11, 5, 246), (16, 11, 6, 246), (16, 11, 7, 246), (16, 11, 8, 246), (16, 11, 9, 246),
   (16, 11, 10, 179), (16, 12, 0, 183), (16, 12, 1, 183), (16, 12, 2, 183), (16, 12, 3, 183),
   (16, 12, 4, 183), (16, 12, 5, 183), (16, 12, 6, 183), (16, 12, 7, 183), (16, 12, 8, 183),
   (16, 12, 9, 183), (16, 12, 10, 183), (16, 12, 11, 118), (16, 13, 0, 122), (16, 13, 1, 122),
   (16, 13, 2, 122), (16, 13, 3, 122), (16, 13, 4, 122), (16, 13, 5, 122), (16, 13, 6, 122),
   (16, 13, 7, 122), (16, 13, 8, 122), (16, 13, 9, 122), (16, 13, 10, 122), (16, 13, 11, 99),
   (16, 13, 12, 55), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 38), (16, 14, 10, 35), (16, 14, 11, 28), (16, 14, 12, 16)]

theorem tableRppW_16_15_8_pass :
    ∀ e ∈ tableRppW_16_15_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 2/1`, `M = 512`. -/
def tableRppW_16_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 515), (16, 3, 1, 515),
   (16, 3, 2, 364), (16, 4, 0, 525), (16, 4, 1, 525), (16, 4, 2, 525), (16, 4, 3, 387),
   (16, 5, 0, 517), (16, 5, 1, 517), (16, 5, 2, 517), (16, 5, 3, 517), (16, 5, 4, 397),
   (16, 6, 0, 493), (16, 6, 1, 493), (16, 6, 2, 493), (16, 6, 3, 493), (16, 6, 4, 493),
   (16, 6, 5, 389), (16, 7, 0, 458), (16, 7, 1, 458), (16, 7, 2, 458), (16, 7, 3, 458),
   (16, 7, 4, 458), (16, 7, 5, 458), (16, 7, 6, 365), (16, 8, 0, 413), (16, 8, 1, 413),
   (16, 8, 2, 413), (16, 8, 3, 413), (16, 8, 4, 413), (16, 8, 5, 413), (16, 8, 6, 413),
   (16, 8, 7, 330), (16, 9, 0, 361), (16, 9, 1, 361), (16, 9, 2, 361), (16, 9, 3, 361),
   (16, 9, 4, 361), (16, 9, 5, 361), (16, 9, 6, 361), (16, 9, 7, 361), (16, 9, 8, 285),
   (16, 10, 0, 304), (16, 10, 1, 304), (16, 10, 2, 304), (16, 10, 3, 304), (16, 10, 4, 304),
   (16, 10, 5, 304), (16, 10, 6, 304), (16, 10, 7, 304), (16, 10, 8, 304), (16, 10, 9, 233),
   (16, 11, 0, 244), (16, 11, 1, 244), (16, 11, 2, 244), (16, 11, 3, 244), (16, 11, 4, 244),
   (16, 11, 5, 244), (16, 11, 6, 244), (16, 11, 7, 244), (16, 11, 8, 244), (16, 11, 9, 244),
   (16, 11, 10, 176), (16, 12, 0, 181), (16, 12, 1, 181), (16, 12, 2, 181), (16, 12, 3, 181),
   (16, 12, 4, 181), (16, 12, 5, 181), (16, 12, 6, 181), (16, 12, 7, 181), (16, 12, 8, 181),
   (16, 12, 9, 181), (16, 12, 10, 181), (16, 12, 11, 116), (16, 13, 0, 120), (16, 13, 1, 120),
   (16, 13, 2, 120), (16, 13, 3, 120), (16, 13, 4, 120), (16, 13, 5, 120), (16, 13, 6, 120),
   (16, 13, 7, 120), (16, 13, 8, 120), (16, 13, 9, 120), (16, 13, 10, 120), (16, 13, 11, 97),
   (16, 13, 12, 53), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 38), (16, 14, 10, 34), (16, 14, 11, 27), (16, 14, 12, 15)]

theorem tableRppW_16_2_1_pass :
    ∀ e ∈ tableRppW_16_2_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 17/8`, `M = 512`. -/
def tableRppW_16_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 513), (16, 3, 1, 513),
   (16, 3, 2, 364), (16, 4, 0, 523), (16, 4, 1, 523), (16, 4, 2, 523), (16, 4, 3, 385),
   (16, 5, 0, 514), (16, 5, 1, 514), (16, 5, 2, 514), (16, 5, 3, 514), (16, 5, 4, 395),
   (16, 6, 0, 490), (16, 6, 1, 490), (16, 6, 2, 490), (16, 6, 3, 490), (16, 6, 4, 490),
   (16, 6, 5, 386), (16, 7, 0, 455), (16, 7, 1, 455), (16, 7, 2, 455), (16, 7, 3, 455),
   (16, 7, 4, 455), (16, 7, 5, 455), (16, 7, 6, 362), (16, 8, 0, 411), (16, 8, 1, 411),
   (16, 8, 2, 411), (16, 8, 3, 411), (16, 8, 4, 411), (16, 8, 5, 411), (16, 8, 6, 411),
   (16, 8, 7, 327), (16, 9, 0, 359), (16, 9, 1, 359), (16, 9, 2, 359), (16, 9, 3, 359),
   (16, 9, 4, 359), (16, 9, 5, 359), (16, 9, 6, 359), (16, 9, 7, 359), (16, 9, 8, 283),
   (16, 10, 0, 302), (16, 10, 1, 302), (16, 10, 2, 302), (16, 10, 3, 302), (16, 10, 4, 302),
   (16, 10, 5, 302), (16, 10, 6, 302), (16, 10, 7, 302), (16, 10, 8, 302), (16, 10, 9, 231),
   (16, 11, 0, 242), (16, 11, 1, 242), (16, 11, 2, 242), (16, 11, 3, 242), (16, 11, 4, 242),
   (16, 11, 5, 242), (16, 11, 6, 242), (16, 11, 7, 242), (16, 11, 8, 242), (16, 11, 9, 242),
   (16, 11, 10, 174), (16, 12, 0, 180), (16, 12, 1, 180), (16, 12, 2, 180), (16, 12, 3, 180),
   (16, 12, 4, 180), (16, 12, 5, 180), (16, 12, 6, 180), (16, 12, 7, 180), (16, 12, 8, 180),
   (16, 12, 9, 180), (16, 12, 10, 180), (16, 12, 11, 114), (16, 13, 0, 118), (16, 13, 1, 118),
   (16, 13, 2, 118), (16, 13, 3, 118), (16, 13, 4, 118), (16, 13, 5, 118), (16, 13, 6, 118),
   (16, 13, 7, 118), (16, 13, 8, 118), (16, 13, 9, 118), (16, 13, 10, 118), (16, 13, 11, 96),
   (16, 13, 12, 52), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 38), (16, 14, 10, 33), (16, 14, 11, 25), (16, 14, 12, 14)]

theorem tableRppW_16_17_8_pass :
    ∀ e ∈ tableRppW_16_17_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 37/16`, `M = 512`. -/
def tableRppW_16_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 511), (16, 3, 1, 511),
   (16, 3, 2, 364), (16, 4, 0, 519), (16, 4, 1, 519), (16, 4, 2, 519), (16, 4, 3, 383),
   (16, 5, 0, 510), (16, 5, 1, 510), (16, 5, 2, 510), (16, 5, 3, 510), (16, 5, 4, 391),
   (16, 6, 0, 487), (16, 6, 1, 487), (16, 6, 2, 487), (16, 6, 3, 487), (16, 6, 4, 487),
   (16, 6, 5, 382), (16, 7, 0, 451), (16, 7, 1, 451), (16, 7, 2, 451), (16, 7, 3, 451),
   (16, 7, 4, 451), (16, 7, 5, 451), (16, 7, 6, 359), (16, 8, 0, 407), (16, 8, 1, 407),
   (16, 8, 2, 407), (16, 8, 3, 407), (16, 8, 4, 407), (16, 8, 5, 407), (16, 8, 6, 407),
   (16, 8, 7, 323), (16, 9, 0, 356), (16, 9, 1, 356), (16, 9, 2, 356), (16, 9, 3, 356),
   (16, 9, 4, 356), (16, 9, 5, 356), (16, 9, 6, 356), (16, 9, 7, 356), (16, 9, 8, 279),
   (16, 10, 0, 299), (16, 10, 1, 299), (16, 10, 2, 299), (16, 10, 3, 299), (16, 10, 4, 299),
   (16, 10, 5, 299), (16, 10, 6, 299), (16, 10, 7, 299), (16, 10, 8, 299), (16, 10, 9, 228),
   (16, 11, 0, 239), (16, 11, 1, 239), (16, 11, 2, 239), (16, 11, 3, 239), (16, 11, 4, 239),
   (16, 11, 5, 239), (16, 11, 6, 239), (16, 11, 7, 239), (16, 11, 8, 239), (16, 11, 9, 239),
   (16, 11, 10, 171), (16, 12, 0, 177), (16, 12, 1, 177), (16, 12, 2, 177), (16, 12, 3, 177),
   (16, 12, 4, 177), (16, 12, 5, 177), (16, 12, 6, 177), (16, 12, 7, 177), (16, 12, 8, 177),
   (16, 12, 9, 177), (16, 12, 10, 177), (16, 12, 11, 111), (16, 13, 0, 116), (16, 13, 1, 116),
   (16, 13, 2, 116), (16, 13, 3, 116), (16, 13, 4, 116), (16, 13, 5, 116), (16, 13, 6, 116),
   (16, 13, 7, 116), (16, 13, 8, 116), (16, 13, 9, 116), (16, 13, 10, 116), (16, 13, 11, 94),
   (16, 13, 12, 49), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 36), (16, 14, 10, 31), (16, 14, 11, 24), (16, 14, 12, 12)]

theorem tableRppW_16_37_16_pass :
    ∀ e ∈ tableRppW_16_37_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 41/16`, `M = 512`. -/
def tableRppW_16_41_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 510), (16, 3, 1, 510),
   (16, 3, 2, 364), (16, 4, 0, 515), (16, 4, 1, 515), (16, 4, 2, 515), (16, 4, 3, 382),
   (16, 5, 0, 506), (16, 5, 1, 506), (16, 5, 2, 506), (16, 5, 3, 506), (16, 5, 4, 387),
   (16, 6, 0, 482), (16, 6, 1, 482), (16, 6, 2, 482), (16, 6, 3, 482), (16, 6, 4, 482),
   (16, 6, 5, 378), (16, 7, 0, 447), (16, 7, 1, 447), (16, 7, 2, 447), (16, 7, 3, 447),
   (16, 7, 4, 447), (16, 7, 5, 447), (16, 7, 6, 354), (16, 8, 0, 403), (16, 8, 1, 403),
   (16, 8, 2, 403), (16, 8, 3, 403), (16, 8, 4, 403), (16, 8, 5, 403), (16, 8, 6, 403),
   (16, 8, 7, 319), (16, 9, 0, 352), (16, 9, 1, 352), (16, 9, 2, 352), (16, 9, 3, 352),
   (16, 9, 4, 352), (16, 9, 5, 352), (16, 9, 6, 352), (16, 9, 7, 352), (16, 9, 8, 275),
   (16, 10, 0, 295), (16, 10, 1, 295), (16, 10, 2, 295), (16, 10, 3, 295), (16, 10, 4, 295),
   (16, 10, 5, 295), (16, 10, 6, 295), (16, 10, 7, 295), (16, 10, 8, 295), (16, 10, 9, 224),
   (16, 11, 0, 236), (16, 11, 1, 236), (16, 11, 2, 236), (16, 11, 3, 236), (16, 11, 4, 236),
   (16, 11, 5, 236), (16, 11, 6, 236), (16, 11, 7, 236), (16, 11, 8, 236), (16, 11, 9, 236),
   (16, 11, 10, 167), (16, 12, 0, 174), (16, 12, 1, 174), (16, 12, 2, 174), (16, 12, 3, 174),
   (16, 12, 4, 174), (16, 12, 5, 174), (16, 12, 6, 174), (16, 12, 7, 174), (16, 12, 8, 174),
   (16, 12, 9, 174), (16, 12, 10, 174), (16, 12, 11, 108), (16, 13, 0, 114), (16, 13, 1, 114),
   (16, 13, 2, 114), (16, 13, 3, 114), (16, 13, 4, 114), (16, 13, 5, 114), (16, 13, 6, 114),
   (16, 13, 7, 114), (16, 13, 8, 114), (16, 13, 9, 114), (16, 13, 10, 114), (16, 13, 11, 91),
   (16, 13, 12, 46), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 38),
   (16, 14, 9, 34), (16, 14, 10, 29), (16, 14, 11, 22), (16, 14, 12, 10)]

theorem tableRppW_16_41_16_pass :
    ∀ e ∈ tableRppW_16_41_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 45/16`, `M = 512`. -/
def tableRppW_16_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 511), (16, 4, 1, 511), (16, 4, 2, 511), (16, 4, 3, 381),
   (16, 5, 0, 502), (16, 5, 1, 502), (16, 5, 2, 502), (16, 5, 3, 502), (16, 5, 4, 383),
   (16, 6, 0, 478), (16, 6, 1, 478), (16, 6, 2, 478), (16, 6, 3, 478), (16, 6, 4, 478),
   (16, 6, 5, 374), (16, 7, 0, 443), (16, 7, 1, 443), (16, 7, 2, 443), (16, 7, 3, 443),
   (16, 7, 4, 443), (16, 7, 5, 443), (16, 7, 6, 350), (16, 8, 0, 399), (16, 8, 1, 399),
   (16, 8, 2, 399), (16, 8, 3, 399), (16, 8, 4, 399), (16, 8, 5, 399), (16, 8, 6, 399),
   (16, 8, 7, 315), (16, 9, 0, 348), (16, 9, 1, 348), (16, 9, 2, 348), (16, 9, 3, 348),
   (16, 9, 4, 348), (16, 9, 5, 348), (16, 9, 6, 348), (16, 9, 7, 348), (16, 9, 8, 271),
   (16, 10, 0, 292), (16, 10, 1, 292), (16, 10, 2, 292), (16, 10, 3, 292), (16, 10, 4, 292),
   (16, 10, 5, 292), (16, 10, 6, 292), (16, 10, 7, 292), (16, 10, 8, 292), (16, 10, 9, 220),
   (16, 11, 0, 232), (16, 11, 1, 232), (16, 11, 2, 232), (16, 11, 3, 232), (16, 11, 4, 232),
   (16, 11, 5, 232), (16, 11, 6, 232), (16, 11, 7, 232), (16, 11, 8, 232), (16, 11, 9, 232),
   (16, 11, 10, 164), (16, 12, 0, 172), (16, 12, 1, 172), (16, 12, 2, 172), (16, 12, 3, 172),
   (16, 12, 4, 172), (16, 12, 5, 172), (16, 12, 6, 172), (16, 12, 7, 172), (16, 12, 8, 172),
   (16, 12, 9, 172), (16, 12, 10, 172), (16, 12, 11, 104), (16, 13, 0, 112), (16, 13, 1, 112),
   (16, 13, 2, 112), (16, 13, 3, 112), (16, 13, 4, 112), (16, 13, 5, 112), (16, 13, 6, 112),
   (16, 13, 7, 112), (16, 13, 8, 112), (16, 13, 9, 112), (16, 13, 10, 112), (16, 13, 11, 89),
   (16, 13, 12, 44), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 36),
   (16, 14, 9, 32), (16, 14, 10, 27), (16, 14, 11, 20), (16, 14, 12, 8)]

theorem tableRppW_16_45_16_pass :
    ∀ e ∈ tableRppW_16_45_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 23/8`, `M = 512`. -/
def tableRppW_16_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 510), (16, 4, 1, 510), (16, 4, 2, 510), (16, 4, 3, 381),
   (16, 5, 0, 501), (16, 5, 1, 501), (16, 5, 2, 501), (16, 5, 3, 501), (16, 5, 4, 382),
   (16, 6, 0, 477), (16, 6, 1, 477), (16, 6, 2, 477), (16, 6, 3, 477), (16, 6, 4, 477),
   (16, 6, 5, 373), (16, 7, 0, 442), (16, 7, 1, 442), (16, 7, 2, 442), (16, 7, 3, 442),
   (16, 7, 4, 442), (16, 7, 5, 442), (16, 7, 6, 349), (16, 8, 0, 398), (16, 8, 1, 398),
   (16, 8, 2, 398), (16, 8, 3, 398), (16, 8, 4, 398), (16, 8, 5, 398), (16, 8, 6, 398),
   (16, 8, 7, 314), (16, 9, 0, 347), (16, 9, 1, 347), (16, 9, 2, 347), (16, 9, 3, 347),
   (16, 9, 4, 347), (16, 9, 5, 347), (16, 9, 6, 347), (16, 9, 7, 347), (16, 9, 8, 270),
   (16, 10, 0, 291), (16, 10, 1, 291), (16, 10, 2, 291), (16, 10, 3, 291), (16, 10, 4, 291),
   (16, 10, 5, 291), (16, 10, 6, 291), (16, 10, 7, 291), (16, 10, 8, 291), (16, 10, 9, 219),
   (16, 11, 0, 232), (16, 11, 1, 232), (16, 11, 2, 232), (16, 11, 3, 232), (16, 11, 4, 232),
   (16, 11, 5, 232), (16, 11, 6, 232), (16, 11, 7, 232), (16, 11, 8, 232), (16, 11, 9, 232),
   (16, 11, 10, 163), (16, 12, 0, 171), (16, 12, 1, 171), (16, 12, 2, 171), (16, 12, 3, 171),
   (16, 12, 4, 171), (16, 12, 5, 171), (16, 12, 6, 171), (16, 12, 7, 171), (16, 12, 8, 171),
   (16, 12, 9, 171), (16, 12, 10, 171), (16, 12, 11, 104), (16, 13, 0, 111), (16, 13, 1, 111),
   (16, 13, 2, 111), (16, 13, 3, 111), (16, 13, 4, 111), (16, 13, 5, 111), (16, 13, 6, 111),
   (16, 13, 7, 111), (16, 13, 8, 111), (16, 13, 9, 111), (16, 13, 10, 111), (16, 13, 11, 88),
   (16, 13, 12, 43), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 35),
   (16, 14, 9, 32), (16, 14, 10, 27), (16, 14, 11, 19), (16, 14, 12, 7)]

theorem tableRppW_16_23_8_pass :
    ∀ e ∈ tableRppW_16_23_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 47/16`, `M = 512`. -/
def tableRppW_16_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 509), (16, 4, 1, 509), (16, 4, 2, 509), (16, 4, 3, 381),
   (16, 5, 0, 500), (16, 5, 1, 500), (16, 5, 2, 500), (16, 5, 3, 500), (16, 5, 4, 381),
   (16, 6, 0, 476), (16, 6, 1, 476), (16, 6, 2, 476), (16, 6, 3, 476), (16, 6, 4, 476),
   (16, 6, 5, 372), (16, 7, 0, 441), (16, 7, 1, 441), (16, 7, 2, 441), (16, 7, 3, 441),
   (16, 7, 4, 441), (16, 7, 5, 441), (16, 7, 6, 348), (16, 8, 0, 397), (16, 8, 1, 397),
   (16, 8, 2, 397), (16, 8, 3, 397), (16, 8, 4, 397), (16, 8, 5, 397), (16, 8, 6, 397),
   (16, 8, 7, 313), (16, 9, 0, 346), (16, 9, 1, 346), (16, 9, 2, 346), (16, 9, 3, 346),
   (16, 9, 4, 346), (16, 9, 5, 346), (16, 9, 6, 346), (16, 9, 7, 346), (16, 9, 8, 269),
   (16, 10, 0, 290), (16, 10, 1, 290), (16, 10, 2, 290), (16, 10, 3, 290), (16, 10, 4, 290),
   (16, 10, 5, 290), (16, 10, 6, 290), (16, 10, 7, 290), (16, 10, 8, 290), (16, 10, 9, 218),
   (16, 11, 0, 231), (16, 11, 1, 231), (16, 11, 2, 231), (16, 11, 3, 231), (16, 11, 4, 231),
   (16, 11, 5, 231), (16, 11, 6, 231), (16, 11, 7, 231), (16, 11, 8, 231), (16, 11, 9, 231),
   (16, 11, 10, 162), (16, 12, 0, 170), (16, 12, 1, 170), (16, 12, 2, 170), (16, 12, 3, 170),
   (16, 12, 4, 170), (16, 12, 5, 170), (16, 12, 6, 170), (16, 12, 7, 170), (16, 12, 8, 170),
   (16, 12, 9, 170), (16, 12, 10, 170), (16, 12, 11, 103), (16, 13, 0, 111), (16, 13, 1, 111),
   (16, 13, 2, 111), (16, 13, 3, 111), (16, 13, 4, 111), (16, 13, 5, 111), (16, 13, 6, 111),
   (16, 13, 7, 111), (16, 13, 8, 111), (16, 13, 9, 111), (16, 13, 10, 111), (16, 13, 11, 88),
   (16, 13, 12, 42), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 35),
   (16, 14, 9, 31), (16, 14, 10, 26), (16, 14, 11, 19), (16, 14, 12, 7)]

theorem tableRppW_16_47_16_pass :
    ∀ e ∈ tableRppW_16_47_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 3/1`, `M = 512`. -/
def tableRppW_16_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 509), (16, 4, 1, 509), (16, 4, 2, 509), (16, 4, 3, 381),
   (16, 5, 0, 499), (16, 5, 1, 499), (16, 5, 2, 499), (16, 5, 3, 499), (16, 5, 4, 381),
   (16, 6, 0, 475), (16, 6, 1, 475), (16, 6, 2, 475), (16, 6, 3, 475), (16, 6, 4, 475),
   (16, 6, 5, 371), (16, 7, 0, 440), (16, 7, 1, 440), (16, 7, 2, 440), (16, 7, 3, 440),
   (16, 7, 4, 440), (16, 7, 5, 440), (16, 7, 6, 347), (16, 8, 0, 396), (16, 8, 1, 396),
   (16, 8, 2, 396), (16, 8, 3, 396), (16, 8, 4, 396), (16, 8, 5, 396), (16, 8, 6, 396),
   (16, 8, 7, 312), (16, 9, 0, 345), (16, 9, 1, 345), (16, 9, 2, 345), (16, 9, 3, 345),
   (16, 9, 4, 345), (16, 9, 5, 345), (16, 9, 6, 345), (16, 9, 7, 345), (16, 9, 8, 268),
   (16, 10, 0, 290), (16, 10, 1, 290), (16, 10, 2, 290), (16, 10, 3, 290), (16, 10, 4, 290),
   (16, 10, 5, 290), (16, 10, 6, 290), (16, 10, 7, 290), (16, 10, 8, 290), (16, 10, 9, 217),
   (16, 11, 0, 230), (16, 11, 1, 230), (16, 11, 2, 230), (16, 11, 3, 230), (16, 11, 4, 230),
   (16, 11, 5, 230), (16, 11, 6, 230), (16, 11, 7, 230), (16, 11, 8, 230), (16, 11, 9, 230),
   (16, 11, 10, 162), (16, 12, 0, 170), (16, 12, 1, 170), (16, 12, 2, 170), (16, 12, 3, 170),
   (16, 12, 4, 170), (16, 12, 5, 170), (16, 12, 6, 170), (16, 12, 7, 170), (16, 12, 8, 170),
   (16, 12, 9, 170), (16, 12, 10, 170), (16, 12, 11, 102), (16, 13, 0, 110), (16, 13, 1, 110),
   (16, 13, 2, 110), (16, 13, 3, 110), (16, 13, 4, 110), (16, 13, 5, 110), (16, 13, 6, 110),
   (16, 13, 7, 110), (16, 13, 8, 110), (16, 13, 9, 110), (16, 13, 10, 110), (16, 13, 11, 87),
   (16, 13, 12, 42), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 38), (16, 14, 8, 35),
   (16, 14, 9, 31), (16, 14, 10, 26), (16, 14, 11, 19), (16, 14, 12, 6)]

theorem tableRppW_16_3_1_pass :
    ∀ e ∈ tableRppW_16_3_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 49/16`, `M = 512`. -/
def tableRppW_16_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 508), (16, 4, 1, 508), (16, 4, 2, 508), (16, 4, 3, 381),
   (16, 5, 0, 498), (16, 5, 1, 498), (16, 5, 2, 498), (16, 5, 3, 498), (16, 5, 4, 380),
   (16, 6, 0, 474), (16, 6, 1, 474), (16, 6, 2, 474), (16, 6, 3, 474), (16, 6, 4, 474),
   (16, 6, 5, 370), (16, 7, 0, 439), (16, 7, 1, 439), (16, 7, 2, 439), (16, 7, 3, 439),
   (16, 7, 4, 439), (16, 7, 5, 439), (16, 7, 6, 346), (16, 8, 0, 395), (16, 8, 1, 395),
   (16, 8, 2, 395), (16, 8, 3, 395), (16, 8, 4, 395), (16, 8, 5, 395), (16, 8, 6, 395),
   (16, 8, 7, 311), (16, 9, 0, 345), (16, 9, 1, 345), (16, 9, 2, 345), (16, 9, 3, 345),
   (16, 9, 4, 345), (16, 9, 5, 345), (16, 9, 6, 345), (16, 9, 7, 345), (16, 9, 8, 267),
   (16, 10, 0, 289), (16, 10, 1, 289), (16, 10, 2, 289), (16, 10, 3, 289), (16, 10, 4, 289),
   (16, 10, 5, 289), (16, 10, 6, 289), (16, 10, 7, 289), (16, 10, 8, 289), (16, 10, 9, 217),
   (16, 11, 0, 230), (16, 11, 1, 230), (16, 11, 2, 230), (16, 11, 3, 230), (16, 11, 4, 230),
   (16, 11, 5, 230), (16, 11, 6, 230), (16, 11, 7, 230), (16, 11, 8, 230), (16, 11, 9, 230),
   (16, 11, 10, 161), (16, 12, 0, 169), (16, 12, 1, 169), (16, 12, 2, 169), (16, 12, 3, 169),
   (16, 12, 4, 169), (16, 12, 5, 169), (16, 12, 6, 169), (16, 12, 7, 169), (16, 12, 8, 169),
   (16, 12, 9, 169), (16, 12, 10, 169), (16, 12, 11, 102), (16, 13, 0, 110), (16, 13, 1, 110),
   (16, 13, 2, 110), (16, 13, 3, 110), (16, 13, 4, 110), (16, 13, 5, 110), (16, 13, 6, 110),
   (16, 13, 7, 110), (16, 13, 8, 110), (16, 13, 9, 110), (16, 13, 10, 110), (16, 13, 11, 87),
   (16, 13, 12, 41), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 37), (16, 14, 8, 34),
   (16, 14, 9, 31), (16, 14, 10, 26), (16, 14, 11, 18), (16, 14, 12, 6)]

theorem tableRppW_16_49_16_pass :
    ∀ e ∈ tableRppW_16_49_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 25/8`, `M = 512`. -/
def tableRppW_16_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 508), (16, 4, 1, 508), (16, 4, 2, 508), (16, 4, 3, 381),
   (16, 5, 0, 497), (16, 5, 1, 497), (16, 5, 2, 497), (16, 5, 3, 497), (16, 5, 4, 380),
   (16, 6, 0, 473), (16, 6, 1, 473), (16, 6, 2, 473), (16, 6, 3, 473), (16, 6, 4, 473),
   (16, 6, 5, 369), (16, 7, 0, 438), (16, 7, 1, 438), (16, 7, 2, 438), (16, 7, 3, 438),
   (16, 7, 4, 438), (16, 7, 5, 438), (16, 7, 6, 345), (16, 8, 0, 395), (16, 8, 1, 395),
   (16, 8, 2, 395), (16, 8, 3, 395), (16, 8, 4, 395), (16, 8, 5, 395), (16, 8, 6, 395),
   (16, 8, 7, 310), (16, 9, 0, 344), (16, 9, 1, 344), (16, 9, 2, 344), (16, 9, 3, 344),
   (16, 9, 4, 344), (16, 9, 5, 344), (16, 9, 6, 344), (16, 9, 7, 344), (16, 9, 8, 267),
   (16, 10, 0, 288), (16, 10, 1, 288), (16, 10, 2, 288), (16, 10, 3, 288), (16, 10, 4, 288),
   (16, 10, 5, 288), (16, 10, 6, 288), (16, 10, 7, 288), (16, 10, 8, 288), (16, 10, 9, 216),
   (16, 11, 0, 229), (16, 11, 1, 229), (16, 11, 2, 229), (16, 11, 3, 229), (16, 11, 4, 229),
   (16, 11, 5, 229), (16, 11, 6, 229), (16, 11, 7, 229), (16, 11, 8, 229), (16, 11, 9, 229),
   (16, 11, 10, 160), (16, 12, 0, 169), (16, 12, 1, 169), (16, 12, 2, 169), (16, 12, 3, 169),
   (16, 12, 4, 169), (16, 12, 5, 169), (16, 12, 6, 169), (16, 12, 7, 169), (16, 12, 8, 169),
   (16, 12, 9, 169), (16, 12, 10, 169), (16, 12, 11, 101), (16, 13, 0, 110), (16, 13, 1, 110),
   (16, 13, 2, 110), (16, 13, 3, 110), (16, 13, 4, 110), (16, 13, 5, 110), (16, 13, 6, 110),
   (16, 13, 7, 110), (16, 13, 8, 110), (16, 13, 9, 110), (16, 13, 10, 110), (16, 13, 11, 86),
   (16, 13, 12, 41), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 37), (16, 14, 8, 34),
   (16, 14, 9, 30), (16, 14, 10, 25), (16, 14, 11, 18), (16, 14, 12, 6)]

theorem tableRppW_16_25_8_pass :
    ∀ e ∈ tableRppW_16_25_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 13/4`, `M = 512`. -/
def tableRppW_16_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 507), (16, 4, 1, 507), (16, 4, 2, 507), (16, 4, 3, 381),
   (16, 5, 0, 495), (16, 5, 1, 495), (16, 5, 2, 495), (16, 5, 3, 495), (16, 5, 4, 379),
   (16, 6, 0, 472), (16, 6, 1, 472), (16, 6, 2, 472), (16, 6, 3, 472), (16, 6, 4, 472),
   (16, 6, 5, 367), (16, 7, 0, 437), (16, 7, 1, 437), (16, 7, 2, 437), (16, 7, 3, 437),
   (16, 7, 4, 437), (16, 7, 5, 437), (16, 7, 6, 344), (16, 8, 0, 393), (16, 8, 1, 393),
   (16, 8, 2, 393), (16, 8, 3, 393), (16, 8, 4, 393), (16, 8, 5, 393), (16, 8, 6, 393),
   (16, 8, 7, 309), (16, 9, 0, 342), (16, 9, 1, 342), (16, 9, 2, 342), (16, 9, 3, 342),
   (16, 9, 4, 342), (16, 9, 5, 342), (16, 9, 6, 342), (16, 9, 7, 342), (16, 9, 8, 265),
   (16, 10, 0, 287), (16, 10, 1, 287), (16, 10, 2, 287), (16, 10, 3, 287), (16, 10, 4, 287),
   (16, 10, 5, 287), (16, 10, 6, 287), (16, 10, 7, 287), (16, 10, 8, 287), (16, 10, 9, 214),
   (16, 11, 0, 228), (16, 11, 1, 228), (16, 11, 2, 228), (16, 11, 3, 228), (16, 11, 4, 228),
   (16, 11, 5, 228), (16, 11, 6, 228), (16, 11, 7, 228), (16, 11, 8, 228), (16, 11, 9, 228),
   (16, 11, 10, 159), (16, 12, 0, 168), (16, 12, 1, 168), (16, 12, 2, 168), (16, 12, 3, 168),
   (16, 12, 4, 168), (16, 12, 5, 168), (16, 12, 6, 168), (16, 12, 7, 168), (16, 12, 8, 168),
   (16, 12, 9, 168), (16, 12, 10, 168), (16, 12, 11, 100), (16, 13, 0, 109), (16, 13, 1, 109),
   (16, 13, 2, 109), (16, 13, 3, 109), (16, 13, 4, 109), (16, 13, 5, 109), (16, 13, 6, 109),
   (16, 13, 7, 109), (16, 13, 8, 109), (16, 13, 9, 109), (16, 13, 10, 109), (16, 13, 11, 85),
   (16, 13, 12, 40), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 38), (16, 14, 7, 36), (16, 14, 8, 33),
   (16, 14, 9, 30), (16, 14, 10, 25), (16, 14, 11, 17), (16, 14, 12, 5)]

theorem tableRppW_16_13_4_pass :
    ∀ e ∈ tableRppW_16_13_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 29/8`, `M = 512`. -/
def tableRppW_16_29_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 506), (16, 4, 1, 506), (16, 4, 2, 506), (16, 4, 3, 381),
   (16, 5, 0, 490), (16, 5, 1, 490), (16, 5, 2, 490), (16, 5, 3, 490), (16, 5, 4, 378),
   (16, 6, 0, 467), (16, 6, 1, 467), (16, 6, 2, 467), (16, 6, 3, 467), (16, 6, 4, 467),
   (16, 6, 5, 362), (16, 7, 0, 432), (16, 7, 1, 432), (16, 7, 2, 432), (16, 7, 3, 432),
   (16, 7, 4, 432), (16, 7, 5, 432), (16, 7, 6, 339), (16, 8, 0, 388), (16, 8, 1, 388),
   (16, 8, 2, 388), (16, 8, 3, 388), (16, 8, 4, 388), (16, 8, 5, 388), (16, 8, 6, 388),
   (16, 8, 7, 304), (16, 9, 0, 338), (16, 9, 1, 338), (16, 9, 2, 338), (16, 9, 3, 338),
   (16, 9, 4, 338), (16, 9, 5, 338), (16, 9, 6, 338), (16, 9, 7, 338), (16, 9, 8, 260),
   (16, 10, 0, 283), (16, 10, 1, 283), (16, 10, 2, 283), (16, 10, 3, 283), (16, 10, 4, 283),
   (16, 10, 5, 283), (16, 10, 6, 283), (16, 10, 7, 283), (16, 10, 8, 283), (16, 10, 9, 210),
   (16, 11, 0, 224), (16, 11, 1, 224), (16, 11, 2, 224), (16, 11, 3, 224), (16, 11, 4, 224),
   (16, 11, 5, 224), (16, 11, 6, 224), (16, 11, 7, 224), (16, 11, 8, 224), (16, 11, 9, 224),
   (16, 11, 10, 155), (16, 12, 0, 165), (16, 12, 1, 165), (16, 12, 2, 165), (16, 12, 3, 165),
   (16, 12, 4, 165), (16, 12, 5, 165), (16, 12, 6, 165), (16, 12, 7, 165), (16, 12, 8, 165),
   (16, 12, 9, 165), (16, 12, 10, 165), (16, 12, 11, 96), (16, 13, 0, 107), (16, 13, 1, 107),
   (16, 13, 2, 107), (16, 13, 3, 107), (16, 13, 4, 107), (16, 13, 5, 107), (16, 13, 6, 107),
   (16, 13, 7, 107), (16, 13, 8, 107), (16, 13, 9, 107), (16, 13, 10, 107), (16, 13, 11, 83),
   (16, 13, 12, 37), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 38), (16, 14, 6, 37), (16, 14, 7, 35), (16, 14, 8, 32),
   (16, 14, 9, 28), (16, 14, 10, 23), (16, 14, 11, 15), (16, 14, 12, 3)]

theorem tableRppW_16_29_8_pass :
    ∀ e ∈ tableRppW_16_29_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 65/16`, `M = 512`. -/
def tableRppW_16_65_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 506), (16, 4, 1, 506), (16, 4, 2, 506), (16, 4, 3, 381),
   (16, 5, 0, 487), (16, 5, 1, 487), (16, 5, 2, 487), (16, 5, 3, 487), (16, 5, 4, 378),
   (16, 6, 0, 461), (16, 6, 1, 461), (16, 6, 2, 461), (16, 6, 3, 461), (16, 6, 4, 461),
   (16, 6, 5, 359), (16, 7, 0, 427), (16, 7, 1, 427), (16, 7, 2, 427), (16, 7, 3, 427),
   (16, 7, 4, 427), (16, 7, 5, 427), (16, 7, 6, 333), (16, 8, 0, 384), (16, 8, 1, 384),
   (16, 8, 2, 384), (16, 8, 3, 384), (16, 8, 4, 384), (16, 8, 5, 384), (16, 8, 6, 384),
   (16, 8, 7, 299), (16, 9, 0, 334), (16, 9, 1, 334), (16, 9, 2, 334), (16, 9, 3, 334),
   (16, 9, 4, 334), (16, 9, 5, 334), (16, 9, 6, 334), (16, 9, 7, 334), (16, 9, 8, 256),
   (16, 10, 0, 279), (16, 10, 1, 279), (16, 10, 2, 279), (16, 10, 3, 279), (16, 10, 4, 279),
   (16, 10, 5, 279), (16, 10, 6, 279), (16, 10, 7, 279), (16, 10, 8, 279), (16, 10, 9, 206),
   (16, 11, 0, 221), (16, 11, 1, 221), (16, 11, 2, 221), (16, 11, 3, 221), (16, 11, 4, 221),
   (16, 11, 5, 221), (16, 11, 6, 221), (16, 11, 7, 221), (16, 11, 8, 221), (16, 11, 9, 221),
   (16, 11, 10, 151), (16, 12, 0, 162), (16, 12, 1, 162), (16, 12, 2, 162), (16, 12, 3, 162),
   (16, 12, 4, 162), (16, 12, 5, 162), (16, 12, 6, 162), (16, 12, 7, 162), (16, 12, 8, 162),
   (16, 12, 9, 162), (16, 12, 10, 162), (16, 12, 11, 93), (16, 13, 0, 104), (16, 13, 1, 104),
   (16, 13, 2, 104), (16, 13, 3, 104), (16, 13, 4, 104), (16, 13, 5, 104), (16, 13, 6, 104),
   (16, 13, 7, 104), (16, 13, 8, 104), (16, 13, 9, 104), (16, 13, 10, 104), (16, 13, 11, 80),
   (16, 13, 12, 34), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 38), (16, 14, 5, 37), (16, 14, 6, 35), (16, 14, 7, 33), (16, 14, 8, 30),
   (16, 14, 9, 26), (16, 14, 10, 21), (16, 14, 11, 13), (16, 14, 12, 1)]

theorem tableRppW_16_65_16_pass :
    ∀ e ∈ tableRppW_16_65_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 9/2`, `M = 512`. -/
def tableRppW_16_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 506), (16, 4, 1, 506), (16, 4, 2, 506), (16, 4, 3, 381),
   (16, 5, 0, 487), (16, 5, 1, 487), (16, 5, 2, 487), (16, 5, 3, 487), (16, 5, 4, 378),
   (16, 6, 0, 457), (16, 6, 1, 457), (16, 6, 2, 457), (16, 6, 3, 457), (16, 6, 4, 457),
   (16, 6, 5, 359), (16, 7, 0, 422), (16, 7, 1, 422), (16, 7, 2, 422), (16, 7, 3, 422),
   (16, 7, 4, 422), (16, 7, 5, 422), (16, 7, 6, 329), (16, 8, 0, 379), (16, 8, 1, 379),
   (16, 8, 2, 379), (16, 8, 3, 379), (16, 8, 4, 379), (16, 8, 5, 379), (16, 8, 6, 379),
   (16, 8, 7, 294), (16, 9, 0, 330), (16, 9, 1, 330), (16, 9, 2, 330), (16, 9, 3, 330),
   (16, 9, 4, 330), (16, 9, 5, 330), (16, 9, 6, 330), (16, 9, 7, 330), (16, 9, 8, 251),
   (16, 10, 0, 275), (16, 10, 1, 275), (16, 10, 2, 275), (16, 10, 3, 275), (16, 10, 4, 275),
   (16, 10, 5, 275), (16, 10, 6, 275), (16, 10, 7, 275), (16, 10, 8, 275), (16, 10, 9, 202),
   (16, 11, 0, 218), (16, 11, 1, 218), (16, 11, 2, 218), (16, 11, 3, 218), (16, 11, 4, 218),
   (16, 11, 5, 218), (16, 11, 6, 218), (16, 11, 7, 218), (16, 11, 8, 218), (16, 11, 9, 218),
   (16, 11, 10, 147), (16, 12, 0, 159), (16, 12, 1, 159), (16, 12, 2, 159), (16, 12, 3, 159),
   (16, 12, 4, 159), (16, 12, 5, 159), (16, 12, 6, 159), (16, 12, 7, 159), (16, 12, 8, 159),
   (16, 12, 9, 159), (16, 12, 10, 159), (16, 12, 11, 90), (16, 13, 0, 102), (16, 13, 1, 102),
   (16, 13, 2, 102), (16, 13, 3, 102), (16, 13, 4, 102), (16, 13, 5, 102), (16, 13, 6, 102),
   (16, 13, 7, 102), (16, 13, 8, 102), (16, 13, 9, 102), (16, 13, 10, 102), (16, 13, 11, 78),
   (16, 13, 12, 31), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 38),
   (16, 14, 4, 37), (16, 14, 5, 35), (16, 14, 6, 34), (16, 14, 7, 31), (16, 14, 8, 29),
   (16, 14, 9, 25), (16, 14, 10, 20), (16, 14, 11, 12)]

theorem tableRppW_16_9_2_pass :
    ∀ e ∈ tableRppW_16_9_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 81/16`, `M = 512`. -/
def tableRppW_16_81_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 506), (16, 4, 1, 506), (16, 4, 2, 506), (16, 4, 3, 381),
   (16, 5, 0, 487), (16, 5, 1, 487), (16, 5, 2, 487), (16, 5, 3, 487), (16, 5, 4, 378),
   (16, 6, 0, 456), (16, 6, 1, 456), (16, 6, 2, 456), (16, 6, 3, 456), (16, 6, 4, 456),
   (16, 6, 5, 359), (16, 7, 0, 418), (16, 7, 1, 418), (16, 7, 2, 418), (16, 7, 3, 418),
   (16, 7, 4, 418), (16, 7, 5, 418), (16, 7, 6, 328), (16, 8, 0, 375), (16, 8, 1, 375),
   (16, 8, 2, 375), (16, 8, 3, 375), (16, 8, 4, 375), (16, 8, 5, 375), (16, 8, 6, 375),
   (16, 8, 7, 290), (16, 9, 0, 326), (16, 9, 1, 326), (16, 9, 2, 326), (16, 9, 3, 326),
   (16, 9, 4, 326), (16, 9, 5, 326), (16, 9, 6, 326), (16, 9, 7, 326), (16, 9, 8, 247),
   (16, 10, 0, 272), (16, 10, 1, 272), (16, 10, 2, 272), (16, 10, 3, 272), (16, 10, 4, 272),
   (16, 10, 5, 272), (16, 10, 6, 272), (16, 10, 7, 272), (16, 10, 8, 272), (16, 10, 9, 198),
   (16, 11, 0, 215), (16, 11, 1, 215), (16, 11, 2, 215), (16, 11, 3, 215), (16, 11, 4, 215),
   (16, 11, 5, 215), (16, 11, 6, 215), (16, 11, 7, 215), (16, 11, 8, 215), (16, 11, 9, 215),
   (16, 11, 10, 144), (16, 12, 0, 157), (16, 12, 1, 157), (16, 12, 2, 157), (16, 12, 3, 157),
   (16, 12, 4, 157), (16, 12, 5, 157), (16, 12, 6, 157), (16, 12, 7, 157), (16, 12, 8, 157),
   (16, 12, 9, 157), (16, 12, 10, 157), (16, 12, 11, 87), (16, 13, 0, 100), (16, 13, 1, 100),
   (16, 13, 2, 100), (16, 13, 3, 100), (16, 13, 4, 100), (16, 13, 5, 100), (16, 13, 6, 100),
   (16, 13, 7, 100), (16, 13, 8, 100), (16, 13, 9, 100), (16, 13, 10, 100), (16, 13, 11, 76),
   (16, 13, 12, 29), (16, 14, 0, 36), (16, 14, 1, 38), (16, 14, 2, 38), (16, 14, 3, 37),
   (16, 14, 4, 36), (16, 14, 5, 34), (16, 14, 6, 32), (16, 14, 7, 30), (16, 14, 8, 27),
   (16, 14, 9, 23), (16, 14, 10, 18), (16, 14, 11, 10)]

theorem tableRppW_16_81_16_pass :
    ∀ e ∈ tableRppW_16_81_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 16`, `W_hi = 8/1`, `M = 512`. -/
def tableRppW_16_8_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 198), (16, 2, 0, 492), (16, 2, 1, 310), (16, 3, 0, 509), (16, 3, 1, 509),
   (16, 3, 2, 364), (16, 4, 0, 506), (16, 4, 1, 506), (16, 4, 2, 506), (16, 4, 3, 381),
   (16, 5, 0, 487), (16, 5, 1, 487), (16, 5, 2, 487), (16, 5, 3, 487), (16, 5, 4, 378),
   (16, 6, 0, 456), (16, 6, 1, 456), (16, 6, 2, 456), (16, 6, 3, 456), (16, 6, 4, 456),
   (16, 6, 5, 359), (16, 7, 0, 417), (16, 7, 1, 417), (16, 7, 2, 417), (16, 7, 3, 417),
   (16, 7, 4, 417), (16, 7, 5, 417), (16, 7, 6, 328), (16, 8, 0, 370), (16, 8, 1, 370),
   (16, 8, 2, 370), (16, 8, 3, 370), (16, 8, 4, 370), (16, 8, 5, 370), (16, 8, 6, 370),
   (16, 8, 7, 289), (16, 9, 0, 319), (16, 9, 1, 319), (16, 9, 2, 319), (16, 9, 3, 319),
   (16, 9, 4, 319), (16, 9, 5, 319), (16, 9, 6, 319), (16, 9, 7, 319), (16, 9, 8, 242),
   (16, 10, 0, 264), (16, 10, 1, 264), (16, 10, 2, 264), (16, 10, 3, 264), (16, 10, 4, 264),
   (16, 10, 5, 264), (16, 10, 6, 264), (16, 10, 7, 264), (16, 10, 8, 264), (16, 10, 9, 191),
   (16, 11, 0, 207), (16, 11, 1, 207), (16, 11, 2, 207), (16, 11, 3, 207), (16, 11, 4, 207),
   (16, 11, 5, 207), (16, 11, 6, 207), (16, 11, 7, 207), (16, 11, 8, 207), (16, 11, 9, 207),
   (16, 11, 10, 136), (16, 12, 0, 149), (16, 12, 1, 149), (16, 12, 2, 149), (16, 12, 3, 149),
   (16, 12, 4, 149), (16, 12, 5, 149), (16, 12, 6, 149), (16, 12, 7, 149), (16, 12, 8, 149),
   (16, 12, 9, 149), (16, 12, 10, 149), (16, 12, 11, 79), (16, 13, 0, 95), (16, 13, 1, 95),
   (16, 13, 2, 95), (16, 13, 3, 95), (16, 13, 4, 95), (16, 13, 5, 95), (16, 13, 6, 95),
   (16, 13, 7, 95), (16, 13, 8, 95), (16, 13, 9, 95), (16, 13, 10, 95), (16, 13, 11, 70),
   (16, 13, 12, 21), (16, 14, 0, 36), (16, 14, 1, 36), (16, 14, 2, 35), (16, 14, 3, 34),
   (16, 14, 4, 32), (16, 14, 5, 31), (16, 14, 6, 29), (16, 14, 7, 26), (16, 14, 8, 23),
   (16, 14, 9, 19), (16, 14, 10, 14), (16, 14, 11, 6)]

theorem tableRppW_16_8_1_pass :
    ∀ e ∈ tableRppW_16_8_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((8 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 16..16`, `M = 512`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (16, (25 : ℚ) / 16, tableRppW_16_25_16),
  (16, (13 : ℚ) / 8, tableRppW_16_13_8),
  (16, (27 : ℚ) / 16, tableRppW_16_27_16),
  (16, (7 : ℚ) / 4, tableRppW_16_7_4),
  (16, (15 : ℚ) / 8, tableRppW_16_15_8),
  (16, (2 : ℚ), tableRppW_16_2_1),
  (16, (17 : ℚ) / 8, tableRppW_16_17_8),
  (16, (37 : ℚ) / 16, tableRppW_16_37_16),
  (16, (41 : ℚ) / 16, tableRppW_16_41_16),
  (16, (45 : ℚ) / 16, tableRppW_16_45_16),
  (16, (23 : ℚ) / 8, tableRppW_16_23_8),
  (16, (47 : ℚ) / 16, tableRppW_16_47_16),
  (16, (3 : ℚ), tableRppW_16_3_1),
  (16, (49 : ℚ) / 16, tableRppW_16_49_16),
  (16, (25 : ℚ) / 8, tableRppW_16_25_8),
  (16, (13 : ℚ) / 4, tableRppW_16_13_4),
  (16, (29 : ℚ) / 8, tableRppW_16_29_8),
  (16, (65 : ℚ) / 16, tableRppW_16_65_16),
  (16, (9 : ℚ) / 2, tableRppW_16_9_2),
  (16, (81 : ℚ) / 16, tableRppW_16_81_16),
  (16, (8 : ℚ), tableRppW_16_8_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 128 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_16_25_16_pass e he
  · exact tableRppW_16_13_8_pass e he
  · exact tableRppW_16_27_16_pass e he
  · exact tableRppW_16_7_4_pass e he
  · exact tableRppW_16_15_8_pass e he
  · exact tableRppW_16_2_1_pass e he
  · exact tableRppW_16_17_8_pass e he
  · exact tableRppW_16_37_16_pass e he
  · exact tableRppW_16_41_16_pass e he
  · exact tableRppW_16_45_16_pass e he
  · exact tableRppW_16_23_8_pass e he
  · exact tableRppW_16_47_16_pass e he
  · exact tableRppW_16_3_1_pass e he
  · exact tableRppW_16_49_16_pass e he
  · exact tableRppW_16_25_8_pass e he
  · exact tableRppW_16_13_4_pass e he
  · exact tableRppW_16_29_8_pass e he
  · exact tableRppW_16_65_16_pass e he
  · exact tableRppW_16_9_2_pass e he
  · exact tableRppW_16_81_16_pass e he
  · exact tableRppW_16_8_1_pass e he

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

end LonelyRunner.BudgetTablesW16
