module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 15..15`, `Q = 128`, `ρmin = 2`, `M = 512`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 128 2 n j s a 512 W_hi` shifts across `n = 15..15` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQ` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW15

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 15`) -/

def certRowsW_15_27_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 2, 0, 463)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c0_pass :
    ∀ e ∈ certRowsW_15_27_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 486), (15, 3, 1, 486), (15, 3, 2, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c1_pass :
    ∀ e ∈ certRowsW_15_27_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 490), (15, 4, 1, 490), (15, 4, 2, 490), (15, 4, 3, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c2_pass :
    ∀ e ∈ certRowsW_15_27_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 476), (15, 5, 1, 476), (15, 5, 2, 476), (15, 5, 3, 476), (15, 5, 4, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c3_pass :
    ∀ e ∈ certRowsW_15_27_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 447), (15, 6, 1, 447), (15, 6, 2, 447), (15, 6, 3, 447), (15, 6, 4, 447),
   (15, 6, 5, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c4_pass :
    ∀ e ∈ certRowsW_15_27_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 408), (15, 7, 1, 408), (15, 7, 2, 408), (15, 7, 3, 408), (15, 7, 4, 408),
   (15, 7, 5, 408), (15, 7, 6, 319)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c5_pass :
    ∀ e ∈ certRowsW_15_27_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 360), (15, 8, 1, 360), (15, 8, 2, 360), (15, 8, 3, 360), (15, 8, 4, 360),
   (15, 8, 5, 360), (15, 8, 6, 360), (15, 8, 7, 280)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c6_pass :
    ∀ e ∈ certRowsW_15_27_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 306), (15, 9, 1, 306), (15, 9, 2, 306), (15, 9, 3, 306), (15, 9, 4, 306),
   (15, 9, 5, 306), (15, 9, 6, 306), (15, 9, 7, 306), (15, 9, 8, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c7_pass :
    ∀ e ∈ certRowsW_15_27_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 247), (15, 10, 1, 247), (15, 10, 2, 247), (15, 10, 3, 247), (15, 10, 4, 247),
   (15, 10, 5, 247), (15, 10, 6, 247), (15, 10, 7, 247), (15, 10, 8, 247), (15, 10, 9, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c8_pass :
    ∀ e ∈ certRowsW_15_27_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 186), (15, 11, 1, 186), (15, 11, 2, 186), (15, 11, 3, 186), (15, 11, 4, 186),
   (15, 11, 5, 186), (15, 11, 6, 186), (15, 11, 7, 186), (15, 11, 8, 186), (15, 11, 9, 186),
   (15, 11, 10, 119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c9_pass :
    ∀ e ∈ certRowsW_15_27_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 124), (15, 12, 1, 124), (15, 12, 2, 124), (15, 12, 3, 124), (15, 12, 4, 124),
   (15, 12, 5, 124), (15, 12, 6, 124), (15, 12, 7, 124), (15, 12, 8, 124), (15, 12, 9, 124),
   (15, 12, 10, 102), (15, 12, 11, 58)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c10_pass :
    ∀ e ∈ certRowsW_15_27_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_27_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 9, 38), (15, 13, 10, 31), (15, 13, 11, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_27_16_c11_pass :
    ∀ e ∈ certRowsW_15_27_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_27_16_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 483), (15, 3, 1, 483)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c0_pass :
    ∀ e ∈ certRowsW_15_29_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 487), (15, 4, 1, 487), (15, 4, 2, 487), (15, 4, 3, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c1_pass :
    ∀ e ∈ certRowsW_15_29_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 473), (15, 5, 1, 473), (15, 5, 2, 473), (15, 5, 3, 473), (15, 5, 4, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c2_pass :
    ∀ e ∈ certRowsW_15_29_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 445), (15, 6, 1, 445), (15, 6, 2, 445), (15, 6, 3, 445), (15, 6, 4, 445),
   (15, 6, 5, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c3_pass :
    ∀ e ∈ certRowsW_15_29_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 405), (15, 7, 1, 405), (15, 7, 2, 405), (15, 7, 3, 405), (15, 7, 4, 405),
   (15, 7, 5, 405), (15, 7, 6, 317)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c4_pass :
    ∀ e ∈ certRowsW_15_29_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 358), (15, 8, 1, 358), (15, 8, 2, 358), (15, 8, 3, 358), (15, 8, 4, 358),
   (15, 8, 5, 358), (15, 8, 6, 358), (15, 8, 7, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c5_pass :
    ∀ e ∈ certRowsW_15_29_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 303), (15, 9, 1, 303), (15, 9, 2, 303), (15, 9, 3, 303), (15, 9, 4, 303),
   (15, 9, 5, 303), (15, 9, 6, 303), (15, 9, 7, 303), (15, 9, 8, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c6_pass :
    ∀ e ∈ certRowsW_15_29_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 245), (15, 10, 1, 245), (15, 10, 2, 245), (15, 10, 3, 245), (15, 10, 4, 245),
   (15, 10, 5, 245), (15, 10, 6, 245), (15, 10, 7, 245), (15, 10, 8, 245), (15, 10, 9, 175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c7_pass :
    ∀ e ∈ certRowsW_15_29_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 183), (15, 11, 1, 183), (15, 11, 2, 183), (15, 11, 3, 183), (15, 11, 4, 183),
   (15, 11, 5, 183), (15, 11, 6, 183), (15, 11, 7, 183), (15, 11, 8, 183), (15, 11, 9, 183),
   (15, 11, 10, 117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c8_pass :
    ∀ e ∈ certRowsW_15_29_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 10, 100), (15, 12, 11, 55)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c9_pass :
    ∀ e ∈ certRowsW_15_29_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_29_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 9, 37), (15, 13, 11, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_29_16_c10_pass :
    ∀ e ∈ certRowsW_15_29_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_29_16_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_15_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 482), (15, 3, 1, 482)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c0_pass :
    ∀ e ∈ certRowsW_15_15_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 486), (15, 4, 1, 486), (15, 4, 2, 486), (15, 4, 3, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c1_pass :
    ∀ e ∈ certRowsW_15_15_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 472), (15, 5, 1, 472), (15, 5, 2, 472), (15, 5, 3, 472), (15, 5, 4, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c2_pass :
    ∀ e ∈ certRowsW_15_15_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 443), (15, 6, 1, 443), (15, 6, 2, 443), (15, 6, 3, 443), (15, 6, 4, 443),
   (15, 6, 5, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c3_pass :
    ∀ e ∈ certRowsW_15_15_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 404), (15, 7, 1, 404), (15, 7, 2, 404), (15, 7, 3, 404), (15, 7, 4, 404),
   (15, 7, 5, 404), (15, 7, 6, 315)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c4_pass :
    ∀ e ∈ certRowsW_15_15_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 356), (15, 8, 1, 356), (15, 8, 2, 356), (15, 8, 3, 356), (15, 8, 4, 356),
   (15, 8, 5, 356), (15, 8, 6, 356), (15, 8, 7, 276)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c5_pass :
    ∀ e ∈ certRowsW_15_15_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 302), (15, 9, 1, 302), (15, 9, 2, 302), (15, 9, 3, 302), (15, 9, 4, 302),
   (15, 9, 5, 302), (15, 9, 6, 302), (15, 9, 7, 302), (15, 9, 8, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c6_pass :
    ∀ e ∈ certRowsW_15_15_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 243), (15, 10, 1, 243), (15, 10, 2, 243), (15, 10, 3, 243), (15, 10, 4, 243),
   (15, 10, 5, 243), (15, 10, 6, 243), (15, 10, 7, 243), (15, 10, 8, 243), (15, 10, 9, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c7_pass :
    ∀ e ∈ certRowsW_15_15_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 182), (15, 11, 1, 182), (15, 11, 2, 182), (15, 11, 3, 182), (15, 11, 4, 182),
   (15, 11, 5, 182), (15, 11, 6, 182), (15, 11, 7, 182), (15, 11, 8, 182), (15, 11, 9, 182),
   (15, 11, 10, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c8_pass :
    ∀ e ∈ certRowsW_15_15_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 122), (15, 12, 1, 122), (15, 12, 2, 122), (15, 12, 3, 122), (15, 12, 4, 122),
   (15, 12, 5, 122), (15, 12, 6, 122), (15, 12, 7, 122), (15, 12, 8, 122), (15, 12, 9, 122),
   (15, 12, 10, 99), (15, 12, 11, 54)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c9_pass :
    ∀ e ∈ certRowsW_15_15_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 9, 36), (15, 13, 10, 29), (15, 13, 11, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_8_c10_pass :
    ∀ e ∈ certRowsW_15_15_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_31_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 481), (15, 3, 1, 481)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c0_pass :
    ∀ e ∈ certRowsW_15_31_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 484), (15, 4, 1, 484), (15, 4, 2, 484), (15, 4, 3, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c1_pass :
    ∀ e ∈ certRowsW_15_31_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 470), (15, 5, 1, 470), (15, 5, 2, 470), (15, 5, 3, 470), (15, 5, 4, 356)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c2_pass :
    ∀ e ∈ certRowsW_15_31_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 442), (15, 6, 1, 442), (15, 6, 2, 442), (15, 6, 3, 442), (15, 6, 4, 442),
   (15, 6, 5, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c3_pass :
    ∀ e ∈ certRowsW_15_31_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 403), (15, 7, 1, 403), (15, 7, 2, 403), (15, 7, 3, 403), (15, 7, 4, 403),
   (15, 7, 5, 403), (15, 7, 6, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c4_pass :
    ∀ e ∈ certRowsW_15_31_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 355), (15, 8, 1, 355), (15, 8, 2, 355), (15, 8, 3, 355), (15, 8, 4, 355),
   (15, 8, 5, 355), (15, 8, 6, 355), (15, 8, 7, 275)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c5_pass :
    ∀ e ∈ certRowsW_15_31_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 301), (15, 9, 1, 301), (15, 9, 2, 301), (15, 9, 3, 301), (15, 9, 4, 301),
   (15, 9, 5, 301), (15, 9, 6, 301), (15, 9, 7, 301), (15, 9, 8, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c6_pass :
    ∀ e ∈ certRowsW_15_31_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 242), (15, 10, 1, 242), (15, 10, 2, 242), (15, 10, 3, 242), (15, 10, 4, 242),
   (15, 10, 5, 242), (15, 10, 6, 242), (15, 10, 7, 242), (15, 10, 8, 242), (15, 10, 9, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c7_pass :
    ∀ e ∈ certRowsW_15_31_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 10, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c8_pass :
    ∀ e ∈ certRowsW_15_31_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 121), (15, 12, 1, 121), (15, 12, 2, 121), (15, 12, 3, 121), (15, 12, 4, 121),
   (15, 12, 5, 121), (15, 12, 6, 121), (15, 12, 7, 121), (15, 12, 8, 121), (15, 12, 9, 121),
   (15, 12, 10, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c9_pass :
    ∀ e ∈ certRowsW_15_31_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_31_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 9, 35), (15, 13, 10, 28), (15, 13, 11, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_31_16_c10_pass :
    ∀ e ∈ certRowsW_15_31_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_31_16_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_15_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 479), (15, 3, 1, 479)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c0_pass :
    ∀ e ∈ certRowsW_15_2_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 483), (15, 4, 1, 483), (15, 4, 2, 483), (15, 4, 3, 351)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c1_pass :
    ∀ e ∈ certRowsW_15_2_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 469), (15, 5, 1, 469), (15, 5, 2, 469), (15, 5, 3, 469), (15, 5, 4, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c2_pass :
    ∀ e ∈ certRowsW_15_2_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 441), (15, 6, 1, 441), (15, 6, 2, 441), (15, 6, 3, 441), (15, 6, 4, 441),
   (15, 6, 5, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c3_pass :
    ∀ e ∈ certRowsW_15_2_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c3 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 401), (15, 7, 1, 401), (15, 7, 2, 401), (15, 7, 3, 401), (15, 7, 4, 401),
   (15, 7, 5, 401), (15, 7, 6, 313)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c4_pass :
    ∀ e ∈ certRowsW_15_2_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c4 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 354), (15, 8, 1, 354), (15, 8, 2, 354), (15, 8, 3, 354), (15, 8, 4, 354),
   (15, 8, 5, 354), (15, 8, 6, 354), (15, 8, 7, 273)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c5_pass :
    ∀ e ∈ certRowsW_15_2_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c5 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 300), (15, 9, 1, 300), (15, 9, 2, 300), (15, 9, 3, 300), (15, 9, 4, 300),
   (15, 9, 5, 300), (15, 9, 6, 300), (15, 9, 7, 300), (15, 9, 8, 226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c6_pass :
    ∀ e ∈ certRowsW_15_2_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c6 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 241), (15, 10, 1, 241), (15, 10, 2, 241), (15, 10, 3, 241), (15, 10, 4, 241),
   (15, 10, 5, 241), (15, 10, 6, 241), (15, 10, 7, 241), (15, 10, 8, 241), (15, 10, 9, 172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c7_pass :
    ∀ e ∈ certRowsW_15_2_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c7 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 181), (15, 11, 1, 181), (15, 11, 2, 181), (15, 11, 3, 181), (15, 11, 4, 181),
   (15, 11, 5, 181), (15, 11, 6, 181), (15, 11, 7, 181), (15, 11, 8, 181), (15, 11, 9, 181),
   (15, 11, 10, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c8_pass :
    ∀ e ∈ certRowsW_15_2_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c8 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 120), (15, 12, 1, 120), (15, 12, 2, 120), (15, 12, 3, 120), (15, 12, 4, 120),
   (15, 12, 5, 120), (15, 12, 6, 120), (15, 12, 7, 120), (15, 12, 8, 120), (15, 12, 9, 120),
   (15, 12, 10, 97), (15, 12, 11, 53)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_2_1_c9_pass :
    ∀ e ∈ certRowsW_15_2_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c9 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_33_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 478), (15, 3, 1, 478)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c0_pass :
    ∀ e ∈ certRowsW_15_33_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 482), (15, 4, 1, 482), (15, 4, 2, 482), (15, 4, 3, 350)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c1_pass :
    ∀ e ∈ certRowsW_15_33_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 468), (15, 5, 1, 468), (15, 5, 2, 468), (15, 5, 3, 468), (15, 5, 4, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c2_pass :
    ∀ e ∈ certRowsW_15_33_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 439), (15, 6, 1, 439), (15, 6, 2, 439), (15, 6, 3, 439), (15, 6, 4, 439),
   (15, 6, 5, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c3_pass :
    ∀ e ∈ certRowsW_15_33_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 400), (15, 7, 1, 400), (15, 7, 2, 400), (15, 7, 3, 400), (15, 7, 4, 400),
   (15, 7, 5, 400), (15, 7, 6, 311)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c4_pass :
    ∀ e ∈ certRowsW_15_33_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 353), (15, 8, 1, 353), (15, 8, 2, 353), (15, 8, 3, 353), (15, 8, 4, 353),
   (15, 8, 5, 353), (15, 8, 6, 353), (15, 8, 7, 272)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c5_pass :
    ∀ e ∈ certRowsW_15_33_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 299), (15, 9, 1, 299), (15, 9, 2, 299), (15, 9, 3, 299), (15, 9, 4, 299),
   (15, 9, 5, 299), (15, 9, 6, 299), (15, 9, 7, 299), (15, 9, 8, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c6_pass :
    ∀ e ∈ certRowsW_15_33_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 240), (15, 10, 1, 240), (15, 10, 2, 240), (15, 10, 3, 240), (15, 10, 4, 240),
   (15, 10, 5, 240), (15, 10, 6, 240), (15, 10, 7, 240), (15, 10, 8, 240), (15, 10, 9, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c7_pass :
    ∀ e ∈ certRowsW_15_33_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 180), (15, 11, 1, 180), (15, 11, 2, 180), (15, 11, 3, 180), (15, 11, 4, 180),
   (15, 11, 5, 180), (15, 11, 6, 180), (15, 11, 7, 180), (15, 11, 8, 180), (15, 11, 9, 180),
   (15, 11, 10, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c8_pass :
    ∀ e ∈ certRowsW_15_33_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 11, 52)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c9_pass :
    ∀ e ∈ certRowsW_15_33_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_33_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 8, 39), (15, 13, 9, 34), (15, 13, 10, 27), (15, 13, 11, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_33_16_c10_pass :
    ∀ e ∈ certRowsW_15_33_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_33_16_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_15_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 481), (15, 4, 1, 481), (15, 4, 2, 481)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c0_pass :
    ∀ e ∈ certRowsW_15_17_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 467), (15, 5, 1, 467), (15, 5, 2, 467), (15, 5, 3, 467), (15, 5, 4, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c1_pass :
    ∀ e ∈ certRowsW_15_17_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 438), (15, 6, 1, 438), (15, 6, 2, 438), (15, 6, 3, 438), (15, 6, 4, 438),
   (15, 6, 5, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c2_pass :
    ∀ e ∈ certRowsW_15_17_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 399), (15, 7, 1, 399), (15, 7, 2, 399), (15, 7, 3, 399), (15, 7, 4, 399),
   (15, 7, 5, 399), (15, 7, 6, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c3_pass :
    ∀ e ∈ certRowsW_15_17_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 352), (15, 8, 1, 352), (15, 8, 2, 352), (15, 8, 3, 352), (15, 8, 4, 352),
   (15, 8, 5, 352), (15, 8, 6, 352), (15, 8, 7, 271)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c4_pass :
    ∀ e ∈ certRowsW_15_17_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 298), (15, 9, 1, 298), (15, 9, 2, 298), (15, 9, 3, 298), (15, 9, 4, 298),
   (15, 9, 5, 298), (15, 9, 6, 298), (15, 9, 7, 298), (15, 9, 8, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c5_pass :
    ∀ e ∈ certRowsW_15_17_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 239), (15, 10, 1, 239), (15, 10, 2, 239), (15, 10, 3, 239), (15, 10, 4, 239),
   (15, 10, 5, 239), (15, 10, 6, 239), (15, 10, 7, 239), (15, 10, 8, 239), (15, 10, 9, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c6_pass :
    ∀ e ∈ certRowsW_15_17_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 179), (15, 11, 1, 179), (15, 11, 2, 179), (15, 11, 3, 179), (15, 11, 4, 179),
   (15, 11, 5, 179), (15, 11, 6, 179), (15, 11, 7, 179), (15, 11, 8, 179), (15, 11, 9, 179),
   (15, 11, 10, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c7_pass :
    ∀ e ∈ certRowsW_15_17_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 119), (15, 12, 1, 119), (15, 12, 2, 119), (15, 12, 3, 119), (15, 12, 4, 119),
   (15, 12, 5, 119), (15, 12, 6, 119), (15, 12, 7, 119), (15, 12, 8, 119), (15, 12, 9, 119),
   (15, 12, 10, 96), (15, 12, 11, 51)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c8_pass :
    ∀ e ∈ certRowsW_15_17_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_17_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 10, 26), (15, 13, 11, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_17_8_c9_pass :
    ∀ e ∈ certRowsW_15_17_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_35_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 477), (15, 3, 1, 477)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c0_pass :
    ∀ e ∈ certRowsW_15_35_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c0 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 480), (15, 4, 1, 480), (15, 4, 2, 480), (15, 4, 3, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c1_pass :
    ∀ e ∈ certRowsW_15_35_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c1 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 465), (15, 5, 1, 465), (15, 5, 2, 465), (15, 5, 3, 465), (15, 5, 4, 352)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c2_pass :
    ∀ e ∈ certRowsW_15_35_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c2 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 437), (15, 6, 1, 437), (15, 6, 2, 437), (15, 6, 3, 437), (15, 6, 4, 437),
   (15, 6, 5, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c3_pass :
    ∀ e ∈ certRowsW_15_35_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c3 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 398), (15, 7, 1, 398), (15, 7, 2, 398), (15, 7, 3, 398), (15, 7, 4, 398),
   (15, 7, 5, 398), (15, 7, 6, 309)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c4_pass :
    ∀ e ∈ certRowsW_15_35_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c4 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 350), (15, 8, 1, 350), (15, 8, 2, 350), (15, 8, 3, 350), (15, 8, 4, 350),
   (15, 8, 5, 350), (15, 8, 6, 350), (15, 8, 7, 270)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c5_pass :
    ∀ e ∈ certRowsW_15_35_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c5 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 297), (15, 9, 1, 297), (15, 9, 2, 297), (15, 9, 3, 297), (15, 9, 4, 297),
   (15, 9, 5, 297), (15, 9, 6, 297), (15, 9, 7, 297), (15, 9, 8, 222)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c6_pass :
    ∀ e ∈ certRowsW_15_35_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c6 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 238), (15, 10, 1, 238), (15, 10, 2, 238), (15, 10, 3, 238), (15, 10, 4, 238),
   (15, 10, 5, 238), (15, 10, 6, 238), (15, 10, 7, 238), (15, 10, 8, 238), (15, 10, 9, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c7_pass :
    ∀ e ∈ certRowsW_15_35_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c7 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 178), (15, 11, 1, 178), (15, 11, 2, 178), (15, 11, 3, 178), (15, 11, 4, 178),
   (15, 11, 5, 178), (15, 11, 6, 178), (15, 11, 7, 178), (15, 11, 8, 178), (15, 11, 9, 178),
   (15, 11, 10, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c8_pass :
    ∀ e ∈ certRowsW_15_35_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c8 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 118), (15, 12, 1, 118), (15, 12, 2, 118), (15, 12, 3, 118), (15, 12, 4, 118),
   (15, 12, 5, 118), (15, 12, 6, 118), (15, 12, 7, 118), (15, 12, 8, 118), (15, 12, 9, 118),
   (15, 12, 10, 95), (15, 12, 11, 50)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c9_pass :
    ∀ e ∈ certRowsW_15_35_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c9 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_35_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 8, 38), (15, 13, 9, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_35_16_c10_pass :
    ∀ e ∈ certRowsW_15_35_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_35_16_c10 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_15_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 476), (15, 3, 1, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c0_pass :
    ∀ e ∈ certRowsW_15_9_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 479), (15, 4, 1, 479), (15, 4, 2, 479), (15, 4, 3, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c1_pass :
    ∀ e ∈ certRowsW_15_9_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 464), (15, 5, 1, 464), (15, 5, 2, 464), (15, 5, 3, 464), (15, 5, 4, 351)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c2_pass :
    ∀ e ∈ certRowsW_15_9_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 436), (15, 6, 1, 436), (15, 6, 2, 436), (15, 6, 3, 436), (15, 6, 4, 436),
   (15, 6, 5, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c3_pass :
    ∀ e ∈ certRowsW_15_9_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 397), (15, 7, 1, 397), (15, 7, 2, 397), (15, 7, 3, 397), (15, 7, 4, 397),
   (15, 7, 5, 397), (15, 7, 6, 308)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c4_pass :
    ∀ e ∈ certRowsW_15_9_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 349), (15, 8, 1, 349), (15, 8, 2, 349), (15, 8, 3, 349), (15, 8, 4, 349),
   (15, 8, 5, 349), (15, 8, 6, 349), (15, 8, 7, 269)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c5_pass :
    ∀ e ∈ certRowsW_15_9_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 296), (15, 9, 1, 296), (15, 9, 2, 296), (15, 9, 3, 296), (15, 9, 4, 296),
   (15, 9, 5, 296), (15, 9, 6, 296), (15, 9, 7, 296), (15, 9, 8, 221)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c6_pass :
    ∀ e ∈ certRowsW_15_9_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 9, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c7_pass :
    ∀ e ∈ certRowsW_15_9_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 177), (15, 11, 1, 177), (15, 11, 2, 177), (15, 11, 3, 177), (15, 11, 4, 177),
   (15, 11, 5, 177), (15, 11, 6, 177), (15, 11, 7, 177), (15, 11, 8, 177), (15, 11, 9, 177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c8_pass :
    ∀ e ∈ certRowsW_15_9_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 11, 49)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c9_pass :
    ∀ e ∈ certRowsW_15_9_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 8, 37), (15, 13, 10, 25), (15, 13, 11, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_4_c10_pass :
    ∀ e ∈ certRowsW_15_9_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 477), (15, 4, 1, 477), (15, 4, 2, 477)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c0_pass :
    ∀ e ∈ certRowsW_15_37_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 463), (15, 5, 1, 463), (15, 5, 2, 463), (15, 5, 3, 463), (15, 5, 4, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c1_pass :
    ∀ e ∈ certRowsW_15_37_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 435), (15, 6, 1, 435), (15, 6, 2, 435), (15, 6, 3, 435), (15, 6, 4, 435),
   (15, 6, 5, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c2_pass :
    ∀ e ∈ certRowsW_15_37_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 396), (15, 7, 1, 396), (15, 7, 2, 396), (15, 7, 3, 396), (15, 7, 4, 396),
   (15, 7, 5, 396), (15, 7, 6, 307)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c3_pass :
    ∀ e ∈ certRowsW_15_37_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 348), (15, 8, 1, 348), (15, 8, 2, 348), (15, 8, 3, 348), (15, 8, 4, 348),
   (15, 8, 5, 348), (15, 8, 6, 348), (15, 8, 7, 268)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c4_pass :
    ∀ e ∈ certRowsW_15_37_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 295), (15, 9, 1, 295), (15, 9, 2, 295), (15, 9, 3, 295), (15, 9, 4, 295),
   (15, 9, 5, 295), (15, 9, 6, 295), (15, 9, 7, 295), (15, 9, 8, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c5_pass :
    ∀ e ∈ certRowsW_15_37_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 237), (15, 10, 1, 237), (15, 10, 2, 237), (15, 10, 3, 237), (15, 10, 4, 237),
   (15, 10, 5, 237), (15, 10, 6, 237), (15, 10, 7, 237), (15, 10, 8, 237), (15, 10, 9, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c6_pass :
    ∀ e ∈ certRowsW_15_37_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 10, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c7_pass :
    ∀ e ∈ certRowsW_15_37_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 117), (15, 12, 1, 117), (15, 12, 2, 117), (15, 12, 3, 117), (15, 12, 4, 117),
   (15, 12, 5, 117), (15, 12, 6, 117), (15, 12, 7, 117), (15, 12, 8, 117), (15, 12, 9, 117),
   (15, 12, 10, 94)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c8_pass :
    ∀ e ∈ certRowsW_15_37_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_37_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 9, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_37_16_c9_pass :
    ∀ e ∈ certRowsW_15_37_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_37_16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_15_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 475), (15, 3, 1, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c0_pass :
    ∀ e ∈ certRowsW_15_19_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 476), (15, 4, 1, 476), (15, 4, 2, 476), (15, 4, 3, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c1_pass :
    ∀ e ∈ certRowsW_15_19_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 462), (15, 5, 1, 462), (15, 5, 2, 462), (15, 5, 3, 462), (15, 5, 4, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c2_pass :
    ∀ e ∈ certRowsW_15_19_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 434), (15, 6, 1, 434), (15, 6, 2, 434), (15, 6, 3, 434), (15, 6, 4, 434),
   (15, 6, 5, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c3_pass :
    ∀ e ∈ certRowsW_15_19_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 395), (15, 7, 1, 395), (15, 7, 2, 395), (15, 7, 3, 395), (15, 7, 4, 395),
   (15, 7, 5, 395), (15, 7, 6, 306)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c4_pass :
    ∀ e ∈ certRowsW_15_19_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 347), (15, 8, 1, 347), (15, 8, 2, 347), (15, 8, 3, 347), (15, 8, 4, 347),
   (15, 8, 5, 347), (15, 8, 6, 347), (15, 8, 7, 267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c5_pass :
    ∀ e ∈ certRowsW_15_19_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 294), (15, 9, 1, 294), (15, 9, 2, 294), (15, 9, 3, 294), (15, 9, 4, 294),
   (15, 9, 5, 294), (15, 9, 6, 294), (15, 9, 7, 294), (15, 9, 8, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c6_pass :
    ∀ e ∈ certRowsW_15_19_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 236), (15, 10, 1, 236), (15, 10, 2, 236), (15, 10, 3, 236), (15, 10, 4, 236),
   (15, 10, 5, 236), (15, 10, 6, 236), (15, 10, 7, 236), (15, 10, 8, 236), (15, 10, 9, 166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c7_pass :
    ∀ e ∈ certRowsW_15_19_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 176), (15, 11, 1, 176), (15, 11, 2, 176), (15, 11, 3, 176), (15, 11, 4, 176),
   (15, 11, 5, 176), (15, 11, 6, 176), (15, 11, 7, 176), (15, 11, 8, 176), (15, 11, 9, 176),
   (15, 11, 10, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c8_pass :
    ∀ e ∈ certRowsW_15_19_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 116), (15, 12, 1, 116), (15, 12, 2, 116), (15, 12, 3, 116), (15, 12, 4, 116),
   (15, 12, 5, 116), (15, 12, 6, 116), (15, 12, 7, 116), (15, 12, 8, 116), (15, 12, 9, 116),
   (15, 12, 10, 93), (15, 12, 11, 48)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c9_pass :
    ∀ e ∈ certRowsW_15_19_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_19_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 8, 36), (15, 13, 10, 24), (15, 13, 11, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_19_8_c10_pass :
    ∀ e ∈ certRowsW_15_19_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_19_8_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_15_39_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 475), (15, 4, 1, 475), (15, 4, 2, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c0_pass :
    ∀ e ∈ certRowsW_15_39_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 461), (15, 5, 1, 461), (15, 5, 2, 461), (15, 5, 3, 461), (15, 5, 4, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c1_pass :
    ∀ e ∈ certRowsW_15_39_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 433), (15, 6, 1, 433), (15, 6, 2, 433), (15, 6, 3, 433), (15, 6, 4, 433),
   (15, 6, 5, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c2_pass :
    ∀ e ∈ certRowsW_15_39_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 394), (15, 7, 1, 394), (15, 7, 2, 394), (15, 7, 3, 394), (15, 7, 4, 394),
   (15, 7, 5, 394), (15, 7, 6, 305)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c3_pass :
    ∀ e ∈ certRowsW_15_39_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 346), (15, 8, 1, 346), (15, 8, 2, 346), (15, 8, 3, 346), (15, 8, 4, 346),
   (15, 8, 5, 346), (15, 8, 6, 346), (15, 8, 7, 266)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c4_pass :
    ∀ e ∈ certRowsW_15_39_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 293), (15, 9, 1, 293), (15, 9, 2, 293), (15, 9, 3, 293), (15, 9, 4, 293),
   (15, 9, 5, 293), (15, 9, 6, 293), (15, 9, 7, 293), (15, 9, 8, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c5_pass :
    ∀ e ∈ certRowsW_15_39_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 235), (15, 10, 1, 235), (15, 10, 2, 235), (15, 10, 3, 235), (15, 10, 4, 235),
   (15, 10, 5, 235), (15, 10, 6, 235), (15, 10, 7, 235), (15, 10, 8, 235), (15, 10, 9, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c6_pass :
    ∀ e ∈ certRowsW_15_39_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 175), (15, 11, 1, 175), (15, 11, 2, 175), (15, 11, 3, 175), (15, 11, 4, 175),
   (15, 11, 5, 175), (15, 11, 6, 175), (15, 11, 7, 175), (15, 11, 8, 175), (15, 11, 9, 175),
   (15, 11, 10, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c7_pass :
    ∀ e ∈ certRowsW_15_39_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 11, 47)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c8_pass :
    ∀ e ∈ certRowsW_15_39_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_39_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 9, 31), (15, 13, 11, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_39_16_c9_pass :
    ∀ e ∈ certRowsW_15_39_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_39_16_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_15_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 474), (15, 4, 1, 474), (15, 4, 2, 474)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c0_pass :
    ∀ e ∈ certRowsW_15_5_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 460), (15, 5, 1, 460), (15, 5, 2, 460), (15, 5, 3, 460), (15, 5, 4, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c1_pass :
    ∀ e ∈ certRowsW_15_5_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 432), (15, 6, 1, 432), (15, 6, 2, 432), (15, 6, 3, 432), (15, 6, 4, 432),
   (15, 6, 5, 332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c2_pass :
    ∀ e ∈ certRowsW_15_5_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 393), (15, 7, 1, 393), (15, 7, 2, 393), (15, 7, 3, 393), (15, 7, 4, 393),
   (15, 7, 5, 393), (15, 7, 6, 304)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c3_pass :
    ∀ e ∈ certRowsW_15_5_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 345), (15, 8, 1, 345), (15, 8, 2, 345), (15, 8, 3, 345), (15, 8, 4, 345),
   (15, 8, 5, 345), (15, 8, 6, 345), (15, 8, 7, 265)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c4_pass :
    ∀ e ∈ certRowsW_15_5_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 292), (15, 9, 1, 292), (15, 9, 2, 292), (15, 9, 3, 292), (15, 9, 4, 292),
   (15, 9, 5, 292), (15, 9, 6, 292), (15, 9, 7, 292), (15, 9, 8, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c5_pass :
    ∀ e ∈ certRowsW_15_5_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 234), (15, 10, 1, 234), (15, 10, 2, 234), (15, 10, 3, 234), (15, 10, 4, 234),
   (15, 10, 5, 234), (15, 10, 6, 234), (15, 10, 7, 234), (15, 10, 8, 234), (15, 10, 9, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c6_pass :
    ∀ e ∈ certRowsW_15_5_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 174), (15, 11, 1, 174), (15, 11, 2, 174), (15, 11, 3, 174), (15, 11, 4, 174),
   (15, 11, 5, 174), (15, 11, 6, 174), (15, 11, 7, 174), (15, 11, 8, 174), (15, 11, 9, 174),
   (15, 11, 10, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c7_pass :
    ∀ e ∈ certRowsW_15_5_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 115), (15, 12, 1, 115), (15, 12, 2, 115), (15, 12, 3, 115), (15, 12, 4, 115),
   (15, 12, 5, 115), (15, 12, 6, 115), (15, 12, 7, 115), (15, 12, 8, 115), (15, 12, 9, 115),
   (15, 12, 10, 92), (15, 12, 11, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c8_pass :
    ∀ e ∈ certRowsW_15_5_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_5_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 7, 39), (15, 13, 8, 35), (15, 13, 9, 30), (15, 13, 10, 23), (15, 13, 11, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_5_2_c9_pass :
    ∀ e ∈ certRowsW_15_5_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_2_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_15_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 474), (15, 3, 1, 474)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c0_pass :
    ∀ e ∈ certRowsW_15_21_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 472), (15, 4, 1, 472), (15, 4, 2, 472), (15, 4, 3, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c1_pass :
    ∀ e ∈ certRowsW_15_21_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 458), (15, 5, 1, 458), (15, 5, 2, 458), (15, 5, 3, 458), (15, 5, 4, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c2_pass :
    ∀ e ∈ certRowsW_15_21_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 429), (15, 6, 1, 429), (15, 6, 2, 429), (15, 6, 3, 429), (15, 6, 4, 429),
   (15, 6, 5, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c3_pass :
    ∀ e ∈ certRowsW_15_21_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 391), (15, 7, 1, 391), (15, 7, 2, 391), (15, 7, 3, 391), (15, 7, 4, 391),
   (15, 7, 5, 391), (15, 7, 6, 301)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c4_pass :
    ∀ e ∈ certRowsW_15_21_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 343), (15, 8, 1, 343), (15, 8, 2, 343), (15, 8, 3, 343), (15, 8, 4, 343),
   (15, 8, 5, 343), (15, 8, 6, 343), (15, 8, 7, 263)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c5_pass :
    ∀ e ∈ certRowsW_15_21_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 290), (15, 9, 1, 290), (15, 9, 2, 290), (15, 9, 3, 290), (15, 9, 4, 290),
   (15, 9, 5, 290), (15, 9, 6, 290), (15, 9, 7, 290), (15, 9, 8, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c6_pass :
    ∀ e ∈ certRowsW_15_21_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 232), (15, 10, 1, 232), (15, 10, 2, 232), (15, 10, 3, 232), (15, 10, 4, 232),
   (15, 10, 5, 232), (15, 10, 6, 232), (15, 10, 7, 232), (15, 10, 8, 232), (15, 10, 9, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c7_pass :
    ∀ e ∈ certRowsW_15_21_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 173), (15, 11, 1, 173), (15, 11, 2, 173), (15, 11, 3, 173), (15, 11, 4, 173),
   (15, 11, 5, 173), (15, 11, 6, 173), (15, 11, 7, 173), (15, 11, 8, 173), (15, 11, 9, 173),
   (15, 11, 10, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c8_pass :
    ∀ e ∈ certRowsW_15_21_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 114), (15, 12, 1, 114), (15, 12, 2, 114), (15, 12, 3, 114), (15, 12, 4, 114),
   (15, 12, 5, 114), (15, 12, 6, 114), (15, 12, 7, 114), (15, 12, 8, 114), (15, 12, 9, 114),
   (15, 12, 10, 90), (15, 12, 11, 45)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c9_pass :
    ∀ e ∈ certRowsW_15_21_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c9 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_21_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 7, 38), (15, 13, 8, 34), (15, 13, 9, 29), (15, 13, 10, 22), (15, 13, 11, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_21_8_c10_pass :
    ∀ e ∈ certRowsW_15_21_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c10 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 469), (15, 4, 1, 469), (15, 4, 2, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c0_pass :
    ∀ e ∈ certRowsW_15_45_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 455), (15, 5, 1, 455), (15, 5, 2, 455), (15, 5, 3, 455), (15, 5, 4, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c1_pass :
    ∀ e ∈ certRowsW_15_45_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 427), (15, 6, 1, 427), (15, 6, 2, 427), (15, 6, 3, 427), (15, 6, 4, 427),
   (15, 6, 5, 327)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c2_pass :
    ∀ e ∈ certRowsW_15_45_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 388), (15, 7, 1, 388), (15, 7, 2, 388), (15, 7, 3, 388), (15, 7, 4, 388),
   (15, 7, 5, 388), (15, 7, 6, 299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c3_pass :
    ∀ e ∈ certRowsW_15_45_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 341), (15, 8, 1, 341), (15, 8, 2, 341), (15, 8, 3, 341), (15, 8, 4, 341),
   (15, 8, 5, 341), (15, 8, 6, 341), (15, 8, 7, 260)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c4_pass :
    ∀ e ∈ certRowsW_15_45_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 288), (15, 9, 1, 288), (15, 9, 2, 288), (15, 9, 3, 288), (15, 9, 4, 288),
   (15, 9, 5, 288), (15, 9, 6, 288), (15, 9, 7, 288), (15, 9, 8, 213)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c5_pass :
    ∀ e ∈ certRowsW_15_45_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 230), (15, 10, 1, 230), (15, 10, 2, 230), (15, 10, 3, 230), (15, 10, 4, 230),
   (15, 10, 5, 230), (15, 10, 6, 230), (15, 10, 7, 230), (15, 10, 8, 230), (15, 10, 9, 160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c6_pass :
    ∀ e ∈ certRowsW_15_45_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 171), (15, 11, 1, 171), (15, 11, 2, 171), (15, 11, 3, 171), (15, 11, 4, 171),
   (15, 11, 5, 171), (15, 11, 6, 171), (15, 11, 7, 171), (15, 11, 8, 171), (15, 11, 9, 171),
   (15, 11, 10, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c7_pass :
    ∀ e ∈ certRowsW_15_45_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 112), (15, 12, 1, 112), (15, 12, 2, 112), (15, 12, 3, 112), (15, 12, 4, 112),
   (15, 12, 5, 112), (15, 12, 6, 112), (15, 12, 7, 112), (15, 12, 8, 112), (15, 12, 9, 112),
   (15, 12, 10, 89), (15, 12, 11, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c8_pass :
    ∀ e ∈ certRowsW_15_45_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 6, 39), (15, 13, 7, 37), (15, 13, 8, 33), (15, 13, 9, 28), (15, 13, 10, 20),
   (15, 13, 11, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_45_16_c9_pass :
    ∀ e ∈ certRowsW_15_45_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_15_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 465), (15, 4, 1, 465), (15, 4, 2, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c0_pass :
    ∀ e ∈ certRowsW_15_13_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 448), (15, 5, 1, 448), (15, 5, 2, 448), (15, 5, 3, 448), (15, 5, 4, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c1_pass :
    ∀ e ∈ certRowsW_15_13_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 420), (15, 6, 1, 420), (15, 6, 2, 420), (15, 6, 3, 420), (15, 6, 4, 420),
   (15, 6, 5, 320)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c2_pass :
    ∀ e ∈ certRowsW_15_13_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 382), (15, 7, 1, 382), (15, 7, 2, 382), (15, 7, 3, 382), (15, 7, 4, 382),
   (15, 7, 5, 382), (15, 7, 6, 292)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c3_pass :
    ∀ e ∈ certRowsW_15_13_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 335), (15, 8, 1, 335), (15, 8, 2, 335), (15, 8, 3, 335), (15, 8, 4, 335),
   (15, 8, 5, 335), (15, 8, 6, 335), (15, 8, 7, 254)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c4_pass :
    ∀ e ∈ certRowsW_15_13_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 282), (15, 9, 1, 282), (15, 9, 2, 282), (15, 9, 3, 282), (15, 9, 4, 282),
   (15, 9, 5, 282), (15, 9, 6, 282), (15, 9, 7, 282), (15, 9, 8, 207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c5_pass :
    ∀ e ∈ certRowsW_15_13_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 226), (15, 10, 1, 226), (15, 10, 2, 226), (15, 10, 3, 226), (15, 10, 4, 226),
   (15, 10, 5, 226), (15, 10, 6, 226), (15, 10, 7, 226), (15, 10, 8, 226), (15, 10, 9, 154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c6_pass :
    ∀ e ∈ certRowsW_15_13_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 167), (15, 11, 1, 167), (15, 11, 2, 167), (15, 11, 3, 167), (15, 11, 4, 167),
   (15, 11, 5, 167), (15, 11, 6, 167), (15, 11, 7, 167), (15, 11, 8, 167), (15, 11, 9, 167),
   (15, 11, 10, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c7_pass :
    ∀ e ∈ certRowsW_15_13_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 109), (15, 12, 1, 109), (15, 12, 2, 109), (15, 12, 3, 109), (15, 12, 4, 109),
   (15, 12, 5, 109), (15, 12, 6, 109), (15, 12, 7, 109), (15, 12, 8, 109), (15, 12, 9, 109),
   (15, 12, 10, 85), (15, 12, 11, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c8_pass :
    ∀ e ∈ certRowsW_15_13_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 37), (15, 13, 7, 34), (15, 13, 8, 30),
   (15, 13, 9, 25), (15, 13, 10, 18), (15, 13, 11, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_13_4_c9_pass :
    ∀ e ∈ certRowsW_15_13_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_63_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 442), (15, 5, 1, 442), (15, 5, 2, 442), (15, 5, 3, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c0_pass :
    ∀ e ∈ certRowsW_15_63_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c0 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_63_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 412), (15, 6, 1, 412), (15, 6, 2, 412), (15, 6, 3, 412), (15, 6, 4, 412),
   (15, 6, 5, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c1_pass :
    ∀ e ∈ certRowsW_15_63_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c1 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_63_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 374), (15, 7, 1, 374), (15, 7, 2, 374), (15, 7, 3, 374), (15, 7, 4, 374),
   (15, 7, 5, 374), (15, 7, 6, 284)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c2_pass :
    ∀ e ∈ certRowsW_15_63_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c2 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_63_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 328), (15, 8, 1, 328), (15, 8, 2, 328), (15, 8, 3, 328), (15, 8, 4, 328),
   (15, 8, 5, 328), (15, 8, 6, 328), (15, 8, 7, 246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c3_pass :
    ∀ e ∈ certRowsW_15_63_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c3 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_63_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 276), (15, 9, 1, 276), (15, 9, 2, 276), (15, 9, 3, 276), (15, 9, 4, 276),
   (15, 9, 5, 276), (15, 9, 6, 276), (15, 9, 7, 276), (15, 9, 8, 200)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c4_pass :
    ∀ e ∈ certRowsW_15_63_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c4 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_63_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 220), (15, 10, 1, 220), (15, 10, 2, 220), (15, 10, 3, 220), (15, 10, 4, 220),
   (15, 10, 5, 220), (15, 10, 6, 220), (15, 10, 7, 220), (15, 10, 8, 220), (15, 10, 9, 148)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c5_pass :
    ∀ e ∈ certRowsW_15_63_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c5 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_63_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 162), (15, 11, 1, 162), (15, 11, 2, 162), (15, 11, 3, 162), (15, 11, 4, 162),
   (15, 11, 5, 162), (15, 11, 6, 162), (15, 11, 7, 162), (15, 11, 8, 162), (15, 11, 9, 162),
   (15, 11, 10, 92)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c6_pass :
    ∀ e ∈ certRowsW_15_63_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c6 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_63_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 105), (15, 12, 1, 105), (15, 12, 2, 105), (15, 12, 3, 105), (15, 12, 4, 105),
   (15, 12, 5, 105), (15, 12, 6, 105), (15, 12, 7, 105), (15, 12, 8, 105), (15, 12, 9, 105),
   (15, 12, 10, 81), (15, 12, 11, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c7_pass :
    ∀ e ∈ certRowsW_15_63_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c7 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_63_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 3, 39), (15, 13, 4, 38), (15, 13, 5, 36), (15, 13, 6, 34), (15, 13, 7, 31),
   (15, 13, 8, 27), (15, 13, 9, 22), (15, 13, 10, 15), (15, 13, 11, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_63_16_c8_pass :
    ∀ e ∈ certRowsW_15_63_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_63_16_c8 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_15_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 369), (15, 7, 1, 369), (15, 7, 2, 369), (15, 7, 3, 369), (15, 7, 4, 369),
   (15, 7, 5, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_2_c0_pass :
    ∀ e ∈ certRowsW_15_9_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 323), (15, 8, 1, 323), (15, 8, 2, 323), (15, 8, 3, 323), (15, 8, 4, 323),
   (15, 8, 5, 323), (15, 8, 6, 323), (15, 8, 7, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_2_c1_pass :
    ∀ e ∈ certRowsW_15_9_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_9_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 271), (15, 9, 1, 271), (15, 9, 2, 271), (15, 9, 3, 271), (15, 9, 4, 271),
   (15, 9, 5, 271), (15, 9, 6, 271), (15, 9, 7, 271), (15, 9, 8, 195)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_2_c2_pass :
    ∀ e ∈ certRowsW_15_9_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_9_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 216), (15, 10, 1, 216), (15, 10, 2, 216), (15, 10, 3, 216), (15, 10, 4, 216),
   (15, 10, 5, 216), (15, 10, 6, 216), (15, 10, 7, 216), (15, 10, 8, 216), (15, 10, 9, 143)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_2_c3_pass :
    ∀ e ∈ certRowsW_15_9_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_9_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 159), (15, 11, 1, 159), (15, 11, 2, 159), (15, 11, 3, 159), (15, 11, 4, 159),
   (15, 11, 5, 159), (15, 11, 6, 159), (15, 11, 7, 159), (15, 11, 8, 159), (15, 11, 9, 159),
   (15, 11, 10, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_2_c4_pass :
    ∀ e ∈ certRowsW_15_9_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_9_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 103), (15, 12, 1, 103), (15, 12, 2, 103), (15, 12, 3, 103), (15, 12, 4, 103),
   (15, 12, 5, 103), (15, 12, 6, 103), (15, 12, 7, 103), (15, 12, 8, 103), (15, 12, 9, 103),
   (15, 12, 10, 78), (15, 12, 11, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_2_c5_pass :
    ∀ e ∈ certRowsW_15_9_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_9_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 1, 39), (15, 13, 2, 39), (15, 13, 3, 38), (15, 13, 4, 36), (15, 13, 5, 34),
   (15, 13, 6, 32), (15, 13, 7, 29), (15, 13, 8, 26), (15, 13, 9, 20), (15, 13, 10, 13),
   (15, 13, 11, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_9_2_c6_pass :
    ∀ e ∈ certRowsW_15_9_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c0_pass :
    ∀ e ∈ certRowsW_15_15_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 2, 0, 462), (15, 2, 1, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c1_pass :
    ∀ e ∈ certRowsW_15_15_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 473), (15, 3, 1, 473), (15, 3, 2, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c2_pass :
    ∀ e ∈ certRowsW_15_15_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 464), (15, 4, 1, 464), (15, 4, 2, 464), (15, 4, 3, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c3_pass :
    ∀ e ∈ certRowsW_15_15_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 441), (15, 5, 1, 441), (15, 5, 2, 441), (15, 5, 3, 441), (15, 5, 4, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c4_pass :
    ∀ e ∈ certRowsW_15_15_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 407), (15, 6, 1, 407), (15, 6, 2, 407), (15, 6, 3, 407), (15, 6, 4, 407),
   (15, 6, 5, 313)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c5_pass :
    ∀ e ∈ certRowsW_15_15_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 364), (15, 7, 1, 364), (15, 7, 2, 364), (15, 7, 3, 364), (15, 7, 4, 364),
   (15, 7, 5, 364), (15, 7, 6, 279)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c6_pass :
    ∀ e ∈ certRowsW_15_15_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 316), (15, 8, 1, 316), (15, 8, 2, 316), (15, 8, 3, 316), (15, 8, 4, 316),
   (15, 8, 5, 316), (15, 8, 6, 316), (15, 8, 7, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c7_pass :
    ∀ e ∈ certRowsW_15_15_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 262), (15, 9, 1, 262), (15, 9, 2, 262), (15, 9, 3, 262), (15, 9, 4, 262),
   (15, 9, 5, 262), (15, 9, 6, 262), (15, 9, 7, 262), (15, 9, 8, 188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c8_pass :
    ∀ e ∈ certRowsW_15_15_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 207), (15, 10, 1, 207), (15, 10, 2, 207), (15, 10, 3, 207), (15, 10, 4, 207),
   (15, 10, 5, 207), (15, 10, 6, 207), (15, 10, 7, 207), (15, 10, 8, 207), (15, 10, 9, 134)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c9_pass :
    ∀ e ∈ certRowsW_15_15_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 150), (15, 11, 1, 150), (15, 11, 2, 150), (15, 11, 3, 150), (15, 11, 4, 150),
   (15, 11, 5, 150), (15, 11, 6, 150), (15, 11, 7, 150), (15, 11, 8, 150), (15, 11, 9, 150),
   (15, 11, 10, 79)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c10_pass :
    ∀ e ∈ certRowsW_15_15_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 96), (15, 12, 1, 96), (15, 12, 2, 96), (15, 12, 3, 96), (15, 12, 4, 96),
   (15, 12, 5, 96), (15, 12, 6, 96), (15, 12, 7, 96), (15, 12, 8, 96), (15, 12, 9, 96),
   (15, 12, 10, 72), (15, 12, 11, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c11_pass :
    ∀ e ∈ certRowsW_15_15_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 0, 37), (15, 13, 1, 36), (15, 13, 2, 35), (15, 13, 3, 34), (15, 13, 4, 32),
   (15, 13, 5, 30), (15, 13, 6, 28), (15, 13, 7, 25), (15, 13, 8, 21), (15, 13, 9, 15),
   (15, 13, 10, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_15_15_2_c12_pass :
    ∀ e ∈ certRowsW_15_15_2_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certTableW_15 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((27 : ℚ) / 16, certRowsW_15_27_16_c0),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c1),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c2),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c3),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c4),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c5),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c6),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c7),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c8),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c9),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c10),
  ((27 : ℚ) / 16, certRowsW_15_27_16_c11),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c0),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c1),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c2),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c3),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c4),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c5),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c6),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c7),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c8),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c9),
  ((29 : ℚ) / 16, certRowsW_15_29_16_c10),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c2),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c3),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c4),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c5),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c6),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c7),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c8),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c9),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c10),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c0),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c1),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c2),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c3),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c4),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c5),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c6),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c7),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c8),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c9),
  ((31 : ℚ) / 16, certRowsW_15_31_16_c10),
  ((2 : ℚ), certRowsW_15_2_1_c0),
  ((2 : ℚ), certRowsW_15_2_1_c1),
  ((2 : ℚ), certRowsW_15_2_1_c2),
  ((2 : ℚ), certRowsW_15_2_1_c3),
  ((2 : ℚ), certRowsW_15_2_1_c4),
  ((2 : ℚ), certRowsW_15_2_1_c5),
  ((2 : ℚ), certRowsW_15_2_1_c6),
  ((2 : ℚ), certRowsW_15_2_1_c7),
  ((2 : ℚ), certRowsW_15_2_1_c8),
  ((2 : ℚ), certRowsW_15_2_1_c9),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c0),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c1),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c2),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c3),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c4),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c5),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c6),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c7),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c8),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c9),
  ((33 : ℚ) / 16, certRowsW_15_33_16_c10),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c1),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c2),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c3),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c4),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c5),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c6),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c7),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c8),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c9),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c0),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c1),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c2),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c3),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c4),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c5),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c6),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c7),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c8),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c9),
  ((35 : ℚ) / 16, certRowsW_15_35_16_c10),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c1),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c2),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c3),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c4),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c5),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c6),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c7),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c8),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c9),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c10),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c0),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c1),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c2),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c3),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c4),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c5),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c6),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c7),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c8),
  ((37 : ℚ) / 16, certRowsW_15_37_16_c9),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c1),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c2),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c3),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c4),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c5),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c6),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c7),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c8),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c9),
  ((19 : ℚ) / 8, certRowsW_15_19_8_c10),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c0),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c1),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c2),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c3),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c4),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c5),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c6),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c7),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c8),
  ((39 : ℚ) / 16, certRowsW_15_39_16_c9),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c2),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c3),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c4),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c5),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c6),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c7),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c8),
  ((5 : ℚ) / 2, certRowsW_15_5_2_c9),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c0),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c1),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c2),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c3),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c4),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c5),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c6),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c7),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c8),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c9),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c10),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c8),
  ((45 : ℚ) / 16, certRowsW_15_45_16_c9),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c1),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c2),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c3),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c4),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c5),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c6),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c7),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c8),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c9),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c0),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c1),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c2),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c3),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c4),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c5),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c6),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c7),
  ((63 : ℚ) / 16, certRowsW_15_63_16_c8),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c1),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c2),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c3),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c4),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c5),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c6),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c0),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c1),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c2),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c3),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c4),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c5),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c6),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c7),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c8),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c9),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c10),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c11),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c12)
]

theorem certTableW_15_pass :
    ∀ p ∈ certTableW_15, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  unfold certTableW_15 at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_27_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_29_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_31_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_2_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_33_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_17_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_35_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_4_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_37_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_19_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_39_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_5_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_21_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_45_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_13_4_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_63_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_9_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_15_15_2_c12_pass e he
  cases hp

/-! ## Per-Slice Tables (`n = 15`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 27/16`, `M = 512`. -/
def tableRppW_15_27_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 463), (15, 2, 1, 290), (15, 3, 0, 486), (15, 3, 1, 486),
   (15, 3, 2, 335), (15, 4, 0, 490), (15, 4, 1, 490), (15, 4, 2, 490), (15, 4, 3, 358),
   (15, 5, 0, 476), (15, 5, 1, 476), (15, 5, 2, 476), (15, 5, 3, 476), (15, 5, 4, 362),
   (15, 6, 0, 447), (15, 6, 1, 447), (15, 6, 2, 447), (15, 6, 3, 447), (15, 6, 4, 447),
   (15, 6, 5, 348), (15, 7, 0, 408), (15, 7, 1, 408), (15, 7, 2, 408), (15, 7, 3, 408),
   (15, 7, 4, 408), (15, 7, 5, 408), (15, 7, 6, 319), (15, 8, 0, 360), (15, 8, 1, 360),
   (15, 8, 2, 360), (15, 8, 3, 360), (15, 8, 4, 360), (15, 8, 5, 360), (15, 8, 6, 360),
   (15, 8, 7, 280), (15, 9, 0, 306), (15, 9, 1, 306), (15, 9, 2, 306), (15, 9, 3, 306),
   (15, 9, 4, 306), (15, 9, 5, 306), (15, 9, 6, 306), (15, 9, 7, 306), (15, 9, 8, 232),
   (15, 10, 0, 247), (15, 10, 1, 247), (15, 10, 2, 247), (15, 10, 3, 247), (15, 10, 4, 247),
   (15, 10, 5, 247), (15, 10, 6, 247), (15, 10, 7, 247), (15, 10, 8, 247), (15, 10, 9, 178),
   (15, 11, 0, 186), (15, 11, 1, 186), (15, 11, 2, 186), (15, 11, 3, 186), (15, 11, 4, 186),
   (15, 11, 5, 186), (15, 11, 6, 186), (15, 11, 7, 186), (15, 11, 8, 186), (15, 11, 9, 186),
   (15, 11, 10, 119), (15, 12, 0, 124), (15, 12, 1, 124), (15, 12, 2, 124), (15, 12, 3, 124),
   (15, 12, 4, 124), (15, 12, 5, 124), (15, 12, 6, 124), (15, 12, 7, 124), (15, 12, 8, 124),
   (15, 12, 9, 124), (15, 12, 10, 102), (15, 12, 11, 58), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 39), (15, 13, 9, 38), (15, 13, 10, 31), (15, 13, 11, 19)]

theorem tableRppW_15_27_16_pass :
    ∀ e ∈ tableRppW_15_27_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 29/16`, `M = 512`. -/
def tableRppW_15_29_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 483), (15, 3, 1, 483),
   (15, 3, 2, 334), (15, 4, 0, 487), (15, 4, 1, 487), (15, 4, 2, 487), (15, 4, 3, 355),
   (15, 5, 0, 473), (15, 5, 1, 473), (15, 5, 2, 473), (15, 5, 3, 473), (15, 5, 4, 359),
   (15, 6, 0, 445), (15, 6, 1, 445), (15, 6, 2, 445), (15, 6, 3, 445), (15, 6, 4, 445),
   (15, 6, 5, 345), (15, 7, 0, 405), (15, 7, 1, 405), (15, 7, 2, 405), (15, 7, 3, 405),
   (15, 7, 4, 405), (15, 7, 5, 405), (15, 7, 6, 317), (15, 8, 0, 358), (15, 8, 1, 358),
   (15, 8, 2, 358), (15, 8, 3, 358), (15, 8, 4, 358), (15, 8, 5, 358), (15, 8, 6, 358),
   (15, 8, 7, 277), (15, 9, 0, 303), (15, 9, 1, 303), (15, 9, 2, 303), (15, 9, 3, 303),
   (15, 9, 4, 303), (15, 9, 5, 303), (15, 9, 6, 303), (15, 9, 7, 303), (15, 9, 8, 230),
   (15, 10, 0, 245), (15, 10, 1, 245), (15, 10, 2, 245), (15, 10, 3, 245), (15, 10, 4, 245),
   (15, 10, 5, 245), (15, 10, 6, 245), (15, 10, 7, 245), (15, 10, 8, 245), (15, 10, 9, 175),
   (15, 11, 0, 183), (15, 11, 1, 183), (15, 11, 2, 183), (15, 11, 3, 183), (15, 11, 4, 183),
   (15, 11, 5, 183), (15, 11, 6, 183), (15, 11, 7, 183), (15, 11, 8, 183), (15, 11, 9, 183),
   (15, 11, 10, 117), (15, 12, 0, 122), (15, 12, 1, 122), (15, 12, 2, 122), (15, 12, 3, 122),
   (15, 12, 4, 122), (15, 12, 5, 122), (15, 12, 6, 122), (15, 12, 7, 122), (15, 12, 8, 122),
   (15, 12, 9, 122), (15, 12, 10, 100), (15, 12, 11, 55), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 39), (15, 13, 9, 37), (15, 13, 10, 29), (15, 13, 11, 18)]

theorem tableRppW_15_29_16_pass :
    ∀ e ∈ tableRppW_15_29_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 15/8`, `M = 512`. -/
def tableRppW_15_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 482), (15, 3, 1, 482),
   (15, 3, 2, 334), (15, 4, 0, 486), (15, 4, 1, 486), (15, 4, 2, 486), (15, 4, 3, 354),
   (15, 5, 0, 472), (15, 5, 1, 472), (15, 5, 2, 472), (15, 5, 3, 472), (15, 5, 4, 358),
   (15, 6, 0, 443), (15, 6, 1, 443), (15, 6, 2, 443), (15, 6, 3, 443), (15, 6, 4, 443),
   (15, 6, 5, 344), (15, 7, 0, 404), (15, 7, 1, 404), (15, 7, 2, 404), (15, 7, 3, 404),
   (15, 7, 4, 404), (15, 7, 5, 404), (15, 7, 6, 315), (15, 8, 0, 356), (15, 8, 1, 356),
   (15, 8, 2, 356), (15, 8, 3, 356), (15, 8, 4, 356), (15, 8, 5, 356), (15, 8, 6, 356),
   (15, 8, 7, 276), (15, 9, 0, 302), (15, 9, 1, 302), (15, 9, 2, 302), (15, 9, 3, 302),
   (15, 9, 4, 302), (15, 9, 5, 302), (15, 9, 6, 302), (15, 9, 7, 302), (15, 9, 8, 228),
   (15, 10, 0, 243), (15, 10, 1, 243), (15, 10, 2, 243), (15, 10, 3, 243), (15, 10, 4, 243),
   (15, 10, 5, 243), (15, 10, 6, 243), (15, 10, 7, 243), (15, 10, 8, 243), (15, 10, 9, 174),
   (15, 11, 0, 182), (15, 11, 1, 182), (15, 11, 2, 182), (15, 11, 3, 182), (15, 11, 4, 182),
   (15, 11, 5, 182), (15, 11, 6, 182), (15, 11, 7, 182), (15, 11, 8, 182), (15, 11, 9, 182),
   (15, 11, 10, 115), (15, 12, 0, 122), (15, 12, 1, 122), (15, 12, 2, 122), (15, 12, 3, 122),
   (15, 12, 4, 122), (15, 12, 5, 122), (15, 12, 6, 122), (15, 12, 7, 122), (15, 12, 8, 122),
   (15, 12, 9, 122), (15, 12, 10, 99), (15, 12, 11, 54), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 39), (15, 13, 9, 36), (15, 13, 10, 29), (15, 13, 11, 17)]

theorem tableRppW_15_15_8_pass :
    ∀ e ∈ tableRppW_15_15_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 31/16`, `M = 512`. -/
def tableRppW_15_31_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 481), (15, 3, 1, 481),
   (15, 3, 2, 334), (15, 4, 0, 484), (15, 4, 1, 484), (15, 4, 2, 484), (15, 4, 3, 353),
   (15, 5, 0, 470), (15, 5, 1, 470), (15, 5, 2, 470), (15, 5, 3, 470), (15, 5, 4, 356),
   (15, 6, 0, 442), (15, 6, 1, 442), (15, 6, 2, 442), (15, 6, 3, 442), (15, 6, 4, 442),
   (15, 6, 5, 342), (15, 7, 0, 403), (15, 7, 1, 403), (15, 7, 2, 403), (15, 7, 3, 403),
   (15, 7, 4, 403), (15, 7, 5, 403), (15, 7, 6, 314), (15, 8, 0, 355), (15, 8, 1, 355),
   (15, 8, 2, 355), (15, 8, 3, 355), (15, 8, 4, 355), (15, 8, 5, 355), (15, 8, 6, 355),
   (15, 8, 7, 275), (15, 9, 0, 301), (15, 9, 1, 301), (15, 9, 2, 301), (15, 9, 3, 301),
   (15, 9, 4, 301), (15, 9, 5, 301), (15, 9, 6, 301), (15, 9, 7, 301), (15, 9, 8, 227),
   (15, 10, 0, 242), (15, 10, 1, 242), (15, 10, 2, 242), (15, 10, 3, 242), (15, 10, 4, 242),
   (15, 10, 5, 242), (15, 10, 6, 242), (15, 10, 7, 242), (15, 10, 8, 242), (15, 10, 9, 173),
   (15, 11, 0, 181), (15, 11, 1, 181), (15, 11, 2, 181), (15, 11, 3, 181), (15, 11, 4, 181),
   (15, 11, 5, 181), (15, 11, 6, 181), (15, 11, 7, 181), (15, 11, 8, 181), (15, 11, 9, 181),
   (15, 11, 10, 114), (15, 12, 0, 121), (15, 12, 1, 121), (15, 12, 2, 121), (15, 12, 3, 121),
   (15, 12, 4, 121), (15, 12, 5, 121), (15, 12, 6, 121), (15, 12, 7, 121), (15, 12, 8, 121),
   (15, 12, 9, 121), (15, 12, 10, 98), (15, 12, 11, 53), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 39), (15, 13, 9, 35), (15, 13, 10, 28), (15, 13, 11, 16)]

theorem tableRppW_15_31_16_pass :
    ∀ e ∈ tableRppW_15_31_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 2/1`, `M = 512`. -/
def tableRppW_15_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 479), (15, 3, 1, 479),
   (15, 3, 2, 334), (15, 4, 0, 483), (15, 4, 1, 483), (15, 4, 2, 483), (15, 4, 3, 351),
   (15, 5, 0, 469), (15, 5, 1, 469), (15, 5, 2, 469), (15, 5, 3, 469), (15, 5, 4, 355),
   (15, 6, 0, 441), (15, 6, 1, 441), (15, 6, 2, 441), (15, 6, 3, 441), (15, 6, 4, 441),
   (15, 6, 5, 341), (15, 7, 0, 401), (15, 7, 1, 401), (15, 7, 2, 401), (15, 7, 3, 401),
   (15, 7, 4, 401), (15, 7, 5, 401), (15, 7, 6, 313), (15, 8, 0, 354), (15, 8, 1, 354),
   (15, 8, 2, 354), (15, 8, 3, 354), (15, 8, 4, 354), (15, 8, 5, 354), (15, 8, 6, 354),
   (15, 8, 7, 273), (15, 9, 0, 300), (15, 9, 1, 300), (15, 9, 2, 300), (15, 9, 3, 300),
   (15, 9, 4, 300), (15, 9, 5, 300), (15, 9, 6, 300), (15, 9, 7, 300), (15, 9, 8, 226),
   (15, 10, 0, 241), (15, 10, 1, 241), (15, 10, 2, 241), (15, 10, 3, 241), (15, 10, 4, 241),
   (15, 10, 5, 241), (15, 10, 6, 241), (15, 10, 7, 241), (15, 10, 8, 241), (15, 10, 9, 172),
   (15, 11, 0, 181), (15, 11, 1, 181), (15, 11, 2, 181), (15, 11, 3, 181), (15, 11, 4, 181),
   (15, 11, 5, 181), (15, 11, 6, 181), (15, 11, 7, 181), (15, 11, 8, 181), (15, 11, 9, 181),
   (15, 11, 10, 113), (15, 12, 0, 120), (15, 12, 1, 120), (15, 12, 2, 120), (15, 12, 3, 120),
   (15, 12, 4, 120), (15, 12, 5, 120), (15, 12, 6, 120), (15, 12, 7, 120), (15, 12, 8, 120),
   (15, 12, 9, 120), (15, 12, 10, 97), (15, 12, 11, 53), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 39), (15, 13, 9, 34), (15, 13, 10, 27), (15, 13, 11, 15)]

theorem tableRppW_15_2_1_pass :
    ∀ e ∈ tableRppW_15_2_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 33/16`, `M = 512`. -/
def tableRppW_15_33_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 478), (15, 3, 1, 478),
   (15, 3, 2, 334), (15, 4, 0, 482), (15, 4, 1, 482), (15, 4, 2, 482), (15, 4, 3, 350),
   (15, 5, 0, 468), (15, 5, 1, 468), (15, 5, 2, 468), (15, 5, 3, 468), (15, 5, 4, 354),
   (15, 6, 0, 439), (15, 6, 1, 439), (15, 6, 2, 439), (15, 6, 3, 439), (15, 6, 4, 439),
   (15, 6, 5, 340), (15, 7, 0, 400), (15, 7, 1, 400), (15, 7, 2, 400), (15, 7, 3, 400),
   (15, 7, 4, 400), (15, 7, 5, 400), (15, 7, 6, 311), (15, 8, 0, 353), (15, 8, 1, 353),
   (15, 8, 2, 353), (15, 8, 3, 353), (15, 8, 4, 353), (15, 8, 5, 353), (15, 8, 6, 353),
   (15, 8, 7, 272), (15, 9, 0, 299), (15, 9, 1, 299), (15, 9, 2, 299), (15, 9, 3, 299),
   (15, 9, 4, 299), (15, 9, 5, 299), (15, 9, 6, 299), (15, 9, 7, 299), (15, 9, 8, 225),
   (15, 10, 0, 240), (15, 10, 1, 240), (15, 10, 2, 240), (15, 10, 3, 240), (15, 10, 4, 240),
   (15, 10, 5, 240), (15, 10, 6, 240), (15, 10, 7, 240), (15, 10, 8, 240), (15, 10, 9, 171),
   (15, 11, 0, 180), (15, 11, 1, 180), (15, 11, 2, 180), (15, 11, 3, 180), (15, 11, 4, 180),
   (15, 11, 5, 180), (15, 11, 6, 180), (15, 11, 7, 180), (15, 11, 8, 180), (15, 11, 9, 180),
   (15, 11, 10, 112), (15, 12, 0, 119), (15, 12, 1, 119), (15, 12, 2, 119), (15, 12, 3, 119),
   (15, 12, 4, 119), (15, 12, 5, 119), (15, 12, 6, 119), (15, 12, 7, 119), (15, 12, 8, 119),
   (15, 12, 9, 119), (15, 12, 10, 96), (15, 12, 11, 52), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 39), (15, 13, 9, 34), (15, 13, 10, 27), (15, 13, 11, 15)]

theorem tableRppW_15_33_16_pass :
    ∀ e ∈ tableRppW_15_33_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 17/8`, `M = 512`. -/
def tableRppW_15_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 477), (15, 3, 1, 477),
   (15, 3, 2, 334), (15, 4, 0, 481), (15, 4, 1, 481), (15, 4, 2, 481), (15, 4, 3, 349),
   (15, 5, 0, 467), (15, 5, 1, 467), (15, 5, 2, 467), (15, 5, 3, 467), (15, 5, 4, 353),
   (15, 6, 0, 438), (15, 6, 1, 438), (15, 6, 2, 438), (15, 6, 3, 438), (15, 6, 4, 438),
   (15, 6, 5, 339), (15, 7, 0, 399), (15, 7, 1, 399), (15, 7, 2, 399), (15, 7, 3, 399),
   (15, 7, 4, 399), (15, 7, 5, 399), (15, 7, 6, 310), (15, 8, 0, 352), (15, 8, 1, 352),
   (15, 8, 2, 352), (15, 8, 3, 352), (15, 8, 4, 352), (15, 8, 5, 352), (15, 8, 6, 352),
   (15, 8, 7, 271), (15, 9, 0, 298), (15, 9, 1, 298), (15, 9, 2, 298), (15, 9, 3, 298),
   (15, 9, 4, 298), (15, 9, 5, 298), (15, 9, 6, 298), (15, 9, 7, 298), (15, 9, 8, 224),
   (15, 10, 0, 239), (15, 10, 1, 239), (15, 10, 2, 239), (15, 10, 3, 239), (15, 10, 4, 239),
   (15, 10, 5, 239), (15, 10, 6, 239), (15, 10, 7, 239), (15, 10, 8, 239), (15, 10, 9, 170),
   (15, 11, 0, 179), (15, 11, 1, 179), (15, 11, 2, 179), (15, 11, 3, 179), (15, 11, 4, 179),
   (15, 11, 5, 179), (15, 11, 6, 179), (15, 11, 7, 179), (15, 11, 8, 179), (15, 11, 9, 179),
   (15, 11, 10, 111), (15, 12, 0, 119), (15, 12, 1, 119), (15, 12, 2, 119), (15, 12, 3, 119),
   (15, 12, 4, 119), (15, 12, 5, 119), (15, 12, 6, 119), (15, 12, 7, 119), (15, 12, 8, 119),
   (15, 12, 9, 119), (15, 12, 10, 96), (15, 12, 11, 51), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 38), (15, 13, 9, 33), (15, 13, 10, 26), (15, 13, 11, 14)]

theorem tableRppW_15_17_8_pass :
    ∀ e ∈ tableRppW_15_17_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 35/16`, `M = 512`. -/
def tableRppW_15_35_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 477), (15, 3, 1, 477),
   (15, 3, 2, 334), (15, 4, 0, 480), (15, 4, 1, 480), (15, 4, 2, 480), (15, 4, 3, 349),
   (15, 5, 0, 465), (15, 5, 1, 465), (15, 5, 2, 465), (15, 5, 3, 465), (15, 5, 4, 352),
   (15, 6, 0, 437), (15, 6, 1, 437), (15, 6, 2, 437), (15, 6, 3, 437), (15, 6, 4, 437),
   (15, 6, 5, 337), (15, 7, 0, 398), (15, 7, 1, 398), (15, 7, 2, 398), (15, 7, 3, 398),
   (15, 7, 4, 398), (15, 7, 5, 398), (15, 7, 6, 309), (15, 8, 0, 350), (15, 8, 1, 350),
   (15, 8, 2, 350), (15, 8, 3, 350), (15, 8, 4, 350), (15, 8, 5, 350), (15, 8, 6, 350),
   (15, 8, 7, 270), (15, 9, 0, 297), (15, 9, 1, 297), (15, 9, 2, 297), (15, 9, 3, 297),
   (15, 9, 4, 297), (15, 9, 5, 297), (15, 9, 6, 297), (15, 9, 7, 297), (15, 9, 8, 222),
   (15, 10, 0, 238), (15, 10, 1, 238), (15, 10, 2, 238), (15, 10, 3, 238), (15, 10, 4, 238),
   (15, 10, 5, 238), (15, 10, 6, 238), (15, 10, 7, 238), (15, 10, 8, 238), (15, 10, 9, 169),
   (15, 11, 0, 178), (15, 11, 1, 178), (15, 11, 2, 178), (15, 11, 3, 178), (15, 11, 4, 178),
   (15, 11, 5, 178), (15, 11, 6, 178), (15, 11, 7, 178), (15, 11, 8, 178), (15, 11, 9, 178),
   (15, 11, 10, 110), (15, 12, 0, 118), (15, 12, 1, 118), (15, 12, 2, 118), (15, 12, 3, 118),
   (15, 12, 4, 118), (15, 12, 5, 118), (15, 12, 6, 118), (15, 12, 7, 118), (15, 12, 8, 118),
   (15, 12, 9, 118), (15, 12, 10, 95), (15, 12, 11, 50), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 38), (15, 13, 9, 33), (15, 13, 10, 25), (15, 13, 11, 13)]

theorem tableRppW_15_35_16_pass :
    ∀ e ∈ tableRppW_15_35_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 9/4`, `M = 512`. -/
def tableRppW_15_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 476), (15, 3, 1, 476),
   (15, 3, 2, 334), (15, 4, 0, 479), (15, 4, 1, 479), (15, 4, 2, 479), (15, 4, 3, 348),
   (15, 5, 0, 464), (15, 5, 1, 464), (15, 5, 2, 464), (15, 5, 3, 464), (15, 5, 4, 351),
   (15, 6, 0, 436), (15, 6, 1, 436), (15, 6, 2, 436), (15, 6, 3, 436), (15, 6, 4, 436),
   (15, 6, 5, 336), (15, 7, 0, 397), (15, 7, 1, 397), (15, 7, 2, 397), (15, 7, 3, 397),
   (15, 7, 4, 397), (15, 7, 5, 397), (15, 7, 6, 308), (15, 8, 0, 349), (15, 8, 1, 349),
   (15, 8, 2, 349), (15, 8, 3, 349), (15, 8, 4, 349), (15, 8, 5, 349), (15, 8, 6, 349),
   (15, 8, 7, 269), (15, 9, 0, 296), (15, 9, 1, 296), (15, 9, 2, 296), (15, 9, 3, 296),
   (15, 9, 4, 296), (15, 9, 5, 296), (15, 9, 6, 296), (15, 9, 7, 296), (15, 9, 8, 221),
   (15, 10, 0, 237), (15, 10, 1, 237), (15, 10, 2, 237), (15, 10, 3, 237), (15, 10, 4, 237),
   (15, 10, 5, 237), (15, 10, 6, 237), (15, 10, 7, 237), (15, 10, 8, 237), (15, 10, 9, 168),
   (15, 11, 0, 177), (15, 11, 1, 177), (15, 11, 2, 177), (15, 11, 3, 177), (15, 11, 4, 177),
   (15, 11, 5, 177), (15, 11, 6, 177), (15, 11, 7, 177), (15, 11, 8, 177), (15, 11, 9, 177),
   (15, 11, 10, 109), (15, 12, 0, 117), (15, 12, 1, 117), (15, 12, 2, 117), (15, 12, 3, 117),
   (15, 12, 4, 117), (15, 12, 5, 117), (15, 12, 6, 117), (15, 12, 7, 117), (15, 12, 8, 117),
   (15, 12, 9, 117), (15, 12, 10, 94), (15, 12, 11, 49), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 37), (15, 13, 9, 32), (15, 13, 10, 25), (15, 13, 11, 13)]

theorem tableRppW_15_9_4_pass :
    ∀ e ∈ tableRppW_15_9_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 37/16`, `M = 512`. -/
def tableRppW_15_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 475), (15, 3, 1, 475),
   (15, 3, 2, 334), (15, 4, 0, 477), (15, 4, 1, 477), (15, 4, 2, 477), (15, 4, 3, 347),
   (15, 5, 0, 463), (15, 5, 1, 463), (15, 5, 2, 463), (15, 5, 3, 463), (15, 5, 4, 349),
   (15, 6, 0, 435), (15, 6, 1, 435), (15, 6, 2, 435), (15, 6, 3, 435), (15, 6, 4, 435),
   (15, 6, 5, 335), (15, 7, 0, 396), (15, 7, 1, 396), (15, 7, 2, 396), (15, 7, 3, 396),
   (15, 7, 4, 396), (15, 7, 5, 396), (15, 7, 6, 307), (15, 8, 0, 348), (15, 8, 1, 348),
   (15, 8, 2, 348), (15, 8, 3, 348), (15, 8, 4, 348), (15, 8, 5, 348), (15, 8, 6, 348),
   (15, 8, 7, 268), (15, 9, 0, 295), (15, 9, 1, 295), (15, 9, 2, 295), (15, 9, 3, 295),
   (15, 9, 4, 295), (15, 9, 5, 295), (15, 9, 6, 295), (15, 9, 7, 295), (15, 9, 8, 220),
   (15, 10, 0, 237), (15, 10, 1, 237), (15, 10, 2, 237), (15, 10, 3, 237), (15, 10, 4, 237),
   (15, 10, 5, 237), (15, 10, 6, 237), (15, 10, 7, 237), (15, 10, 8, 237), (15, 10, 9, 167),
   (15, 11, 0, 176), (15, 11, 1, 176), (15, 11, 2, 176), (15, 11, 3, 176), (15, 11, 4, 176),
   (15, 11, 5, 176), (15, 11, 6, 176), (15, 11, 7, 176), (15, 11, 8, 176), (15, 11, 9, 176),
   (15, 11, 10, 109), (15, 12, 0, 117), (15, 12, 1, 117), (15, 12, 2, 117), (15, 12, 3, 117),
   (15, 12, 4, 117), (15, 12, 5, 117), (15, 12, 6, 117), (15, 12, 7, 117), (15, 12, 8, 117),
   (15, 12, 9, 117), (15, 12, 10, 94), (15, 12, 11, 48), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 36), (15, 13, 9, 32), (15, 13, 10, 24), (15, 13, 11, 12)]

theorem tableRppW_15_37_16_pass :
    ∀ e ∈ tableRppW_15_37_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 19/8`, `M = 512`. -/
def tableRppW_15_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 475), (15, 3, 1, 475),
   (15, 3, 2, 334), (15, 4, 0, 476), (15, 4, 1, 476), (15, 4, 2, 476), (15, 4, 3, 347),
   (15, 5, 0, 462), (15, 5, 1, 462), (15, 5, 2, 462), (15, 5, 3, 462), (15, 5, 4, 348),
   (15, 6, 0, 434), (15, 6, 1, 434), (15, 6, 2, 434), (15, 6, 3, 434), (15, 6, 4, 434),
   (15, 6, 5, 334), (15, 7, 0, 395), (15, 7, 1, 395), (15, 7, 2, 395), (15, 7, 3, 395),
   (15, 7, 4, 395), (15, 7, 5, 395), (15, 7, 6, 306), (15, 8, 0, 347), (15, 8, 1, 347),
   (15, 8, 2, 347), (15, 8, 3, 347), (15, 8, 4, 347), (15, 8, 5, 347), (15, 8, 6, 347),
   (15, 8, 7, 267), (15, 9, 0, 294), (15, 9, 1, 294), (15, 9, 2, 294), (15, 9, 3, 294),
   (15, 9, 4, 294), (15, 9, 5, 294), (15, 9, 6, 294), (15, 9, 7, 294), (15, 9, 8, 219),
   (15, 10, 0, 236), (15, 10, 1, 236), (15, 10, 2, 236), (15, 10, 3, 236), (15, 10, 4, 236),
   (15, 10, 5, 236), (15, 10, 6, 236), (15, 10, 7, 236), (15, 10, 8, 236), (15, 10, 9, 166),
   (15, 11, 0, 176), (15, 11, 1, 176), (15, 11, 2, 176), (15, 11, 3, 176), (15, 11, 4, 176),
   (15, 11, 5, 176), (15, 11, 6, 176), (15, 11, 7, 176), (15, 11, 8, 176), (15, 11, 9, 176),
   (15, 11, 10, 108), (15, 12, 0, 116), (15, 12, 1, 116), (15, 12, 2, 116), (15, 12, 3, 116),
   (15, 12, 4, 116), (15, 12, 5, 116), (15, 12, 6, 116), (15, 12, 7, 116), (15, 12, 8, 116),
   (15, 12, 9, 116), (15, 12, 10, 93), (15, 12, 11, 48), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 36), (15, 13, 9, 31), (15, 13, 10, 24), (15, 13, 11, 12)]

theorem tableRppW_15_19_8_pass :
    ∀ e ∈ tableRppW_15_19_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 39/16`, `M = 512`. -/
def tableRppW_15_39_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 474), (15, 3, 1, 474),
   (15, 3, 2, 334), (15, 4, 0, 475), (15, 4, 1, 475), (15, 4, 2, 475), (15, 4, 3, 346),
   (15, 5, 0, 461), (15, 5, 1, 461), (15, 5, 2, 461), (15, 5, 3, 461), (15, 5, 4, 347),
   (15, 6, 0, 433), (15, 6, 1, 433), (15, 6, 2, 433), (15, 6, 3, 433), (15, 6, 4, 433),
   (15, 6, 5, 333), (15, 7, 0, 394), (15, 7, 1, 394), (15, 7, 2, 394), (15, 7, 3, 394),
   (15, 7, 4, 394), (15, 7, 5, 394), (15, 7, 6, 305), (15, 8, 0, 346), (15, 8, 1, 346),
   (15, 8, 2, 346), (15, 8, 3, 346), (15, 8, 4, 346), (15, 8, 5, 346), (15, 8, 6, 346),
   (15, 8, 7, 266), (15, 9, 0, 293), (15, 9, 1, 293), (15, 9, 2, 293), (15, 9, 3, 293),
   (15, 9, 4, 293), (15, 9, 5, 293), (15, 9, 6, 293), (15, 9, 7, 293), (15, 9, 8, 218),
   (15, 10, 0, 235), (15, 10, 1, 235), (15, 10, 2, 235), (15, 10, 3, 235), (15, 10, 4, 235),
   (15, 10, 5, 235), (15, 10, 6, 235), (15, 10, 7, 235), (15, 10, 8, 235), (15, 10, 9, 165),
   (15, 11, 0, 175), (15, 11, 1, 175), (15, 11, 2, 175), (15, 11, 3, 175), (15, 11, 4, 175),
   (15, 11, 5, 175), (15, 11, 6, 175), (15, 11, 7, 175), (15, 11, 8, 175), (15, 11, 9, 175),
   (15, 11, 10, 107), (15, 12, 0, 115), (15, 12, 1, 115), (15, 12, 2, 115), (15, 12, 3, 115),
   (15, 12, 4, 115), (15, 12, 5, 115), (15, 12, 6, 115), (15, 12, 7, 115), (15, 12, 8, 115),
   (15, 12, 9, 115), (15, 12, 10, 92), (15, 12, 11, 47), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 35), (15, 13, 9, 31), (15, 13, 10, 23), (15, 13, 11, 11)]

theorem tableRppW_15_39_16_pass :
    ∀ e ∈ tableRppW_15_39_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 5/2`, `M = 512`. -/
def tableRppW_15_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 474), (15, 3, 1, 474),
   (15, 3, 2, 334), (15, 4, 0, 474), (15, 4, 1, 474), (15, 4, 2, 474), (15, 4, 3, 346),
   (15, 5, 0, 460), (15, 5, 1, 460), (15, 5, 2, 460), (15, 5, 3, 460), (15, 5, 4, 346),
   (15, 6, 0, 432), (15, 6, 1, 432), (15, 6, 2, 432), (15, 6, 3, 432), (15, 6, 4, 432),
   (15, 6, 5, 332), (15, 7, 0, 393), (15, 7, 1, 393), (15, 7, 2, 393), (15, 7, 3, 393),
   (15, 7, 4, 393), (15, 7, 5, 393), (15, 7, 6, 304), (15, 8, 0, 345), (15, 8, 1, 345),
   (15, 8, 2, 345), (15, 8, 3, 345), (15, 8, 4, 345), (15, 8, 5, 345), (15, 8, 6, 345),
   (15, 8, 7, 265), (15, 9, 0, 292), (15, 9, 1, 292), (15, 9, 2, 292), (15, 9, 3, 292),
   (15, 9, 4, 292), (15, 9, 5, 292), (15, 9, 6, 292), (15, 9, 7, 292), (15, 9, 8, 217),
   (15, 10, 0, 234), (15, 10, 1, 234), (15, 10, 2, 234), (15, 10, 3, 234), (15, 10, 4, 234),
   (15, 10, 5, 234), (15, 10, 6, 234), (15, 10, 7, 234), (15, 10, 8, 234), (15, 10, 9, 164),
   (15, 11, 0, 174), (15, 11, 1, 174), (15, 11, 2, 174), (15, 11, 3, 174), (15, 11, 4, 174),
   (15, 11, 5, 174), (15, 11, 6, 174), (15, 11, 7, 174), (15, 11, 8, 174), (15, 11, 9, 174),
   (15, 11, 10, 106), (15, 12, 0, 115), (15, 12, 1, 115), (15, 12, 2, 115), (15, 12, 3, 115),
   (15, 12, 4, 115), (15, 12, 5, 115), (15, 12, 6, 115), (15, 12, 7, 115), (15, 12, 8, 115),
   (15, 12, 9, 115), (15, 12, 10, 92), (15, 12, 11, 46), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 39), (15, 13, 8, 35), (15, 13, 9, 30), (15, 13, 10, 23), (15, 13, 11, 10)]

theorem tableRppW_15_5_2_pass :
    ∀ e ∈ tableRppW_15_5_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 21/8`, `M = 512`. -/
def tableRppW_15_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 474), (15, 3, 1, 474),
   (15, 3, 2, 334), (15, 4, 0, 472), (15, 4, 1, 472), (15, 4, 2, 472), (15, 4, 3, 346),
   (15, 5, 0, 458), (15, 5, 1, 458), (15, 5, 2, 458), (15, 5, 3, 458), (15, 5, 4, 344),
   (15, 6, 0, 429), (15, 6, 1, 429), (15, 6, 2, 429), (15, 6, 3, 429), (15, 6, 4, 429),
   (15, 6, 5, 330), (15, 7, 0, 391), (15, 7, 1, 391), (15, 7, 2, 391), (15, 7, 3, 391),
   (15, 7, 4, 391), (15, 7, 5, 391), (15, 7, 6, 301), (15, 8, 0, 343), (15, 8, 1, 343),
   (15, 8, 2, 343), (15, 8, 3, 343), (15, 8, 4, 343), (15, 8, 5, 343), (15, 8, 6, 343),
   (15, 8, 7, 263), (15, 9, 0, 290), (15, 9, 1, 290), (15, 9, 2, 290), (15, 9, 3, 290),
   (15, 9, 4, 290), (15, 9, 5, 290), (15, 9, 6, 290), (15, 9, 7, 290), (15, 9, 8, 215),
   (15, 10, 0, 232), (15, 10, 1, 232), (15, 10, 2, 232), (15, 10, 3, 232), (15, 10, 4, 232),
   (15, 10, 5, 232), (15, 10, 6, 232), (15, 10, 7, 232), (15, 10, 8, 232), (15, 10, 9, 162),
   (15, 11, 0, 173), (15, 11, 1, 173), (15, 11, 2, 173), (15, 11, 3, 173), (15, 11, 4, 173),
   (15, 11, 5, 173), (15, 11, 6, 173), (15, 11, 7, 173), (15, 11, 8, 173), (15, 11, 9, 173),
   (15, 11, 10, 104), (15, 12, 0, 114), (15, 12, 1, 114), (15, 12, 2, 114), (15, 12, 3, 114),
   (15, 12, 4, 114), (15, 12, 5, 114), (15, 12, 6, 114), (15, 12, 7, 114), (15, 12, 8, 114),
   (15, 12, 9, 114), (15, 12, 10, 90), (15, 12, 11, 45), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 38), (15, 13, 8, 34), (15, 13, 9, 29), (15, 13, 10, 22), (15, 13, 11, 9)]

theorem tableRppW_15_21_8_pass :
    ∀ e ∈ tableRppW_15_21_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 45/16`, `M = 512`. -/
def tableRppW_15_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 473), (15, 3, 1, 473),
   (15, 3, 2, 334), (15, 4, 0, 469), (15, 4, 1, 469), (15, 4, 2, 469), (15, 4, 3, 345),
   (15, 5, 0, 455), (15, 5, 1, 455), (15, 5, 2, 455), (15, 5, 3, 455), (15, 5, 4, 341),
   (15, 6, 0, 427), (15, 6, 1, 427), (15, 6, 2, 427), (15, 6, 3, 427), (15, 6, 4, 427),
   (15, 6, 5, 327), (15, 7, 0, 388), (15, 7, 1, 388), (15, 7, 2, 388), (15, 7, 3, 388),
   (15, 7, 4, 388), (15, 7, 5, 388), (15, 7, 6, 299), (15, 8, 0, 341), (15, 8, 1, 341),
   (15, 8, 2, 341), (15, 8, 3, 341), (15, 8, 4, 341), (15, 8, 5, 341), (15, 8, 6, 341),
   (15, 8, 7, 260), (15, 9, 0, 288), (15, 9, 1, 288), (15, 9, 2, 288), (15, 9, 3, 288),
   (15, 9, 4, 288), (15, 9, 5, 288), (15, 9, 6, 288), (15, 9, 7, 288), (15, 9, 8, 213),
   (15, 10, 0, 230), (15, 10, 1, 230), (15, 10, 2, 230), (15, 10, 3, 230), (15, 10, 4, 230),
   (15, 10, 5, 230), (15, 10, 6, 230), (15, 10, 7, 230), (15, 10, 8, 230), (15, 10, 9, 160),
   (15, 11, 0, 171), (15, 11, 1, 171), (15, 11, 2, 171), (15, 11, 3, 171), (15, 11, 4, 171),
   (15, 11, 5, 171), (15, 11, 6, 171), (15, 11, 7, 171), (15, 11, 8, 171), (15, 11, 9, 171),
   (15, 11, 10, 102), (15, 12, 0, 112), (15, 12, 1, 112), (15, 12, 2, 112), (15, 12, 3, 112),
   (15, 12, 4, 112), (15, 12, 5, 112), (15, 12, 6, 112), (15, 12, 7, 112), (15, 12, 8, 112),
   (15, 12, 9, 112), (15, 12, 10, 89), (15, 12, 11, 43), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 39),
   (15, 13, 7, 37), (15, 13, 8, 33), (15, 13, 9, 28), (15, 13, 10, 20), (15, 13, 11, 8)]

theorem tableRppW_15_45_16_pass :
    ∀ e ∈ tableRppW_15_45_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 13/4`, `M = 512`. -/
def tableRppW_15_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 473), (15, 3, 1, 473),
   (15, 3, 2, 334), (15, 4, 0, 465), (15, 4, 1, 465), (15, 4, 2, 465), (15, 4, 3, 345),
   (15, 5, 0, 448), (15, 5, 1, 448), (15, 5, 2, 448), (15, 5, 3, 448), (15, 5, 4, 337),
   (15, 6, 0, 420), (15, 6, 1, 420), (15, 6, 2, 420), (15, 6, 3, 420), (15, 6, 4, 420),
   (15, 6, 5, 320), (15, 7, 0, 382), (15, 7, 1, 382), (15, 7, 2, 382), (15, 7, 3, 382),
   (15, 7, 4, 382), (15, 7, 5, 382), (15, 7, 6, 292), (15, 8, 0, 335), (15, 8, 1, 335),
   (15, 8, 2, 335), (15, 8, 3, 335), (15, 8, 4, 335), (15, 8, 5, 335), (15, 8, 6, 335),
   (15, 8, 7, 254), (15, 9, 0, 282), (15, 9, 1, 282), (15, 9, 2, 282), (15, 9, 3, 282),
   (15, 9, 4, 282), (15, 9, 5, 282), (15, 9, 6, 282), (15, 9, 7, 282), (15, 9, 8, 207),
   (15, 10, 0, 226), (15, 10, 1, 226), (15, 10, 2, 226), (15, 10, 3, 226), (15, 10, 4, 226),
   (15, 10, 5, 226), (15, 10, 6, 226), (15, 10, 7, 226), (15, 10, 8, 226), (15, 10, 9, 154),
   (15, 11, 0, 167), (15, 11, 1, 167), (15, 11, 2, 167), (15, 11, 3, 167), (15, 11, 4, 167),
   (15, 11, 5, 167), (15, 11, 6, 167), (15, 11, 7, 167), (15, 11, 8, 167), (15, 11, 9, 167),
   (15, 11, 10, 98), (15, 12, 0, 109), (15, 12, 1, 109), (15, 12, 2, 109), (15, 12, 3, 109),
   (15, 12, 4, 109), (15, 12, 5, 109), (15, 12, 6, 109), (15, 12, 7, 109), (15, 12, 8, 109),
   (15, 12, 9, 109), (15, 12, 10, 85), (15, 12, 11, 39), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 39), (15, 13, 5, 39), (15, 13, 6, 37),
   (15, 13, 7, 34), (15, 13, 8, 30), (15, 13, 9, 25), (15, 13, 10, 18), (15, 13, 11, 5)]

theorem tableRppW_15_13_4_pass :
    ∀ e ∈ tableRppW_15_13_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 63/16`, `M = 512`. -/
def tableRppW_15_63_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 473), (15, 3, 1, 473),
   (15, 3, 2, 334), (15, 4, 0, 464), (15, 4, 1, 464), (15, 4, 2, 464), (15, 4, 3, 345),
   (15, 5, 0, 442), (15, 5, 1, 442), (15, 5, 2, 442), (15, 5, 3, 442), (15, 5, 4, 336),
   (15, 6, 0, 412), (15, 6, 1, 412), (15, 6, 2, 412), (15, 6, 3, 412), (15, 6, 4, 412),
   (15, 6, 5, 314), (15, 7, 0, 374), (15, 7, 1, 374), (15, 7, 2, 374), (15, 7, 3, 374),
   (15, 7, 4, 374), (15, 7, 5, 374), (15, 7, 6, 284), (15, 8, 0, 328), (15, 8, 1, 328),
   (15, 8, 2, 328), (15, 8, 3, 328), (15, 8, 4, 328), (15, 8, 5, 328), (15, 8, 6, 328),
   (15, 8, 7, 246), (15, 9, 0, 276), (15, 9, 1, 276), (15, 9, 2, 276), (15, 9, 3, 276),
   (15, 9, 4, 276), (15, 9, 5, 276), (15, 9, 6, 276), (15, 9, 7, 276), (15, 9, 8, 200),
   (15, 10, 0, 220), (15, 10, 1, 220), (15, 10, 2, 220), (15, 10, 3, 220), (15, 10, 4, 220),
   (15, 10, 5, 220), (15, 10, 6, 220), (15, 10, 7, 220), (15, 10, 8, 220), (15, 10, 9, 148),
   (15, 11, 0, 162), (15, 11, 1, 162), (15, 11, 2, 162), (15, 11, 3, 162), (15, 11, 4, 162),
   (15, 11, 5, 162), (15, 11, 6, 162), (15, 11, 7, 162), (15, 11, 8, 162), (15, 11, 9, 162),
   (15, 11, 10, 92), (15, 12, 0, 105), (15, 12, 1, 105), (15, 12, 2, 105), (15, 12, 3, 105),
   (15, 12, 4, 105), (15, 12, 5, 105), (15, 12, 6, 105), (15, 12, 7, 105), (15, 12, 8, 105),
   (15, 12, 9, 105), (15, 12, 10, 81), (15, 12, 11, 34), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 39), (15, 13, 4, 38), (15, 13, 5, 36), (15, 13, 6, 34),
   (15, 13, 7, 31), (15, 13, 8, 27), (15, 13, 9, 22), (15, 13, 10, 15), (15, 13, 11, 2)]

theorem tableRppW_15_63_16_pass :
    ∀ e ∈ tableRppW_15_63_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 9/2`, `M = 512`. -/
def tableRppW_15_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 473), (15, 3, 1, 473),
   (15, 3, 2, 334), (15, 4, 0, 464), (15, 4, 1, 464), (15, 4, 2, 464), (15, 4, 3, 345),
   (15, 5, 0, 441), (15, 5, 1, 441), (15, 5, 2, 441), (15, 5, 3, 441), (15, 5, 4, 336),
   (15, 6, 0, 407), (15, 6, 1, 407), (15, 6, 2, 407), (15, 6, 3, 407), (15, 6, 4, 407),
   (15, 6, 5, 313), (15, 7, 0, 369), (15, 7, 1, 369), (15, 7, 2, 369), (15, 7, 3, 369),
   (15, 7, 4, 369), (15, 7, 5, 369), (15, 7, 6, 279), (15, 8, 0, 323), (15, 8, 1, 323),
   (15, 8, 2, 323), (15, 8, 3, 323), (15, 8, 4, 323), (15, 8, 5, 323), (15, 8, 6, 323),
   (15, 8, 7, 241), (15, 9, 0, 271), (15, 9, 1, 271), (15, 9, 2, 271), (15, 9, 3, 271),
   (15, 9, 4, 271), (15, 9, 5, 271), (15, 9, 6, 271), (15, 9, 7, 271), (15, 9, 8, 195),
   (15, 10, 0, 216), (15, 10, 1, 216), (15, 10, 2, 216), (15, 10, 3, 216), (15, 10, 4, 216),
   (15, 10, 5, 216), (15, 10, 6, 216), (15, 10, 7, 216), (15, 10, 8, 216), (15, 10, 9, 143),
   (15, 11, 0, 159), (15, 11, 1, 159), (15, 11, 2, 159), (15, 11, 3, 159), (15, 11, 4, 159),
   (15, 11, 5, 159), (15, 11, 6, 159), (15, 11, 7, 159), (15, 11, 8, 159), (15, 11, 9, 159),
   (15, 11, 10, 88), (15, 12, 0, 103), (15, 12, 1, 103), (15, 12, 2, 103), (15, 12, 3, 103),
   (15, 12, 4, 103), (15, 12, 5, 103), (15, 12, 6, 103), (15, 12, 7, 103), (15, 12, 8, 103),
   (15, 12, 9, 103), (15, 12, 10, 78), (15, 12, 11, 31), (15, 13, 0, 37), (15, 13, 1, 39),
   (15, 13, 2, 39), (15, 13, 3, 38), (15, 13, 4, 36), (15, 13, 5, 34), (15, 13, 6, 32),
   (15, 13, 7, 29), (15, 13, 8, 26), (15, 13, 9, 20), (15, 13, 10, 13), (15, 13, 11, 0)]

theorem tableRppW_15_9_2_pass :
    ∀ e ∈ tableRppW_15_9_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 15`, `W_hi = 15/2`, `M = 512`. -/
def tableRppW_15_15_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 188), (15, 2, 0, 462), (15, 2, 1, 290), (15, 3, 0, 473), (15, 3, 1, 473),
   (15, 3, 2, 334), (15, 4, 0, 464), (15, 4, 1, 464), (15, 4, 2, 464), (15, 4, 3, 345),
   (15, 5, 0, 441), (15, 5, 1, 441), (15, 5, 2, 441), (15, 5, 3, 441), (15, 5, 4, 336),
   (15, 6, 0, 407), (15, 6, 1, 407), (15, 6, 2, 407), (15, 6, 3, 407), (15, 6, 4, 407),
   (15, 6, 5, 313), (15, 7, 0, 364), (15, 7, 1, 364), (15, 7, 2, 364), (15, 7, 3, 364),
   (15, 7, 4, 364), (15, 7, 5, 364), (15, 7, 6, 279), (15, 8, 0, 316), (15, 8, 1, 316),
   (15, 8, 2, 316), (15, 8, 3, 316), (15, 8, 4, 316), (15, 8, 5, 316), (15, 8, 6, 316),
   (15, 8, 7, 236), (15, 9, 0, 262), (15, 9, 1, 262), (15, 9, 2, 262), (15, 9, 3, 262),
   (15, 9, 4, 262), (15, 9, 5, 262), (15, 9, 6, 262), (15, 9, 7, 262), (15, 9, 8, 188),
   (15, 10, 0, 207), (15, 10, 1, 207), (15, 10, 2, 207), (15, 10, 3, 207), (15, 10, 4, 207),
   (15, 10, 5, 207), (15, 10, 6, 207), (15, 10, 7, 207), (15, 10, 8, 207), (15, 10, 9, 134),
   (15, 11, 0, 150), (15, 11, 1, 150), (15, 11, 2, 150), (15, 11, 3, 150), (15, 11, 4, 150),
   (15, 11, 5, 150), (15, 11, 6, 150), (15, 11, 7, 150), (15, 11, 8, 150), (15, 11, 9, 150),
   (15, 11, 10, 79), (15, 12, 0, 96), (15, 12, 1, 96), (15, 12, 2, 96), (15, 12, 3, 96),
   (15, 12, 4, 96), (15, 12, 5, 96), (15, 12, 6, 96), (15, 12, 7, 96), (15, 12, 8, 96),
   (15, 12, 9, 96), (15, 12, 10, 72), (15, 12, 11, 22), (15, 13, 0, 37), (15, 13, 1, 36),
   (15, 13, 2, 35), (15, 13, 3, 34), (15, 13, 4, 32), (15, 13, 5, 30), (15, 13, 6, 28),
   (15, 13, 7, 25), (15, 13, 8, 21), (15, 13, 9, 15), (15, 13, 10, 7)]

theorem tableRppW_15_15_2_pass :
    ∀ e ∈ tableRppW_15_15_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 15..15`, `M = 512`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (15, (27 : ℚ) / 16, tableRppW_15_27_16),
  (15, (29 : ℚ) / 16, tableRppW_15_29_16),
  (15, (15 : ℚ) / 8, tableRppW_15_15_8),
  (15, (31 : ℚ) / 16, tableRppW_15_31_16),
  (15, (2 : ℚ), tableRppW_15_2_1),
  (15, (33 : ℚ) / 16, tableRppW_15_33_16),
  (15, (17 : ℚ) / 8, tableRppW_15_17_8),
  (15, (35 : ℚ) / 16, tableRppW_15_35_16),
  (15, (9 : ℚ) / 4, tableRppW_15_9_4),
  (15, (37 : ℚ) / 16, tableRppW_15_37_16),
  (15, (19 : ℚ) / 8, tableRppW_15_19_8),
  (15, (39 : ℚ) / 16, tableRppW_15_39_16),
  (15, (5 : ℚ) / 2, tableRppW_15_5_2),
  (15, (21 : ℚ) / 8, tableRppW_15_21_8),
  (15, (45 : ℚ) / 16, tableRppW_15_45_16),
  (15, (13 : ℚ) / 4, tableRppW_15_13_4),
  (15, (63 : ℚ) / 16, tableRppW_15_63_16),
  (15, (9 : ℚ) / 2, tableRppW_15_9_2),
  (15, (15 : ℚ) / 2, tableRppW_15_15_2)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 128 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_15_27_16_pass e he
  · exact tableRppW_15_29_16_pass e he
  · exact tableRppW_15_15_8_pass e he
  · exact tableRppW_15_31_16_pass e he
  · exact tableRppW_15_2_1_pass e he
  · exact tableRppW_15_33_16_pass e he
  · exact tableRppW_15_17_8_pass e he
  · exact tableRppW_15_35_16_pass e he
  · exact tableRppW_15_9_4_pass e he
  · exact tableRppW_15_37_16_pass e he
  · exact tableRppW_15_19_8_pass e he
  · exact tableRppW_15_39_16_pass e he
  · exact tableRppW_15_5_2_pass e he
  · exact tableRppW_15_21_8_pass e he
  · exact tableRppW_15_45_16_pass e he
  · exact tableRppW_15_13_4_pass e he
  · exact tableRppW_15_63_16_pass e he
  · exact tableRppW_15_9_2_pass e he
  · exact tableRppW_15_15_2_pass e he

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

end LonelyRunner.BudgetTablesW15
