module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 19..19`, `Q = 128`, `ρmin = 2`, `M = 512`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 128 2 n j s a 512 W_hi` shifts across `n = 19..19` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQ` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW19

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 19`) -/

def certRowsW_19_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 616), (19, 3, 1, 616)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c0_pass :
    ∀ e ∈ certRowsW_19_37_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 641), (19, 4, 1, 641), (19, 4, 2, 641), (19, 4, 3, 488)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c1_pass :
    ∀ e ∈ certRowsW_19_37_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 648), (19, 5, 1, 648), (19, 5, 2, 648), (19, 5, 3, 648), (19, 5, 4, 513)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c2_pass :
    ∀ e ∈ certRowsW_19_37_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 639), (19, 6, 1, 639), (19, 6, 2, 639), (19, 6, 3, 639), (19, 6, 4, 639),
   (19, 6, 5, 520)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c3_pass :
    ∀ e ∈ certRowsW_19_37_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 616), (19, 7, 1, 616), (19, 7, 2, 616), (19, 7, 3, 616), (19, 7, 4, 616),
   (19, 7, 5, 616), (19, 7, 6, 511)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c4_pass :
    ∀ e ∈ certRowsW_19_37_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 582), (19, 8, 1, 582), (19, 8, 2, 582), (19, 8, 3, 582), (19, 8, 4, 582),
   (19, 8, 5, 582), (19, 8, 6, 582), (19, 8, 7, 488)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c5_pass :
    ∀ e ∈ certRowsW_19_37_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 539), (19, 9, 1, 539), (19, 9, 2, 539), (19, 9, 3, 539), (19, 9, 4, 539),
   (19, 9, 5, 539), (19, 9, 6, 539), (19, 9, 7, 539), (19, 9, 8, 454)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c6_pass :
    ∀ e ∈ certRowsW_19_37_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 489), (19, 10, 1, 489), (19, 10, 2, 489), (19, 10, 3, 489), (19, 10, 4, 489),
   (19, 10, 5, 489), (19, 10, 6, 489), (19, 10, 7, 489), (19, 10, 8, 489), (19, 10, 9, 411)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c7_pass :
    ∀ e ∈ certRowsW_19_37_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 433), (19, 11, 1, 433), (19, 11, 2, 433), (19, 11, 3, 433), (19, 11, 4, 433),
   (19, 11, 5, 433), (19, 11, 6, 433), (19, 11, 7, 433), (19, 11, 8, 433), (19, 11, 9, 433),
   (19, 11, 10, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c8_pass :
    ∀ e ∈ certRowsW_19_37_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 373), (19, 12, 1, 373), (19, 12, 2, 373), (19, 12, 3, 373), (19, 12, 4, 373),
   (19, 12, 5, 373), (19, 12, 6, 373), (19, 12, 7, 373), (19, 12, 8, 373), (19, 12, 9, 373),
   (19, 12, 10, 373), (19, 12, 11, 305)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c9_pass :
    ∀ e ∈ certRowsW_19_37_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 310), (19, 13, 1, 310), (19, 13, 2, 310), (19, 13, 3, 310), (19, 13, 4, 310),
   (19, 13, 5, 310), (19, 13, 6, 310), (19, 13, 7, 310), (19, 13, 8, 310), (19, 13, 9, 310),
   (19, 13, 10, 310), (19, 13, 11, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c10_pass :
    ∀ e ∈ certRowsW_19_37_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c11_pass :
    ∀ e ∈ certRowsW_19_37_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 245), (19, 14, 1, 245), (19, 14, 2, 245), (19, 14, 3, 245), (19, 14, 4, 245),
   (19, 14, 5, 245), (19, 14, 6, 245), (19, 14, 7, 245), (19, 14, 8, 245), (19, 14, 9, 245),
   (19, 14, 10, 245), (19, 14, 11, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c12_pass :
    ∀ e ∈ certRowsW_19_37_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 245), (19, 14, 13, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c13_pass :
    ∀ e ∈ certRowsW_19_37_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 179), (19, 15, 1, 179), (19, 15, 2, 179), (19, 15, 3, 179), (19, 15, 4, 179),
   (19, 15, 5, 179), (19, 15, 6, 179), (19, 15, 7, 179), (19, 15, 8, 179), (19, 15, 9, 179),
   (19, 15, 10, 179), (19, 15, 11, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c14_pass :
    ∀ e ∈ certRowsW_19_37_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 179), (19, 15, 13, 179), (19, 15, 14, 117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c15_pass :
    ∀ e ∈ certRowsW_19_37_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c15 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 116), (19, 16, 1, 116), (19, 16, 2, 116), (19, 16, 3, 116), (19, 16, 4, 116),
   (19, 16, 5, 116), (19, 16, 6, 116), (19, 16, 7, 116), (19, 16, 8, 116), (19, 16, 9, 116),
   (19, 16, 10, 116), (19, 16, 11, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c16_pass :
    ∀ e ∈ certRowsW_19_37_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c16 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 116), (19, 16, 13, 116), (19, 16, 14, 94), (19, 16, 15, 51)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c17_pass :
    ∀ e ∈ certRowsW_19_37_16_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c17 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 35), (19, 17, 13, 30), (19, 17, 14, 23), (19, 17, 15, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c18_pass :
    ∀ e ∈ certRowsW_19_37_16_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c18 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 615), (19, 3, 1, 615)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c0_pass :
    ∀ e ∈ certRowsW_19_39_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 639), (19, 4, 1, 639), (19, 4, 2, 639), (19, 4, 3, 487)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c1_pass :
    ∀ e ∈ certRowsW_19_39_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 646), (19, 5, 1, 646), (19, 5, 2, 646), (19, 5, 3, 646), (19, 5, 4, 511)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c2_pass :
    ∀ e ∈ certRowsW_19_39_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 636), (19, 6, 1, 636), (19, 6, 2, 636), (19, 6, 3, 636), (19, 6, 4, 636),
   (19, 6, 5, 518)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c3_pass :
    ∀ e ∈ certRowsW_19_39_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 613), (19, 7, 1, 613), (19, 7, 2, 613), (19, 7, 3, 613), (19, 7, 4, 613),
   (19, 7, 5, 613), (19, 7, 6, 508)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c4_pass :
    ∀ e ∈ certRowsW_19_39_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 579), (19, 8, 1, 579), (19, 8, 2, 579), (19, 8, 3, 579), (19, 8, 4, 579),
   (19, 8, 5, 579), (19, 8, 6, 579), (19, 8, 7, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c5_pass :
    ∀ e ∈ certRowsW_19_39_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 536), (19, 9, 1, 536), (19, 9, 2, 536), (19, 9, 3, 536), (19, 9, 4, 536),
   (19, 9, 5, 536), (19, 9, 6, 536), (19, 9, 7, 536), (19, 9, 8, 451)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c6_pass :
    ∀ e ∈ certRowsW_19_39_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 487), (19, 10, 1, 487), (19, 10, 2, 487), (19, 10, 3, 487), (19, 10, 4, 487),
   (19, 10, 5, 487), (19, 10, 6, 487), (19, 10, 7, 487), (19, 10, 8, 487), (19, 10, 9, 408)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c7_pass :
    ∀ e ∈ certRowsW_19_39_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 431), (19, 11, 1, 431), (19, 11, 2, 431), (19, 11, 3, 431), (19, 11, 4, 431),
   (19, 11, 5, 431), (19, 11, 6, 431), (19, 11, 7, 431), (19, 11, 8, 431), (19, 11, 9, 431),
   (19, 11, 10, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c8_pass :
    ∀ e ∈ certRowsW_19_39_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 371), (19, 12, 1, 371), (19, 12, 2, 371), (19, 12, 3, 371), (19, 12, 4, 371),
   (19, 12, 5, 371), (19, 12, 6, 371), (19, 12, 7, 371), (19, 12, 8, 371), (19, 12, 9, 371),
   (19, 12, 10, 371), (19, 12, 11, 303)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c9_pass :
    ∀ e ∈ certRowsW_19_39_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 308), (19, 13, 1, 308), (19, 13, 2, 308), (19, 13, 3, 308), (19, 13, 4, 308),
   (19, 13, 5, 308), (19, 13, 6, 308), (19, 13, 7, 308), (19, 13, 8, 308), (19, 13, 9, 308),
   (19, 13, 10, 308), (19, 13, 11, 308)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c10_pass :
    ∀ e ∈ certRowsW_19_39_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c11_pass :
    ∀ e ∈ certRowsW_19_39_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c11 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 243), (19, 14, 1, 243), (19, 14, 2, 243), (19, 14, 3, 243), (19, 14, 4, 243),
   (19, 14, 5, 243), (19, 14, 6, 243), (19, 14, 7, 243), (19, 14, 8, 243), (19, 14, 9, 243),
   (19, 14, 10, 243), (19, 14, 11, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c12_pass :
    ∀ e ∈ certRowsW_19_39_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c12 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 243), (19, 14, 13, 180)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c13_pass :
    ∀ e ∈ certRowsW_19_39_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c13 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 178), (19, 15, 1, 178), (19, 15, 2, 178), (19, 15, 3, 178), (19, 15, 4, 178),
   (19, 15, 5, 178), (19, 15, 6, 178), (19, 15, 7, 178), (19, 15, 8, 178), (19, 15, 9, 178),
   (19, 15, 10, 178), (19, 15, 11, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c14_pass :
    ∀ e ∈ certRowsW_19_39_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c14 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 178), (19, 15, 13, 178), (19, 15, 14, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c15_pass :
    ∀ e ∈ certRowsW_19_39_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c15 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 115), (19, 16, 1, 115), (19, 16, 2, 115), (19, 16, 3, 115), (19, 16, 4, 115),
   (19, 16, 5, 115), (19, 16, 6, 115), (19, 16, 7, 115), (19, 16, 8, 115), (19, 16, 9, 115),
   (19, 16, 10, 115), (19, 16, 11, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c16_pass :
    ∀ e ∈ certRowsW_19_39_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c16 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 115), (19, 16, 13, 115), (19, 16, 14, 93), (19, 16, 15, 50)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c17_pass :
    ∀ e ∈ certRowsW_19_39_16_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c17 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_39_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 11, 36), (19, 17, 12, 34), (19, 17, 13, 29), (19, 17, 14, 21), (19, 17, 15, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_39_16_c18_pass :
    ∀ e ∈ certRowsW_19_39_16_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_39_16_c18 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_19_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 633), (19, 4, 1, 633), (19, 4, 2, 633)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c0_pass :
    ∀ e ∈ certRowsW_19_11_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 640), (19, 5, 1, 640), (19, 5, 2, 640), (19, 5, 3, 640), (19, 5, 4, 505)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c1_pass :
    ∀ e ∈ certRowsW_19_11_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 630), (19, 6, 1, 630), (19, 6, 2, 630), (19, 6, 3, 630), (19, 6, 4, 630),
   (19, 6, 5, 512)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c2_pass :
    ∀ e ∈ certRowsW_19_11_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 607), (19, 7, 1, 607), (19, 7, 2, 607), (19, 7, 3, 607), (19, 7, 4, 607),
   (19, 7, 5, 607), (19, 7, 6, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c3_pass :
    ∀ e ∈ certRowsW_19_11_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 573), (19, 8, 1, 573), (19, 8, 2, 573), (19, 8, 3, 573), (19, 8, 4, 573),
   (19, 8, 5, 573), (19, 8, 6, 573), (19, 8, 7, 479)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c4_pass :
    ∀ e ∈ certRowsW_19_11_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 531), (19, 9, 1, 531), (19, 9, 2, 531), (19, 9, 3, 531), (19, 9, 4, 531),
   (19, 9, 5, 531), (19, 9, 6, 531), (19, 9, 7, 531), (19, 9, 8, 445)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c5_pass :
    ∀ e ∈ certRowsW_19_11_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 481), (19, 10, 1, 481), (19, 10, 2, 481), (19, 10, 3, 481), (19, 10, 4, 481),
   (19, 10, 5, 481), (19, 10, 6, 481), (19, 10, 7, 481), (19, 10, 8, 481), (19, 10, 9, 403)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c6_pass :
    ∀ e ∈ certRowsW_19_11_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 426), (19, 11, 1, 426), (19, 11, 2, 426), (19, 11, 3, 426), (19, 11, 4, 426),
   (19, 11, 5, 426), (19, 11, 6, 426), (19, 11, 7, 426), (19, 11, 8, 426), (19, 11, 9, 426),
   (19, 11, 10, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c7_pass :
    ∀ e ∈ certRowsW_19_11_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 366), (19, 12, 1, 366), (19, 12, 2, 366), (19, 12, 3, 366), (19, 12, 4, 366),
   (19, 12, 5, 366), (19, 12, 6, 366), (19, 12, 7, 366), (19, 12, 8, 366), (19, 12, 9, 366),
   (19, 12, 10, 366), (19, 12, 11, 298)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c8_pass :
    ∀ e ∈ certRowsW_19_11_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 303), (19, 13, 1, 303), (19, 13, 2, 303), (19, 13, 3, 303), (19, 13, 4, 303),
   (19, 13, 5, 303), (19, 13, 6, 303), (19, 13, 7, 303), (19, 13, 8, 303), (19, 13, 9, 303),
   (19, 13, 10, 303), (19, 13, 11, 303)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c9_pass :
    ∀ e ∈ certRowsW_19_11_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c10_pass :
    ∀ e ∈ certRowsW_19_11_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 239), (19, 14, 1, 239), (19, 14, 2, 239), (19, 14, 3, 239), (19, 14, 4, 239),
   (19, 14, 5, 239), (19, 14, 6, 239), (19, 14, 7, 239), (19, 14, 8, 239), (19, 14, 9, 239),
   (19, 14, 10, 239), (19, 14, 11, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c11_pass :
    ∀ e ∈ certRowsW_19_11_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 239), (19, 14, 13, 175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c12_pass :
    ∀ e ∈ certRowsW_19_11_4_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 174), (19, 15, 1, 174), (19, 15, 2, 174), (19, 15, 3, 174), (19, 15, 4, 174),
   (19, 15, 5, 174), (19, 15, 6, 174), (19, 15, 7, 174), (19, 15, 8, 174), (19, 15, 9, 174),
   (19, 15, 10, 174), (19, 15, 11, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c13_pass :
    ∀ e ∈ certRowsW_19_11_4_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 174), (19, 15, 13, 174), (19, 15, 14, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c14_pass :
    ∀ e ∈ certRowsW_19_11_4_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 112), (19, 16, 1, 112), (19, 16, 2, 112), (19, 16, 3, 112), (19, 16, 4, 112),
   (19, 16, 5, 112), (19, 16, 6, 112), (19, 16, 7, 112), (19, 16, 8, 112), (19, 16, 9, 112),
   (19, 16, 10, 112), (19, 16, 11, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c15_pass :
    ∀ e ∈ certRowsW_19_11_4_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 112), (19, 16, 13, 112), (19, 16, 14, 89), (19, 16, 15, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c16_pass :
    ∀ e ∈ certRowsW_19_11_4_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c16 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_4_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 11, 35), (19, 17, 12, 31), (19, 17, 13, 26), (19, 17, 14, 19), (19, 17, 15, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_4_c17_pass :
    ∀ e ∈ certRowsW_19_11_4_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c17 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 630), (19, 4, 1, 630), (19, 4, 2, 630)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c0_pass :
    ∀ e ∈ certRowsW_19_3_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 635), (19, 5, 1, 635), (19, 5, 2, 635), (19, 5, 3, 635), (19, 5, 4, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c1_pass :
    ∀ e ∈ certRowsW_19_3_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 626), (19, 6, 1, 626), (19, 6, 2, 626), (19, 6, 3, 626), (19, 6, 4, 626),
   (19, 6, 5, 507)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c2_pass :
    ∀ e ∈ certRowsW_19_3_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 603), (19, 7, 1, 603), (19, 7, 2, 603), (19, 7, 3, 603), (19, 7, 4, 603),
   (19, 7, 5, 603), (19, 7, 6, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c3_pass :
    ∀ e ∈ certRowsW_19_3_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 569), (19, 8, 1, 569), (19, 8, 2, 569), (19, 8, 3, 569), (19, 8, 4, 569),
   (19, 8, 5, 569), (19, 8, 6, 569), (19, 8, 7, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c4_pass :
    ∀ e ∈ certRowsW_19_3_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 526), (19, 9, 1, 526), (19, 9, 2, 526), (19, 9, 3, 526), (19, 9, 4, 526),
   (19, 9, 5, 526), (19, 9, 6, 526), (19, 9, 7, 526), (19, 9, 8, 441)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c5_pass :
    ∀ e ∈ certRowsW_19_3_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 477), (19, 10, 1, 477), (19, 10, 2, 477), (19, 10, 3, 477), (19, 10, 4, 477),
   (19, 10, 5, 477), (19, 10, 6, 477), (19, 10, 7, 477), (19, 10, 8, 477), (19, 10, 9, 398)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c6_pass :
    ∀ e ∈ certRowsW_19_3_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 422), (19, 11, 1, 422), (19, 11, 2, 422), (19, 11, 3, 422), (19, 11, 4, 422),
   (19, 11, 5, 422), (19, 11, 6, 422), (19, 11, 7, 422), (19, 11, 8, 422), (19, 11, 9, 422),
   (19, 11, 10, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c7_pass :
    ∀ e ∈ certRowsW_19_3_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 362), (19, 12, 1, 362), (19, 12, 2, 362), (19, 12, 3, 362), (19, 12, 4, 362),
   (19, 12, 5, 362), (19, 12, 6, 362), (19, 12, 7, 362), (19, 12, 8, 362), (19, 12, 9, 362),
   (19, 12, 10, 362), (19, 12, 11, 294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c8_pass :
    ∀ e ∈ certRowsW_19_3_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 300), (19, 13, 1, 300), (19, 13, 2, 300), (19, 13, 3, 300), (19, 13, 4, 300),
   (19, 13, 5, 300), (19, 13, 6, 300), (19, 13, 7, 300), (19, 13, 8, 300), (19, 13, 9, 300),
   (19, 13, 10, 300), (19, 13, 11, 300)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c9_pass :
    ∀ e ∈ certRowsW_19_3_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c10_pass :
    ∀ e ∈ certRowsW_19_3_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 236), (19, 14, 1, 236), (19, 14, 2, 236), (19, 14, 3, 236), (19, 14, 4, 236),
   (19, 14, 5, 236), (19, 14, 6, 236), (19, 14, 7, 236), (19, 14, 8, 236), (19, 14, 9, 236),
   (19, 14, 10, 236), (19, 14, 11, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c11_pass :
    ∀ e ∈ certRowsW_19_3_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 236), (19, 14, 13, 172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c12_pass :
    ∀ e ∈ certRowsW_19_3_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c12 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 172), (19, 15, 1, 172), (19, 15, 2, 172), (19, 15, 3, 172), (19, 15, 4, 172),
   (19, 15, 5, 172), (19, 15, 6, 172), (19, 15, 7, 172), (19, 15, 8, 172), (19, 15, 9, 172),
   (19, 15, 10, 172), (19, 15, 11, 172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c13_pass :
    ∀ e ∈ certRowsW_19_3_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c13 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 172), (19, 15, 13, 172), (19, 15, 14, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c14_pass :
    ∀ e ∈ certRowsW_19_3_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c14 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 110), (19, 16, 1, 110), (19, 16, 2, 110), (19, 16, 3, 110), (19, 16, 4, 110),
   (19, 16, 5, 110), (19, 16, 6, 110), (19, 16, 7, 110), (19, 16, 8, 110), (19, 16, 9, 110),
   (19, 16, 10, 110), (19, 16, 11, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c15_pass :
    ∀ e ∈ certRowsW_19_3_1_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c15 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 110), (19, 16, 13, 110), (19, 16, 14, 87), (19, 16, 15, 44)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c16_pass :
    ∀ e ∈ certRowsW_19_3_1_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c16 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_3_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 10, 36), (19, 17, 11, 33), (19, 17, 12, 30), (19, 17, 13, 25), (19, 17, 14, 17),
   (19, 17, 15, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_3_1_c17_pass :
    ∀ e ∈ certRowsW_19_3_1_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c17 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_51_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 632), (19, 5, 1, 632), (19, 5, 2, 632), (19, 5, 3, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c0_pass :
    ∀ e ∈ certRowsW_19_51_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c0 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 622), (19, 6, 1, 622), (19, 6, 2, 622), (19, 6, 3, 622), (19, 6, 4, 622),
   (19, 6, 5, 504)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c1_pass :
    ∀ e ∈ certRowsW_19_51_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c1 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 599), (19, 7, 1, 599), (19, 7, 2, 599), (19, 7, 3, 599), (19, 7, 4, 599),
   (19, 7, 5, 599), (19, 7, 6, 494)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c2_pass :
    ∀ e ∈ certRowsW_19_51_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c2 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 566), (19, 8, 1, 566), (19, 8, 2, 566), (19, 8, 3, 566), (19, 8, 4, 566),
   (19, 8, 5, 566), (19, 8, 6, 566), (19, 8, 7, 471)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c3_pass :
    ∀ e ∈ certRowsW_19_51_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c3 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 523), (19, 9, 1, 523), (19, 9, 2, 523), (19, 9, 3, 523), (19, 9, 4, 523),
   (19, 9, 5, 523), (19, 9, 6, 523), (19, 9, 7, 523), (19, 9, 8, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c4_pass :
    ∀ e ∈ certRowsW_19_51_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c4 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 474), (19, 10, 1, 474), (19, 10, 2, 474), (19, 10, 3, 474), (19, 10, 4, 474),
   (19, 10, 5, 474), (19, 10, 6, 474), (19, 10, 7, 474), (19, 10, 8, 474), (19, 10, 9, 395)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c5_pass :
    ∀ e ∈ certRowsW_19_51_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c5 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 419), (19, 11, 1, 419), (19, 11, 2, 419), (19, 11, 3, 419), (19, 11, 4, 419),
   (19, 11, 5, 419), (19, 11, 6, 419), (19, 11, 7, 419), (19, 11, 8, 419), (19, 11, 9, 419),
   (19, 11, 10, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c6_pass :
    ∀ e ∈ certRowsW_19_51_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c6 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 360), (19, 12, 1, 360), (19, 12, 2, 360), (19, 12, 3, 360), (19, 12, 4, 360),
   (19, 12, 5, 360), (19, 12, 6, 360), (19, 12, 7, 360), (19, 12, 8, 360), (19, 12, 9, 360),
   (19, 12, 10, 360), (19, 12, 11, 291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c7_pass :
    ∀ e ∈ certRowsW_19_51_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c7 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 298), (19, 13, 1, 298), (19, 13, 2, 298), (19, 13, 3, 298), (19, 13, 4, 298),
   (19, 13, 5, 298), (19, 13, 6, 298), (19, 13, 7, 298), (19, 13, 8, 298), (19, 13, 9, 298),
   (19, 13, 10, 298), (19, 13, 11, 298)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c8_pass :
    ∀ e ∈ certRowsW_19_51_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c8 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c9_pass :
    ∀ e ∈ certRowsW_19_51_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c9 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 234), (19, 14, 1, 234), (19, 14, 2, 234), (19, 14, 3, 234), (19, 14, 4, 234),
   (19, 14, 5, 234), (19, 14, 6, 234), (19, 14, 7, 234), (19, 14, 8, 234), (19, 14, 9, 234),
   (19, 14, 10, 234), (19, 14, 11, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c10_pass :
    ∀ e ∈ certRowsW_19_51_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c10 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 234), (19, 14, 13, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c11_pass :
    ∀ e ∈ certRowsW_19_51_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c11 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 170), (19, 15, 1, 170), (19, 15, 2, 170), (19, 15, 3, 170), (19, 15, 4, 170),
   (19, 15, 5, 170), (19, 15, 6, 170), (19, 15, 7, 170), (19, 15, 8, 170), (19, 15, 9, 170),
   (19, 15, 10, 170), (19, 15, 11, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c12_pass :
    ∀ e ∈ certRowsW_19_51_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c12 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 170), (19, 15, 13, 170), (19, 15, 14, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c13_pass :
    ∀ e ∈ certRowsW_19_51_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c13 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 109), (19, 16, 1, 109), (19, 16, 2, 109), (19, 16, 3, 109), (19, 16, 4, 109),
   (19, 16, 5, 109), (19, 16, 6, 109), (19, 16, 7, 109), (19, 16, 8, 109), (19, 16, 9, 109),
   (19, 16, 10, 109), (19, 16, 11, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c14_pass :
    ∀ e ∈ certRowsW_19_51_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c14 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 109), (19, 16, 13, 109), (19, 16, 14, 86), (19, 16, 15, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c15_pass :
    ∀ e ∈ certRowsW_19_51_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c15 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 10, 35), (19, 17, 12, 29), (19, 17, 13, 24), (19, 17, 14, 16), (19, 17, 15, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c16_pass :
    ∀ e ∈ certRowsW_19_51_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c16 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 628), (19, 4, 1, 628), (19, 4, 2, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c0_pass :
    ∀ e ∈ certRowsW_19_53_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c0 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 630), (19, 5, 1, 630), (19, 5, 2, 630), (19, 5, 3, 630), (19, 5, 4, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c1_pass :
    ∀ e ∈ certRowsW_19_53_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c1 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 620), (19, 6, 1, 620), (19, 6, 2, 620), (19, 6, 3, 620), (19, 6, 4, 620),
   (19, 6, 5, 502)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c2_pass :
    ∀ e ∈ certRowsW_19_53_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c2 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 597), (19, 7, 1, 597), (19, 7, 2, 597), (19, 7, 3, 597), (19, 7, 4, 597),
   (19, 7, 5, 597), (19, 7, 6, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c3_pass :
    ∀ e ∈ certRowsW_19_53_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c3 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 564), (19, 8, 1, 564), (19, 8, 2, 564), (19, 8, 3, 564), (19, 8, 4, 564),
   (19, 8, 5, 564), (19, 8, 6, 564), (19, 8, 7, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c4_pass :
    ∀ e ∈ certRowsW_19_53_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c4 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 522), (19, 9, 1, 522), (19, 9, 2, 522), (19, 9, 3, 522), (19, 9, 4, 522),
   (19, 9, 5, 522), (19, 9, 6, 522), (19, 9, 7, 522), (19, 9, 8, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c5_pass :
    ∀ e ∈ certRowsW_19_53_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c5 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 472), (19, 10, 1, 472), (19, 10, 2, 472), (19, 10, 3, 472), (19, 10, 4, 472),
   (19, 10, 5, 472), (19, 10, 6, 472), (19, 10, 7, 472), (19, 10, 8, 472), (19, 10, 9, 394)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c6_pass :
    ∀ e ∈ certRowsW_19_53_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c6 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 10, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c7_pass :
    ∀ e ∈ certRowsW_19_53_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c7 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 296), (19, 13, 1, 296), (19, 13, 2, 296), (19, 13, 3, 296), (19, 13, 4, 296),
   (19, 13, 5, 296), (19, 13, 6, 296), (19, 13, 7, 296), (19, 13, 8, 296), (19, 13, 9, 296),
   (19, 13, 10, 296), (19, 13, 11, 296)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c8_pass :
    ∀ e ∈ certRowsW_19_53_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c8 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 13, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c9_pass :
    ∀ e ∈ certRowsW_19_53_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c9 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 169), (19, 15, 1, 169), (19, 15, 2, 169), (19, 15, 3, 169), (19, 15, 4, 169),
   (19, 15, 5, 169), (19, 15, 6, 169), (19, 15, 7, 169), (19, 15, 8, 169), (19, 15, 9, 169),
   (19, 15, 10, 169), (19, 15, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c10_pass :
    ∀ e ∈ certRowsW_19_53_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c10 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 169), (19, 15, 13, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c11_pass :
    ∀ e ∈ certRowsW_19_53_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c11 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 108), (19, 16, 1, 108), (19, 16, 2, 108), (19, 16, 3, 108), (19, 16, 4, 108),
   (19, 16, 5, 108), (19, 16, 6, 108), (19, 16, 7, 108), (19, 16, 8, 108), (19, 16, 9, 108),
   (19, 16, 10, 108), (19, 16, 11, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c12_pass :
    ∀ e ∈ certRowsW_19_53_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c12 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 108), (19, 16, 13, 108), (19, 16, 14, 85), (19, 16, 15, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c13_pass :
    ∀ e ∈ certRowsW_19_53_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c13 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 11, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c14_pass :
    ∀ e ∈ certRowsW_19_53_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c14 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 629), (19, 5, 1, 629), (19, 5, 2, 629), (19, 5, 3, 629)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c0_pass :
    ∀ e ∈ certRowsW_19_27_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 619), (19, 6, 1, 619), (19, 6, 2, 619), (19, 6, 3, 619), (19, 6, 4, 619),
   (19, 6, 5, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c1_pass :
    ∀ e ∈ certRowsW_19_27_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 6, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c2_pass :
    ∀ e ∈ certRowsW_19_27_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 563), (19, 8, 1, 563), (19, 8, 2, 563), (19, 8, 3, 563), (19, 8, 4, 563),
   (19, 8, 5, 563), (19, 8, 6, 563)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c3_pass :
    ∀ e ∈ certRowsW_19_27_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 521), (19, 9, 1, 521), (19, 9, 2, 521), (19, 9, 3, 521), (19, 9, 4, 521),
   (19, 9, 5, 521), (19, 9, 6, 521), (19, 9, 7, 521), (19, 9, 8, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c4_pass :
    ∀ e ∈ certRowsW_19_27_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 471), (19, 10, 1, 471), (19, 10, 2, 471), (19, 10, 3, 471), (19, 10, 4, 471),
   (19, 10, 5, 471), (19, 10, 6, 471), (19, 10, 7, 471), (19, 10, 8, 471), (19, 10, 9, 393)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c5_pass :
    ∀ e ∈ certRowsW_19_27_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 417), (19, 11, 1, 417), (19, 11, 2, 417), (19, 11, 3, 417), (19, 11, 4, 417),
   (19, 11, 5, 417), (19, 11, 6, 417), (19, 11, 7, 417), (19, 11, 8, 417), (19, 11, 9, 417),
   (19, 11, 10, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c6_pass :
    ∀ e ∈ certRowsW_19_27_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 358), (19, 12, 1, 358), (19, 12, 2, 358), (19, 12, 3, 358), (19, 12, 4, 358),
   (19, 12, 5, 358), (19, 12, 6, 358), (19, 12, 7, 358), (19, 12, 8, 358), (19, 12, 9, 358),
   (19, 12, 10, 358), (19, 12, 11, 289)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c7_pass :
    ∀ e ∈ certRowsW_19_27_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c8_pass :
    ∀ e ∈ certRowsW_19_27_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 232), (19, 14, 1, 232), (19, 14, 2, 232), (19, 14, 3, 232), (19, 14, 4, 232),
   (19, 14, 5, 232), (19, 14, 6, 232), (19, 14, 7, 232), (19, 14, 8, 232), (19, 14, 9, 232),
   (19, 14, 10, 232), (19, 14, 11, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c9_pass :
    ∀ e ∈ certRowsW_19_27_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c10_pass :
    ∀ e ∈ certRowsW_19_27_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 14, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c11_pass :
    ∀ e ∈ certRowsW_19_27_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 28), (19, 17, 13, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c12_pass :
    ∀ e ∈ certRowsW_19_27_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_55_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 628), (19, 5, 1, 628), (19, 5, 2, 628), (19, 5, 3, 628)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c0_pass :
    ∀ e ∈ certRowsW_19_55_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c0 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 618), (19, 6, 1, 618), (19, 6, 2, 618), (19, 6, 3, 618), (19, 6, 4, 618),
   (19, 6, 5, 500)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c1_pass :
    ∀ e ∈ certRowsW_19_55_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c1 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 596), (19, 7, 1, 596), (19, 7, 2, 596), (19, 7, 3, 596), (19, 7, 4, 596),
   (19, 7, 5, 596), (19, 7, 6, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c2_pass :
    ∀ e ∈ certRowsW_19_55_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c2 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 562), (19, 8, 1, 562), (19, 8, 2, 562), (19, 8, 3, 562), (19, 8, 4, 562),
   (19, 8, 5, 562), (19, 8, 6, 562), (19, 8, 7, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c3_pass :
    ∀ e ∈ certRowsW_19_55_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c3 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 520), (19, 9, 1, 520), (19, 9, 2, 520), (19, 9, 3, 520), (19, 9, 4, 520),
   (19, 9, 5, 520), (19, 9, 6, 520), (19, 9, 7, 520), (19, 9, 8, 434)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c4_pass :
    ∀ e ∈ certRowsW_19_55_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c4 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 470), (19, 10, 1, 470), (19, 10, 2, 470), (19, 10, 3, 470), (19, 10, 4, 470),
   (19, 10, 5, 470), (19, 10, 6, 470), (19, 10, 7, 470), (19, 10, 8, 470), (19, 10, 9, 392)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c5_pass :
    ∀ e ∈ certRowsW_19_55_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c5 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 416), (19, 11, 1, 416), (19, 11, 2, 416), (19, 11, 3, 416), (19, 11, 4, 416),
   (19, 11, 5, 416), (19, 11, 6, 416), (19, 11, 7, 416), (19, 11, 8, 416), (19, 11, 9, 416),
   (19, 11, 10, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c6_pass :
    ∀ e ∈ certRowsW_19_55_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c6 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 357), (19, 12, 1, 357), (19, 12, 2, 357), (19, 12, 3, 357), (19, 12, 4, 357),
   (19, 12, 5, 357), (19, 12, 6, 357), (19, 12, 7, 357), (19, 12, 8, 357), (19, 12, 9, 357),
   (19, 12, 10, 357), (19, 12, 11, 288)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c7_pass :
    ∀ e ∈ certRowsW_19_55_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c7 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 295), (19, 13, 1, 295), (19, 13, 2, 295), (19, 13, 3, 295), (19, 13, 4, 295),
   (19, 13, 5, 295), (19, 13, 6, 295), (19, 13, 7, 295), (19, 13, 8, 295), (19, 13, 9, 295),
   (19, 13, 10, 295), (19, 13, 11, 295)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c8_pass :
    ∀ e ∈ certRowsW_19_55_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c8 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c9_pass :
    ∀ e ∈ certRowsW_19_55_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c9 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 231), (19, 14, 1, 231), (19, 14, 2, 231), (19, 14, 3, 231), (19, 14, 4, 231),
   (19, 14, 5, 231), (19, 14, 6, 231), (19, 14, 7, 231), (19, 14, 8, 231), (19, 14, 9, 231),
   (19, 14, 10, 231), (19, 14, 11, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c10_pass :
    ∀ e ∈ certRowsW_19_55_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c10 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 231), (19, 14, 13, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c11_pass :
    ∀ e ∈ certRowsW_19_55_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c11 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 168), (19, 15, 1, 168), (19, 15, 2, 168), (19, 15, 3, 168), (19, 15, 4, 168),
   (19, 15, 5, 168), (19, 15, 6, 168), (19, 15, 7, 168), (19, 15, 8, 168), (19, 15, 9, 168),
   (19, 15, 10, 168), (19, 15, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c12_pass :
    ∀ e ∈ certRowsW_19_55_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c12 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 168), (19, 15, 13, 168), (19, 15, 14, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c13_pass :
    ∀ e ∈ certRowsW_19_55_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c13 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 107), (19, 16, 1, 107), (19, 16, 2, 107), (19, 16, 3, 107), (19, 16, 4, 107),
   (19, 16, 5, 107), (19, 16, 6, 107), (19, 16, 7, 107), (19, 16, 8, 107), (19, 16, 9, 107),
   (19, 16, 10, 107), (19, 16, 11, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c14_pass :
    ∀ e ∈ certRowsW_19_55_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c14 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 107), (19, 16, 13, 107), (19, 16, 14, 84), (19, 16, 15, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c15_pass :
    ∀ e ∈ certRowsW_19_55_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c15 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 9, 36), (19, 17, 10, 34), (19, 17, 11, 31), (19, 17, 14, 15), (19, 17, 15, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c16_pass :
    ∀ e ∈ certRowsW_19_55_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c16 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 627), (19, 4, 1, 627), (19, 4, 2, 627)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c0_pass :
    ∀ e ∈ certRowsW_19_57_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c0 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 626), (19, 5, 1, 626), (19, 5, 2, 626), (19, 5, 3, 626), (19, 5, 4, 499)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c1_pass :
    ∀ e ∈ certRowsW_19_57_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c1 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 617), (19, 6, 1, 617), (19, 6, 2, 617), (19, 6, 3, 617), (19, 6, 4, 617),
   (19, 6, 5, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c2_pass :
    ∀ e ∈ certRowsW_19_57_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c2 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 594), (19, 7, 1, 594), (19, 7, 2, 594), (19, 7, 3, 594), (19, 7, 4, 594),
   (19, 7, 5, 594), (19, 7, 6, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c3_pass :
    ∀ e ∈ certRowsW_19_57_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c3 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 560), (19, 8, 1, 560), (19, 8, 2, 560), (19, 8, 3, 560), (19, 8, 4, 560),
   (19, 8, 5, 560), (19, 8, 6, 560), (19, 8, 7, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c4_pass :
    ∀ e ∈ certRowsW_19_57_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c4 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 518), (19, 9, 1, 518), (19, 9, 2, 518), (19, 9, 3, 518), (19, 9, 4, 518),
   (19, 9, 5, 518), (19, 9, 6, 518), (19, 9, 7, 518), (19, 9, 8, 432)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c5_pass :
    ∀ e ∈ certRowsW_19_57_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c5 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 469), (19, 10, 1, 469), (19, 10, 2, 469), (19, 10, 3, 469), (19, 10, 4, 469),
   (19, 10, 5, 469), (19, 10, 6, 469), (19, 10, 7, 469), (19, 10, 8, 469), (19, 10, 9, 390)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c6_pass :
    ∀ e ∈ certRowsW_19_57_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c6 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 414), (19, 11, 1, 414), (19, 11, 2, 414), (19, 11, 3, 414), (19, 11, 4, 414),
   (19, 11, 5, 414), (19, 11, 6, 414), (19, 11, 7, 414), (19, 11, 8, 414), (19, 11, 9, 414),
   (19, 11, 10, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c7_pass :
    ∀ e ∈ certRowsW_19_57_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c7 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 355), (19, 12, 1, 355), (19, 12, 2, 355), (19, 12, 3, 355), (19, 12, 4, 355),
   (19, 12, 5, 355), (19, 12, 6, 355), (19, 12, 7, 355), (19, 12, 8, 355), (19, 12, 9, 355),
   (19, 12, 10, 355), (19, 12, 11, 286)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c8_pass :
    ∀ e ∈ certRowsW_19_57_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c8 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 293), (19, 13, 1, 293), (19, 13, 2, 293), (19, 13, 3, 293), (19, 13, 4, 293),
   (19, 13, 5, 293), (19, 13, 6, 293), (19, 13, 7, 293), (19, 13, 8, 293), (19, 13, 9, 293),
   (19, 13, 10, 293), (19, 13, 11, 293)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c9_pass :
    ∀ e ∈ certRowsW_19_57_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c9 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c10_pass :
    ∀ e ∈ certRowsW_19_57_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c10 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 230), (19, 14, 1, 230), (19, 14, 2, 230), (19, 14, 3, 230), (19, 14, 4, 230),
   (19, 14, 5, 230), (19, 14, 6, 230), (19, 14, 7, 230), (19, 14, 8, 230), (19, 14, 9, 230),
   (19, 14, 10, 230), (19, 14, 11, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c11_pass :
    ∀ e ∈ certRowsW_19_57_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c11 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 230), (19, 14, 13, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c12_pass :
    ∀ e ∈ certRowsW_19_57_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c12 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 167), (19, 15, 1, 167), (19, 15, 2, 167), (19, 15, 3, 167), (19, 15, 4, 167),
   (19, 15, 5, 167), (19, 15, 6, 167), (19, 15, 7, 167), (19, 15, 8, 167), (19, 15, 9, 167),
   (19, 15, 10, 167), (19, 15, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c13_pass :
    ∀ e ∈ certRowsW_19_57_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c13 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 167), (19, 15, 13, 167), (19, 15, 14, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c14_pass :
    ∀ e ∈ certRowsW_19_57_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c14 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 106), (19, 16, 1, 106), (19, 16, 2, 106), (19, 16, 3, 106), (19, 16, 4, 106),
   (19, 16, 5, 106), (19, 16, 6, 106), (19, 16, 7, 106), (19, 16, 8, 106), (19, 16, 9, 106),
   (19, 16, 10, 106), (19, 16, 11, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c15_pass :
    ∀ e ∈ certRowsW_19_57_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c15 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 106), (19, 16, 13, 106), (19, 16, 14, 83), (19, 16, 15, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c16_pass :
    ∀ e ∈ certRowsW_19_57_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c16 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_57_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 9, 35), (19, 17, 10, 33), (19, 17, 11, 30), (19, 17, 12, 27), (19, 17, 13, 22),
   (19, 17, 14, 14), (19, 17, 15, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_57_16_c17_pass :
    ∀ e ∈ certRowsW_19_57_16_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c17 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 624), (19, 5, 1, 624), (19, 5, 2, 624), (19, 5, 3, 624)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c0_pass :
    ∀ e ∈ certRowsW_19_61_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c0 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 613), (19, 6, 1, 613), (19, 6, 2, 613), (19, 6, 3, 613), (19, 6, 4, 613),
   (19, 6, 5, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c1_pass :
    ∀ e ∈ certRowsW_19_61_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c1 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 590), (19, 7, 1, 590), (19, 7, 2, 590), (19, 7, 3, 590), (19, 7, 4, 590),
   (19, 7, 5, 590), (19, 7, 6, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c2_pass :
    ∀ e ∈ certRowsW_19_61_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c2 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 557), (19, 8, 1, 557), (19, 8, 2, 557), (19, 8, 3, 557), (19, 8, 4, 557),
   (19, 8, 5, 557), (19, 8, 6, 557), (19, 8, 7, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c3_pass :
    ∀ e ∈ certRowsW_19_61_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c3 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 515), (19, 9, 1, 515), (19, 9, 2, 515), (19, 9, 3, 515), (19, 9, 4, 515),
   (19, 9, 5, 515), (19, 9, 6, 515), (19, 9, 7, 515), (19, 9, 8, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c4_pass :
    ∀ e ∈ certRowsW_19_61_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c4 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 466), (19, 10, 1, 466), (19, 10, 2, 466), (19, 10, 3, 466), (19, 10, 4, 466),
   (19, 10, 5, 466), (19, 10, 6, 466), (19, 10, 7, 466), (19, 10, 8, 466), (19, 10, 9, 387)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c5_pass :
    ∀ e ∈ certRowsW_19_61_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c5 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 411), (19, 11, 1, 411), (19, 11, 2, 411), (19, 11, 3, 411), (19, 11, 4, 411),
   (19, 11, 5, 411), (19, 11, 6, 411), (19, 11, 7, 411), (19, 11, 8, 411), (19, 11, 9, 411),
   (19, 11, 10, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c6_pass :
    ∀ e ∈ certRowsW_19_61_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c6 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 353), (19, 12, 1, 353), (19, 12, 2, 353), (19, 12, 3, 353), (19, 12, 4, 353),
   (19, 12, 5, 353), (19, 12, 6, 353), (19, 12, 7, 353), (19, 12, 8, 353), (19, 12, 9, 353),
   (19, 12, 10, 353), (19, 12, 11, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c7_pass :
    ∀ e ∈ certRowsW_19_61_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c7 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 291), (19, 13, 1, 291), (19, 13, 2, 291), (19, 13, 3, 291), (19, 13, 4, 291),
   (19, 13, 5, 291), (19, 13, 6, 291), (19, 13, 7, 291), (19, 13, 8, 291), (19, 13, 9, 291),
   (19, 13, 10, 291), (19, 13, 11, 291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c8_pass :
    ∀ e ∈ certRowsW_19_61_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c8 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c9_pass :
    ∀ e ∈ certRowsW_19_61_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c9 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 228), (19, 14, 1, 228), (19, 14, 2, 228), (19, 14, 3, 228), (19, 14, 4, 228),
   (19, 14, 5, 228), (19, 14, 6, 228), (19, 14, 7, 228), (19, 14, 8, 228), (19, 14, 9, 228),
   (19, 14, 10, 228), (19, 14, 11, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c10_pass :
    ∀ e ∈ certRowsW_19_61_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c10 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 228), (19, 14, 13, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c11_pass :
    ∀ e ∈ certRowsW_19_61_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c11 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 165), (19, 15, 1, 165), (19, 15, 2, 165), (19, 15, 3, 165), (19, 15, 4, 165),
   (19, 15, 5, 165), (19, 15, 6, 165), (19, 15, 7, 165), (19, 15, 8, 165), (19, 15, 9, 165),
   (19, 15, 10, 165), (19, 15, 11, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c12_pass :
    ∀ e ∈ certRowsW_19_61_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c12 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 165), (19, 15, 13, 165), (19, 15, 14, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c13_pass :
    ∀ e ∈ certRowsW_19_61_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c13 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 105), (19, 16, 1, 105), (19, 16, 2, 105), (19, 16, 3, 105), (19, 16, 4, 105),
   (19, 16, 5, 105), (19, 16, 6, 105), (19, 16, 7, 105), (19, 16, 8, 105), (19, 16, 9, 105),
   (19, 16, 10, 105), (19, 16, 11, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c14_pass :
    ∀ e ∈ certRowsW_19_61_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c14 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 105), (19, 16, 13, 105), (19, 16, 14, 82), (19, 16, 15, 37)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c15_pass :
    ∀ e ∈ certRowsW_19_61_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c15 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 8, 36), (19, 17, 9, 34), (19, 17, 10, 32), (19, 17, 11, 29), (19, 17, 12, 26),
   (19, 17, 13, 21), (19, 17, 14, 13), (19, 17, 15, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_61_16_c16_pass :
    ∀ e ∈ certRowsW_19_61_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c16 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 606), (19, 6, 1, 606), (19, 6, 2, 606), (19, 6, 3, 606), (19, 6, 4, 606)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c0_pass :
    ∀ e ∈ certRowsW_19_69_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c0 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 583), (19, 7, 1, 583), (19, 7, 2, 583), (19, 7, 3, 583), (19, 7, 4, 583),
   (19, 7, 5, 583), (19, 7, 6, 478)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c1_pass :
    ∀ e ∈ certRowsW_19_69_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c1 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 550), (19, 8, 1, 550), (19, 8, 2, 550), (19, 8, 3, 550), (19, 8, 4, 550),
   (19, 8, 5, 550), (19, 8, 6, 550), (19, 8, 7, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c2_pass :
    ∀ e ∈ certRowsW_19_69_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c2 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 508), (19, 9, 1, 508), (19, 9, 2, 508), (19, 9, 3, 508), (19, 9, 4, 508),
   (19, 9, 5, 508), (19, 9, 6, 508), (19, 9, 7, 508), (19, 9, 8, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c3_pass :
    ∀ e ∈ certRowsW_19_69_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c3 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 460), (19, 10, 1, 460), (19, 10, 2, 460), (19, 10, 3, 460), (19, 10, 4, 460),
   (19, 10, 5, 460), (19, 10, 6, 460), (19, 10, 7, 460), (19, 10, 8, 460), (19, 10, 9, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c4_pass :
    ∀ e ∈ certRowsW_19_69_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c4 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 406), (19, 11, 1, 406), (19, 11, 2, 406), (19, 11, 3, 406), (19, 11, 4, 406),
   (19, 11, 5, 406), (19, 11, 6, 406), (19, 11, 7, 406), (19, 11, 8, 406), (19, 11, 9, 406),
   (19, 11, 10, 332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c5_pass :
    ∀ e ∈ certRowsW_19_69_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c5 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 348), (19, 12, 1, 348), (19, 12, 2, 348), (19, 12, 3, 348), (19, 12, 4, 348),
   (19, 12, 5, 348), (19, 12, 6, 348), (19, 12, 7, 348), (19, 12, 8, 348), (19, 12, 9, 348),
   (19, 12, 10, 348), (19, 12, 11, 278)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c6_pass :
    ∀ e ∈ certRowsW_19_69_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c6 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 287), (19, 13, 1, 287), (19, 13, 2, 287), (19, 13, 3, 287), (19, 13, 4, 287),
   (19, 13, 5, 287), (19, 13, 6, 287), (19, 13, 7, 287), (19, 13, 8, 287), (19, 13, 9, 287),
   (19, 13, 10, 287), (19, 13, 11, 287)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c7_pass :
    ∀ e ∈ certRowsW_19_69_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c7 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c8_pass :
    ∀ e ∈ certRowsW_19_69_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c8 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 224), (19, 14, 1, 224), (19, 14, 2, 224), (19, 14, 3, 224), (19, 14, 4, 224),
   (19, 14, 5, 224), (19, 14, 6, 224), (19, 14, 7, 224), (19, 14, 8, 224), (19, 14, 9, 224),
   (19, 14, 10, 224), (19, 14, 11, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c9_pass :
    ∀ e ∈ certRowsW_19_69_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c9 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 224), (19, 14, 13, 159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c10_pass :
    ∀ e ∈ certRowsW_19_69_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c10 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 162), (19, 15, 1, 162), (19, 15, 2, 162), (19, 15, 3, 162), (19, 15, 4, 162),
   (19, 15, 5, 162), (19, 15, 6, 162), (19, 15, 7, 162), (19, 15, 8, 162), (19, 15, 9, 162),
   (19, 15, 10, 162), (19, 15, 11, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c11_pass :
    ∀ e ∈ certRowsW_19_69_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c11 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 162), (19, 15, 13, 162), (19, 15, 14, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c12_pass :
    ∀ e ∈ certRowsW_19_69_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c12 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 102), (19, 16, 1, 102), (19, 16, 2, 102), (19, 16, 3, 102), (19, 16, 4, 102),
   (19, 16, 5, 102), (19, 16, 6, 102), (19, 16, 7, 102), (19, 16, 8, 102), (19, 16, 9, 102),
   (19, 16, 10, 102), (19, 16, 11, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c13_pass :
    ∀ e ∈ certRowsW_19_69_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c13 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 102), (19, 16, 13, 102), (19, 16, 14, 79), (19, 16, 15, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c14_pass :
    ∀ e ∈ certRowsW_19_69_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c14 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_69_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 34), (19, 17, 9, 32), (19, 17, 10, 30),
   (19, 17, 11, 27), (19, 17, 12, 24), (19, 17, 13, 19), (19, 17, 14, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_69_16_c15_pass :
    ∀ e ∈ certRowsW_19_69_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_69_16_c15 (by decide +kernel)
  rwa [show (((69 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((69 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 576), (19, 7, 1, 576), (19, 7, 2, 576), (19, 7, 3, 576), (19, 7, 4, 576),
   (19, 7, 5, 576)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c0_pass :
    ∀ e ∈ certRowsW_19_79_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c0 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 543), (19, 8, 1, 543), (19, 8, 2, 543), (19, 8, 3, 543), (19, 8, 4, 543),
   (19, 8, 5, 543), (19, 8, 6, 543), (19, 8, 7, 448)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c1_pass :
    ∀ e ∈ certRowsW_19_79_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c1 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 502), (19, 9, 1, 502), (19, 9, 2, 502), (19, 9, 3, 502), (19, 9, 4, 502),
   (19, 9, 5, 502), (19, 9, 6, 502), (19, 9, 7, 502), (19, 9, 8, 415)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c2_pass :
    ∀ e ∈ certRowsW_19_79_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c2 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 454), (19, 10, 1, 454), (19, 10, 2, 454), (19, 10, 3, 454), (19, 10, 4, 454),
   (19, 10, 5, 454), (19, 10, 6, 454), (19, 10, 7, 454), (19, 10, 8, 454), (19, 10, 9, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c3_pass :
    ∀ e ∈ certRowsW_19_79_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c3 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 400), (19, 11, 1, 400), (19, 11, 2, 400), (19, 11, 3, 400), (19, 11, 4, 400),
   (19, 11, 5, 400), (19, 11, 6, 400), (19, 11, 7, 400), (19, 11, 8, 400), (19, 11, 9, 400),
   (19, 11, 10, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c4_pass :
    ∀ e ∈ certRowsW_19_79_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c4 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 342), (19, 12, 1, 342), (19, 12, 2, 342), (19, 12, 3, 342), (19, 12, 4, 342),
   (19, 12, 5, 342), (19, 12, 6, 342), (19, 12, 7, 342), (19, 12, 8, 342), (19, 12, 9, 342),
   (19, 12, 10, 342), (19, 12, 11, 272)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c5_pass :
    ∀ e ∈ certRowsW_19_79_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c5 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 282), (19, 13, 1, 282), (19, 13, 2, 282), (19, 13, 3, 282), (19, 13, 4, 282),
   (19, 13, 5, 282), (19, 13, 6, 282), (19, 13, 7, 282), (19, 13, 8, 282), (19, 13, 9, 282),
   (19, 13, 10, 282), (19, 13, 11, 282)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c6_pass :
    ∀ e ∈ certRowsW_19_79_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c6 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c7_pass :
    ∀ e ∈ certRowsW_19_79_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c7 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 220), (19, 14, 1, 220), (19, 14, 2, 220), (19, 14, 3, 220), (19, 14, 4, 220),
   (19, 14, 5, 220), (19, 14, 6, 220), (19, 14, 7, 220), (19, 14, 8, 220), (19, 14, 9, 220),
   (19, 14, 10, 220), (19, 14, 11, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c8_pass :
    ∀ e ∈ certRowsW_19_79_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c8 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 220), (19, 14, 13, 154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c9_pass :
    ∀ e ∈ certRowsW_19_79_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c9 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 159), (19, 15, 1, 159), (19, 15, 2, 159), (19, 15, 3, 159), (19, 15, 4, 159),
   (19, 15, 5, 159), (19, 15, 6, 159), (19, 15, 7, 159), (19, 15, 8, 159), (19, 15, 9, 159),
   (19, 15, 10, 159), (19, 15, 11, 159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c10_pass :
    ∀ e ∈ certRowsW_19_79_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c10 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 159), (19, 15, 13, 159), (19, 15, 14, 92)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c11_pass :
    ∀ e ∈ certRowsW_19_79_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c11 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 100), (19, 16, 1, 100), (19, 16, 2, 100), (19, 16, 3, 100), (19, 16, 4, 100),
   (19, 16, 5, 100), (19, 16, 6, 100), (19, 16, 7, 100), (19, 16, 8, 100), (19, 16, 9, 100),
   (19, 16, 10, 100), (19, 16, 11, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c12_pass :
    ∀ e ∈ certRowsW_19_79_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c12 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 100), (19, 16, 13, 100), (19, 16, 14, 76), (19, 16, 15, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c13_pass :
    ∀ e ∈ certRowsW_19_79_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c13 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_79_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 5, 36), (19, 17, 6, 35), (19, 17, 7, 34), (19, 17, 8, 32), (19, 17, 9, 31),
   (19, 17, 10, 28), (19, 17, 11, 26), (19, 17, 12, 22), (19, 17, 13, 17), (19, 17, 14, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_79_16_c14_pass :
    ∀ e ∈ certRowsW_19_79_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_79_16_c14 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_19_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 573), (19, 7, 1, 573), (19, 7, 2, 573), (19, 7, 3, 573), (19, 7, 4, 573),
   (19, 7, 5, 573)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c0_pass :
    ∀ e ∈ certRowsW_19_11_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 538), (19, 8, 1, 538), (19, 8, 2, 538), (19, 8, 3, 538), (19, 8, 4, 538),
   (19, 8, 5, 538), (19, 8, 6, 538), (19, 8, 7, 445)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c1_pass :
    ∀ e ∈ certRowsW_19_11_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 497), (19, 9, 1, 497), (19, 9, 2, 497), (19, 9, 3, 497), (19, 9, 4, 497),
   (19, 9, 5, 497), (19, 9, 6, 497), (19, 9, 7, 497), (19, 9, 8, 410)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c2_pass :
    ∀ e ∈ certRowsW_19_11_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 449), (19, 10, 1, 449), (19, 10, 2, 449), (19, 10, 3, 449), (19, 10, 4, 449),
   (19, 10, 5, 449), (19, 10, 6, 449), (19, 10, 7, 449), (19, 10, 8, 449), (19, 10, 9, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c3_pass :
    ∀ e ∈ certRowsW_19_11_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 396), (19, 11, 1, 396), (19, 11, 2, 396), (19, 11, 3, 396), (19, 11, 4, 396),
   (19, 11, 5, 396), (19, 11, 6, 396), (19, 11, 7, 396), (19, 11, 8, 396), (19, 11, 9, 396),
   (19, 11, 10, 321)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c4_pass :
    ∀ e ∈ certRowsW_19_11_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 338), (19, 12, 1, 338), (19, 12, 2, 338), (19, 12, 3, 338), (19, 12, 4, 338),
   (19, 12, 5, 338), (19, 12, 6, 338), (19, 12, 7, 338), (19, 12, 8, 338), (19, 12, 9, 338),
   (19, 12, 10, 338), (19, 12, 11, 268)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c5_pass :
    ∀ e ∈ certRowsW_19_11_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 278), (19, 13, 1, 278), (19, 13, 2, 278), (19, 13, 3, 278), (19, 13, 4, 278),
   (19, 13, 5, 278), (19, 13, 6, 278), (19, 13, 7, 278), (19, 13, 8, 278), (19, 13, 9, 278),
   (19, 13, 10, 278), (19, 13, 11, 278)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c6_pass :
    ∀ e ∈ certRowsW_19_11_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c7_pass :
    ∀ e ∈ certRowsW_19_11_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 217), (19, 14, 1, 217), (19, 14, 2, 217), (19, 14, 3, 217), (19, 14, 4, 217),
   (19, 14, 5, 217), (19, 14, 6, 217), (19, 14, 7, 217), (19, 14, 8, 217), (19, 14, 9, 217),
   (19, 14, 10, 217), (19, 14, 11, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c8_pass :
    ∀ e ∈ certRowsW_19_11_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 217), (19, 14, 13, 150)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c9_pass :
    ∀ e ∈ certRowsW_19_11_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 156), (19, 15, 1, 156), (19, 15, 2, 156), (19, 15, 3, 156), (19, 15, 4, 156),
   (19, 15, 5, 156), (19, 15, 6, 156), (19, 15, 7, 156), (19, 15, 8, 156), (19, 15, 9, 156),
   (19, 15, 10, 156), (19, 15, 11, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c10_pass :
    ∀ e ∈ certRowsW_19_11_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 156), (19, 15, 13, 156), (19, 15, 14, 89)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c11_pass :
    ∀ e ∈ certRowsW_19_11_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 98), (19, 16, 1, 98), (19, 16, 2, 98), (19, 16, 3, 98), (19, 16, 4, 98),
   (19, 16, 5, 98), (19, 16, 6, 98), (19, 16, 7, 98), (19, 16, 8, 98), (19, 16, 9, 98),
   (19, 16, 10, 98), (19, 16, 11, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c12_pass :
    ∀ e ∈ certRowsW_19_11_2_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 98), (19, 16, 13, 98), (19, 16, 14, 74), (19, 16, 15, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c13_pass :
    ∀ e ∈ certRowsW_19_11_2_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 4, 36), (19, 17, 5, 35), (19, 17, 6, 34), (19, 17, 7, 33), (19, 17, 8, 31),
   (19, 17, 9, 29), (19, 17, 10, 27), (19, 17, 11, 24), (19, 17, 12, 21), (19, 17, 13, 15),
   (19, 17, 14, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c14_pass :
    ∀ e ∈ certRowsW_19_11_2_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 535), (19, 8, 1, 535), (19, 8, 2, 535), (19, 8, 3, 535), (19, 8, 4, 535),
   (19, 8, 5, 535), (19, 8, 6, 535)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c0_pass :
    ∀ e ∈ certRowsW_19_6_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 492), (19, 9, 1, 492), (19, 9, 2, 492), (19, 9, 3, 492), (19, 9, 4, 492),
   (19, 9, 5, 492), (19, 9, 6, 492), (19, 9, 7, 492), (19, 9, 8, 407)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c1_pass :
    ∀ e ∈ certRowsW_19_6_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 445), (19, 10, 1, 445), (19, 10, 2, 445), (19, 10, 3, 445), (19, 10, 4, 445),
   (19, 10, 5, 445), (19, 10, 6, 445), (19, 10, 7, 445), (19, 10, 8, 445), (19, 10, 9, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c2_pass :
    ∀ e ∈ certRowsW_19_6_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 392), (19, 11, 1, 392), (19, 11, 2, 392), (19, 11, 3, 392), (19, 11, 4, 392),
   (19, 11, 5, 392), (19, 11, 6, 392), (19, 11, 7, 392), (19, 11, 8, 392), (19, 11, 9, 392),
   (19, 11, 10, 317)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c3_pass :
    ∀ e ∈ certRowsW_19_6_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c3 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 335), (19, 12, 1, 335), (19, 12, 2, 335), (19, 12, 3, 335), (19, 12, 4, 335),
   (19, 12, 5, 335), (19, 12, 6, 335), (19, 12, 7, 335), (19, 12, 8, 335), (19, 12, 9, 335),
   (19, 12, 10, 335), (19, 12, 11, 264)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c4_pass :
    ∀ e ∈ certRowsW_19_6_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c4 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 276), (19, 13, 1, 276), (19, 13, 2, 276), (19, 13, 3, 276), (19, 13, 4, 276),
   (19, 13, 5, 276), (19, 13, 6, 276), (19, 13, 7, 276), (19, 13, 8, 276), (19, 13, 9, 276),
   (19, 13, 10, 276), (19, 13, 11, 276)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c5_pass :
    ∀ e ∈ certRowsW_19_6_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c5 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c6_pass :
    ∀ e ∈ certRowsW_19_6_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c6 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 215), (19, 14, 1, 215), (19, 14, 2, 215), (19, 14, 3, 215), (19, 14, 4, 215),
   (19, 14, 5, 215), (19, 14, 6, 215), (19, 14, 7, 215), (19, 14, 8, 215), (19, 14, 9, 215),
   (19, 14, 10, 215), (19, 14, 11, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c7_pass :
    ∀ e ∈ certRowsW_19_6_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c7 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 215), (19, 14, 13, 148)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c8_pass :
    ∀ e ∈ certRowsW_19_6_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c8 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 154), (19, 15, 1, 154), (19, 15, 2, 154), (19, 15, 3, 154), (19, 15, 4, 154),
   (19, 15, 5, 154), (19, 15, 6, 154), (19, 15, 7, 154), (19, 15, 8, 154), (19, 15, 9, 154),
   (19, 15, 10, 154), (19, 15, 11, 154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c9_pass :
    ∀ e ∈ certRowsW_19_6_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c9 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 154), (19, 15, 13, 154), (19, 15, 14, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c10_pass :
    ∀ e ∈ certRowsW_19_6_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c10 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 97), (19, 16, 1, 97), (19, 16, 2, 97), (19, 16, 3, 97), (19, 16, 4, 97),
   (19, 16, 5, 97), (19, 16, 6, 97), (19, 16, 7, 97), (19, 16, 8, 97), (19, 16, 9, 97),
   (19, 16, 10, 97), (19, 16, 11, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c11_pass :
    ∀ e ∈ certRowsW_19_6_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c11 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 97), (19, 16, 13, 97), (19, 16, 14, 73), (19, 16, 15, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c12_pass :
    ∀ e ∈ certRowsW_19_6_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c12 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36), (19, 17, 4, 35), (19, 17, 5, 34),
   (19, 17, 6, 33), (19, 17, 7, 32), (19, 17, 8, 30), (19, 17, 9, 28), (19, 17, 10, 26),
   (19, 17, 11, 23), (19, 17, 12, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c13_pass :
    ∀ e ∈ certRowsW_19_6_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c13 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 13, 14), (19, 17, 14, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_6_1_c14_pass :
    ∀ e ∈ certRowsW_19_6_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c14 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_19_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c0_pass :
    ∀ e ∈ certRowsW_19_19_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 577), (19, 2, 1, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c1_pass :
    ∀ e ∈ certRowsW_19_19_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 614), (19, 3, 1, 614), (19, 3, 2, 449)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c2_pass :
    ∀ e ∈ certRowsW_19_19_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 626), (19, 4, 1, 626), (19, 4, 2, 626), (19, 4, 3, 486)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c3_pass :
    ∀ e ∈ certRowsW_19_19_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 621), (19, 5, 1, 621), (19, 5, 2, 621), (19, 5, 3, 621), (19, 5, 4, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c4_pass :
    ∀ e ∈ certRowsW_19_19_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 602), (19, 6, 1, 602), (19, 6, 2, 602), (19, 6, 3, 602), (19, 6, 4, 602),
   (19, 6, 5, 493)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c5_pass :
    ∀ e ∈ certRowsW_19_19_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 572), (19, 7, 1, 572), (19, 7, 2, 572), (19, 7, 3, 572), (19, 7, 4, 572),
   (19, 7, 5, 572), (19, 7, 6, 474)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c6_pass :
    ∀ e ∈ certRowsW_19_19_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 534), (19, 8, 1, 534), (19, 8, 2, 534), (19, 8, 3, 534), (19, 8, 4, 534),
   (19, 8, 5, 534), (19, 8, 6, 534), (19, 8, 7, 444)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c7_pass :
    ∀ e ∈ certRowsW_19_19_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 489), (19, 9, 1, 489), (19, 9, 2, 489), (19, 9, 3, 489), (19, 9, 4, 489),
   (19, 9, 5, 489), (19, 9, 6, 489), (19, 9, 7, 489), (19, 9, 8, 406)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c8_pass :
    ∀ e ∈ certRowsW_19_19_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 438), (19, 10, 1, 438), (19, 10, 2, 438), (19, 10, 3, 438), (19, 10, 4, 438),
   (19, 10, 5, 438), (19, 10, 6, 438), (19, 10, 7, 438), (19, 10, 8, 438), (19, 10, 9, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c9_pass :
    ∀ e ∈ certRowsW_19_19_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 384), (19, 11, 1, 384), (19, 11, 2, 384), (19, 11, 3, 384), (19, 11, 4, 384),
   (19, 11, 5, 384), (19, 11, 6, 384), (19, 11, 7, 384), (19, 11, 8, 384), (19, 11, 9, 384),
   (19, 11, 10, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c10_pass :
    ∀ e ∈ certRowsW_19_19_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 326), (19, 12, 1, 326), (19, 12, 2, 326), (19, 12, 3, 326), (19, 12, 4, 326),
   (19, 12, 5, 326), (19, 12, 6, 326), (19, 12, 7, 326), (19, 12, 8, 326), (19, 12, 9, 326),
   (19, 12, 10, 326), (19, 12, 11, 256)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c11_pass :
    ∀ e ∈ certRowsW_19_19_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 266), (19, 13, 1, 266), (19, 13, 2, 266), (19, 13, 3, 266), (19, 13, 4, 266),
   (19, 13, 5, 266), (19, 13, 6, 266), (19, 13, 7, 266), (19, 13, 8, 266), (19, 13, 9, 266),
   (19, 13, 10, 266), (19, 13, 11, 266)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c12_pass :
    ∀ e ∈ certRowsW_19_19_2_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 198)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c13_pass :
    ∀ e ∈ certRowsW_19_19_2_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 206), (19, 14, 1, 206), (19, 14, 2, 206), (19, 14, 3, 206), (19, 14, 4, 206),
   (19, 14, 5, 206), (19, 14, 6, 206), (19, 14, 7, 206), (19, 14, 8, 206), (19, 14, 9, 206),
   (19, 14, 10, 206), (19, 14, 11, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c14_pass :
    ∀ e ∈ certRowsW_19_19_2_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c14 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 206), (19, 14, 13, 138)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c15_pass :
    ∀ e ∈ certRowsW_19_19_2_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c15 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 147), (19, 15, 1, 147), (19, 15, 2, 147), (19, 15, 3, 147), (19, 15, 4, 147),
   (19, 15, 5, 147), (19, 15, 6, 147), (19, 15, 7, 147), (19, 15, 8, 147), (19, 15, 9, 147),
   (19, 15, 10, 147), (19, 15, 11, 147)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c16_pass :
    ∀ e ∈ certRowsW_19_19_2_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c16 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 147), (19, 15, 13, 147), (19, 15, 14, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c17_pass :
    ∀ e ∈ certRowsW_19_19_2_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c17 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 91), (19, 16, 1, 91), (19, 16, 2, 91), (19, 16, 3, 91), (19, 16, 4, 91),
   (19, 16, 5, 91), (19, 16, 6, 91), (19, 16, 7, 91), (19, 16, 8, 91), (19, 16, 9, 91),
   (19, 16, 10, 91), (19, 16, 11, 91)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c18_pass :
    ∀ e ∈ certRowsW_19_19_2_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c18 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 91), (19, 16, 13, 91), (19, 16, 14, 67), (19, 16, 15, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c19_pass :
    ∀ e ∈ certRowsW_19_19_2_c19, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c19 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 34), (19, 17, 1, 34), (19, 17, 2, 33), (19, 17, 3, 33), (19, 17, 4, 32),
   (19, 17, 5, 31), (19, 17, 6, 30), (19, 17, 7, 28), (19, 17, 8, 27), (19, 17, 9, 25),
   (19, 17, 10, 23), (19, 17, 11, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c20_pass :
    ∀ e ∈ certRowsW_19_19_2_c20, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c20 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 16), (19, 17, 13, 10), (19, 17, 14, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c21_pass :
    ∀ e ∈ certRowsW_19_19_2_c21, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c21 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certTableW_19 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((37 : ℚ) / 16, certRowsW_19_37_16_c0),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c1),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c2),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c3),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c4),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c5),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c6),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c7),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c8),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c9),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c10),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c11),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c12),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c13),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c14),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c15),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c16),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c17),
  ((37 : ℚ) / 16, certRowsW_19_37_16_c18),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c0),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c1),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c2),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c3),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c4),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c5),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c6),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c7),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c8),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c9),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c10),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c11),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c12),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c13),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c14),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c15),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c16),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c17),
  ((39 : ℚ) / 16, certRowsW_19_39_16_c18),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c0),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c1),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c2),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c3),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c4),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c5),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c6),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c7),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c8),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c9),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c10),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c11),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c12),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c13),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c14),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c15),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c16),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c17),
  ((3 : ℚ), certRowsW_19_3_1_c0),
  ((3 : ℚ), certRowsW_19_3_1_c1),
  ((3 : ℚ), certRowsW_19_3_1_c2),
  ((3 : ℚ), certRowsW_19_3_1_c3),
  ((3 : ℚ), certRowsW_19_3_1_c4),
  ((3 : ℚ), certRowsW_19_3_1_c5),
  ((3 : ℚ), certRowsW_19_3_1_c6),
  ((3 : ℚ), certRowsW_19_3_1_c7),
  ((3 : ℚ), certRowsW_19_3_1_c8),
  ((3 : ℚ), certRowsW_19_3_1_c9),
  ((3 : ℚ), certRowsW_19_3_1_c10),
  ((3 : ℚ), certRowsW_19_3_1_c11),
  ((3 : ℚ), certRowsW_19_3_1_c12),
  ((3 : ℚ), certRowsW_19_3_1_c13),
  ((3 : ℚ), certRowsW_19_3_1_c14),
  ((3 : ℚ), certRowsW_19_3_1_c15),
  ((3 : ℚ), certRowsW_19_3_1_c16),
  ((3 : ℚ), certRowsW_19_3_1_c17),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c0),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c1),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c2),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c3),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c4),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c5),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c6),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c7),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c8),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c9),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c10),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c11),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c12),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c13),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c14),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c15),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c16),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c0),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c1),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c2),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c3),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c4),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c5),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c6),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c7),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c8),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c9),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c10),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c11),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c12),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c13),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c14),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c0),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c1),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c2),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c3),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c4),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c5),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c6),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c7),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c8),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c9),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c10),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c11),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c12),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c0),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c1),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c2),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c3),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c4),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c5),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c6),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c7),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c8),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c9),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c10),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c11),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c12),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c13),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c14),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c15),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c16),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c0),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c1),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c2),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c3),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c4),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c5),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c6),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c7),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c8),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c9),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c10),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c11),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c12),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c13),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c14),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c15),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c16),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c17),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c0),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c1),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c2),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c3),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c4),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c5),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c6),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c7),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c8),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c9),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c10),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c11),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c12),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c13),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c14),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c15),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c16),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c0),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c1),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c2),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c3),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c4),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c5),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c6),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c7),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c8),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c9),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c10),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c11),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c12),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c13),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c14),
  ((69 : ℚ) / 16, certRowsW_19_69_16_c15),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c0),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c1),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c2),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c3),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c4),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c5),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c6),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c7),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c8),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c9),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c10),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c11),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c12),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c13),
  ((79 : ℚ) / 16, certRowsW_19_79_16_c14),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c1),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c2),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c3),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c4),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c5),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c6),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c7),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c8),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c9),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c10),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c11),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c12),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c13),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c14),
  ((6 : ℚ), certRowsW_19_6_1_c0),
  ((6 : ℚ), certRowsW_19_6_1_c1),
  ((6 : ℚ), certRowsW_19_6_1_c2),
  ((6 : ℚ), certRowsW_19_6_1_c3),
  ((6 : ℚ), certRowsW_19_6_1_c4),
  ((6 : ℚ), certRowsW_19_6_1_c5),
  ((6 : ℚ), certRowsW_19_6_1_c6),
  ((6 : ℚ), certRowsW_19_6_1_c7),
  ((6 : ℚ), certRowsW_19_6_1_c8),
  ((6 : ℚ), certRowsW_19_6_1_c9),
  ((6 : ℚ), certRowsW_19_6_1_c10),
  ((6 : ℚ), certRowsW_19_6_1_c11),
  ((6 : ℚ), certRowsW_19_6_1_c12),
  ((6 : ℚ), certRowsW_19_6_1_c13),
  ((6 : ℚ), certRowsW_19_6_1_c14),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c0),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c1),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c2),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c3),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c4),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c5),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c6),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c7),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c8),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c9),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c10),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c11),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c12),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c13),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c14),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c15),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c16),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c17),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c18),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c19),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c20),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c21)
]

theorem certTableW_19_pass :
    ∀ p ∈ certTableW_19, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  unfold certTableW_19 at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_37_16_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_39_16_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_4_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_3_1_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_51_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_53_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_27_8_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_55_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_57_16_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_61_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_69_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_79_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_11_2_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_6_1_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c19_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c20_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_19_19_2_c21_pass e he
  cases hp

/-! ## Per-Slice Tables (`n = 19`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 37/16`, `M = 512`. -/
def tableRppW_19_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 616), (19, 3, 1, 616),
   (19, 3, 2, 449), (19, 4, 0, 641), (19, 4, 1, 641), (19, 4, 2, 641), (19, 4, 3, 488),
   (19, 5, 0, 648), (19, 5, 1, 648), (19, 5, 2, 648), (19, 5, 3, 648), (19, 5, 4, 513),
   (19, 6, 0, 639), (19, 6, 1, 639), (19, 6, 2, 639), (19, 6, 3, 639), (19, 6, 4, 639),
   (19, 6, 5, 520), (19, 7, 0, 616), (19, 7, 1, 616), (19, 7, 2, 616), (19, 7, 3, 616),
   (19, 7, 4, 616), (19, 7, 5, 616), (19, 7, 6, 511), (19, 8, 0, 582), (19, 8, 1, 582),
   (19, 8, 2, 582), (19, 8, 3, 582), (19, 8, 4, 582), (19, 8, 5, 582), (19, 8, 6, 582),
   (19, 8, 7, 488), (19, 9, 0, 539), (19, 9, 1, 539), (19, 9, 2, 539), (19, 9, 3, 539),
   (19, 9, 4, 539), (19, 9, 5, 539), (19, 9, 6, 539), (19, 9, 7, 539), (19, 9, 8, 454),
   (19, 10, 0, 489), (19, 10, 1, 489), (19, 10, 2, 489), (19, 10, 3, 489), (19, 10, 4, 489),
   (19, 10, 5, 489), (19, 10, 6, 489), (19, 10, 7, 489), (19, 10, 8, 489), (19, 10, 9, 411),
   (19, 11, 0, 433), (19, 11, 1, 433), (19, 11, 2, 433), (19, 11, 3, 433), (19, 11, 4, 433),
   (19, 11, 5, 433), (19, 11, 6, 433), (19, 11, 7, 433), (19, 11, 8, 433), (19, 11, 9, 433),
   (19, 11, 10, 361), (19, 12, 0, 373), (19, 12, 1, 373), (19, 12, 2, 373), (19, 12, 3, 373),
   (19, 12, 4, 373), (19, 12, 5, 373), (19, 12, 6, 373), (19, 12, 7, 373), (19, 12, 8, 373),
   (19, 12, 9, 373), (19, 12, 10, 373), (19, 12, 11, 305), (19, 13, 0, 310), (19, 13, 1, 310),
   (19, 13, 2, 310), (19, 13, 3, 310), (19, 13, 4, 310), (19, 13, 5, 310), (19, 13, 6, 310),
   (19, 13, 7, 310), (19, 13, 8, 310), (19, 13, 9, 310), (19, 13, 10, 310), (19, 13, 11, 310),
   (19, 13, 12, 245), (19, 14, 0, 245), (19, 14, 1, 245), (19, 14, 2, 245), (19, 14, 3, 245),
   (19, 14, 4, 245), (19, 14, 5, 245), (19, 14, 6, 245), (19, 14, 7, 245), (19, 14, 8, 245),
   (19, 14, 9, 245), (19, 14, 10, 245), (19, 14, 11, 245), (19, 14, 12, 245), (19, 14, 13, 182),
   (19, 15, 0, 179), (19, 15, 1, 179), (19, 15, 2, 179), (19, 15, 3, 179), (19, 15, 4, 179),
   (19, 15, 5, 179), (19, 15, 6, 179), (19, 15, 7, 179), (19, 15, 8, 179), (19, 15, 9, 179),
   (19, 15, 10, 179), (19, 15, 11, 179), (19, 15, 12, 179), (19, 15, 13, 179), (19, 15, 14, 117),
   (19, 16, 0, 116), (19, 16, 1, 116), (19, 16, 2, 116), (19, 16, 3, 116), (19, 16, 4, 116),
   (19, 16, 5, 116), (19, 16, 6, 116), (19, 16, 7, 116), (19, 16, 8, 116), (19, 16, 9, 116),
   (19, 16, 10, 116), (19, 16, 11, 116), (19, 16, 12, 116), (19, 16, 13, 116), (19, 16, 14, 94),
   (19, 16, 15, 51), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 36), (19, 17, 10, 36), (19, 17, 11, 36), (19, 17, 12, 35), (19, 17, 13, 30),
   (19, 17, 14, 23), (19, 17, 15, 11)]

theorem tableRppW_19_37_16_pass :
    ∀ e ∈ tableRppW_19_37_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 39/16`, `M = 512`. -/
def tableRppW_19_39_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 615), (19, 3, 1, 615),
   (19, 3, 2, 449), (19, 4, 0, 639), (19, 4, 1, 639), (19, 4, 2, 639), (19, 4, 3, 487),
   (19, 5, 0, 646), (19, 5, 1, 646), (19, 5, 2, 646), (19, 5, 3, 646), (19, 5, 4, 511),
   (19, 6, 0, 636), (19, 6, 1, 636), (19, 6, 2, 636), (19, 6, 3, 636), (19, 6, 4, 636),
   (19, 6, 5, 518), (19, 7, 0, 613), (19, 7, 1, 613), (19, 7, 2, 613), (19, 7, 3, 613),
   (19, 7, 4, 613), (19, 7, 5, 613), (19, 7, 6, 508), (19, 8, 0, 579), (19, 8, 1, 579),
   (19, 8, 2, 579), (19, 8, 3, 579), (19, 8, 4, 579), (19, 8, 5, 579), (19, 8, 6, 579),
   (19, 8, 7, 485), (19, 9, 0, 536), (19, 9, 1, 536), (19, 9, 2, 536), (19, 9, 3, 536),
   (19, 9, 4, 536), (19, 9, 5, 536), (19, 9, 6, 536), (19, 9, 7, 536), (19, 9, 8, 451),
   (19, 10, 0, 487), (19, 10, 1, 487), (19, 10, 2, 487), (19, 10, 3, 487), (19, 10, 4, 487),
   (19, 10, 5, 487), (19, 10, 6, 487), (19, 10, 7, 487), (19, 10, 8, 487), (19, 10, 9, 408),
   (19, 11, 0, 431), (19, 11, 1, 431), (19, 11, 2, 431), (19, 11, 3, 431), (19, 11, 4, 431),
   (19, 11, 5, 431), (19, 11, 6, 431), (19, 11, 7, 431), (19, 11, 8, 431), (19, 11, 9, 431),
   (19, 11, 10, 359), (19, 12, 0, 371), (19, 12, 1, 371), (19, 12, 2, 371), (19, 12, 3, 371),
   (19, 12, 4, 371), (19, 12, 5, 371), (19, 12, 6, 371), (19, 12, 7, 371), (19, 12, 8, 371),
   (19, 12, 9, 371), (19, 12, 10, 371), (19, 12, 11, 303), (19, 13, 0, 308), (19, 13, 1, 308),
   (19, 13, 2, 308), (19, 13, 3, 308), (19, 13, 4, 308), (19, 13, 5, 308), (19, 13, 6, 308),
   (19, 13, 7, 308), (19, 13, 8, 308), (19, 13, 9, 308), (19, 13, 10, 308), (19, 13, 11, 308),
   (19, 13, 12, 243), (19, 14, 0, 243), (19, 14, 1, 243), (19, 14, 2, 243), (19, 14, 3, 243),
   (19, 14, 4, 243), (19, 14, 5, 243), (19, 14, 6, 243), (19, 14, 7, 243), (19, 14, 8, 243),
   (19, 14, 9, 243), (19, 14, 10, 243), (19, 14, 11, 243), (19, 14, 12, 243), (19, 14, 13, 180),
   (19, 15, 0, 178), (19, 15, 1, 178), (19, 15, 2, 178), (19, 15, 3, 178), (19, 15, 4, 178),
   (19, 15, 5, 178), (19, 15, 6, 178), (19, 15, 7, 178), (19, 15, 8, 178), (19, 15, 9, 178),
   (19, 15, 10, 178), (19, 15, 11, 178), (19, 15, 12, 178), (19, 15, 13, 178), (19, 15, 14, 115),
   (19, 16, 0, 115), (19, 16, 1, 115), (19, 16, 2, 115), (19, 16, 3, 115), (19, 16, 4, 115),
   (19, 16, 5, 115), (19, 16, 6, 115), (19, 16, 7, 115), (19, 16, 8, 115), (19, 16, 9, 115),
   (19, 16, 10, 115), (19, 16, 11, 115), (19, 16, 12, 115), (19, 16, 13, 115), (19, 16, 14, 93),
   (19, 16, 15, 50), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 36), (19, 17, 10, 36), (19, 17, 11, 36), (19, 17, 12, 34), (19, 17, 13, 29),
   (19, 17, 14, 21), (19, 17, 15, 10)]

theorem tableRppW_19_39_16_pass :
    ∀ e ∈ tableRppW_19_39_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 11/4`, `M = 512`. -/
def tableRppW_19_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 633), (19, 4, 1, 633), (19, 4, 2, 633), (19, 4, 3, 486),
   (19, 5, 0, 640), (19, 5, 1, 640), (19, 5, 2, 640), (19, 5, 3, 640), (19, 5, 4, 505),
   (19, 6, 0, 630), (19, 6, 1, 630), (19, 6, 2, 630), (19, 6, 3, 630), (19, 6, 4, 630),
   (19, 6, 5, 512), (19, 7, 0, 607), (19, 7, 1, 607), (19, 7, 2, 607), (19, 7, 3, 607),
   (19, 7, 4, 607), (19, 7, 5, 607), (19, 7, 6, 502), (19, 8, 0, 573), (19, 8, 1, 573),
   (19, 8, 2, 573), (19, 8, 3, 573), (19, 8, 4, 573), (19, 8, 5, 573), (19, 8, 6, 573),
   (19, 8, 7, 479), (19, 9, 0, 531), (19, 9, 1, 531), (19, 9, 2, 531), (19, 9, 3, 531),
   (19, 9, 4, 531), (19, 9, 5, 531), (19, 9, 6, 531), (19, 9, 7, 531), (19, 9, 8, 445),
   (19, 10, 0, 481), (19, 10, 1, 481), (19, 10, 2, 481), (19, 10, 3, 481), (19, 10, 4, 481),
   (19, 10, 5, 481), (19, 10, 6, 481), (19, 10, 7, 481), (19, 10, 8, 481), (19, 10, 9, 403),
   (19, 11, 0, 426), (19, 11, 1, 426), (19, 11, 2, 426), (19, 11, 3, 426), (19, 11, 4, 426),
   (19, 11, 5, 426), (19, 11, 6, 426), (19, 11, 7, 426), (19, 11, 8, 426), (19, 11, 9, 426),
   (19, 11, 10, 353), (19, 12, 0, 366), (19, 12, 1, 366), (19, 12, 2, 366), (19, 12, 3, 366),
   (19, 12, 4, 366), (19, 12, 5, 366), (19, 12, 6, 366), (19, 12, 7, 366), (19, 12, 8, 366),
   (19, 12, 9, 366), (19, 12, 10, 366), (19, 12, 11, 298), (19, 13, 0, 303), (19, 13, 1, 303),
   (19, 13, 2, 303), (19, 13, 3, 303), (19, 13, 4, 303), (19, 13, 5, 303), (19, 13, 6, 303),
   (19, 13, 7, 303), (19, 13, 8, 303), (19, 13, 9, 303), (19, 13, 10, 303), (19, 13, 11, 303),
   (19, 13, 12, 238), (19, 14, 0, 239), (19, 14, 1, 239), (19, 14, 2, 239), (19, 14, 3, 239),
   (19, 14, 4, 239), (19, 14, 5, 239), (19, 14, 6, 239), (19, 14, 7, 239), (19, 14, 8, 239),
   (19, 14, 9, 239), (19, 14, 10, 239), (19, 14, 11, 239), (19, 14, 12, 239), (19, 14, 13, 175),
   (19, 15, 0, 174), (19, 15, 1, 174), (19, 15, 2, 174), (19, 15, 3, 174), (19, 15, 4, 174),
   (19, 15, 5, 174), (19, 15, 6, 174), (19, 15, 7, 174), (19, 15, 8, 174), (19, 15, 9, 174),
   (19, 15, 10, 174), (19, 15, 11, 174), (19, 15, 12, 174), (19, 15, 13, 174), (19, 15, 14, 111),
   (19, 16, 0, 112), (19, 16, 1, 112), (19, 16, 2, 112), (19, 16, 3, 112), (19, 16, 4, 112),
   (19, 16, 5, 112), (19, 16, 6, 112), (19, 16, 7, 112), (19, 16, 8, 112), (19, 16, 9, 112),
   (19, 16, 10, 112), (19, 16, 11, 112), (19, 16, 12, 112), (19, 16, 13, 112), (19, 16, 14, 89),
   (19, 16, 15, 46), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 36), (19, 17, 10, 36), (19, 17, 11, 35), (19, 17, 12, 31), (19, 17, 13, 26),
   (19, 17, 14, 19), (19, 17, 15, 7)]

theorem tableRppW_19_11_4_pass :
    ∀ e ∈ tableRppW_19_11_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 3/1`, `M = 512`. -/
def tableRppW_19_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 630), (19, 4, 1, 630), (19, 4, 2, 630), (19, 4, 3, 486),
   (19, 5, 0, 635), (19, 5, 1, 635), (19, 5, 2, 635), (19, 5, 3, 635), (19, 5, 4, 502),
   (19, 6, 0, 626), (19, 6, 1, 626), (19, 6, 2, 626), (19, 6, 3, 626), (19, 6, 4, 626),
   (19, 6, 5, 507), (19, 7, 0, 603), (19, 7, 1, 603), (19, 7, 2, 603), (19, 7, 3, 603),
   (19, 7, 4, 603), (19, 7, 5, 603), (19, 7, 6, 498), (19, 8, 0, 569), (19, 8, 1, 569),
   (19, 8, 2, 569), (19, 8, 3, 569), (19, 8, 4, 569), (19, 8, 5, 569), (19, 8, 6, 569),
   (19, 8, 7, 475), (19, 9, 0, 526), (19, 9, 1, 526), (19, 9, 2, 526), (19, 9, 3, 526),
   (19, 9, 4, 526), (19, 9, 5, 526), (19, 9, 6, 526), (19, 9, 7, 526), (19, 9, 8, 441),
   (19, 10, 0, 477), (19, 10, 1, 477), (19, 10, 2, 477), (19, 10, 3, 477), (19, 10, 4, 477),
   (19, 10, 5, 477), (19, 10, 6, 477), (19, 10, 7, 477), (19, 10, 8, 477), (19, 10, 9, 398),
   (19, 11, 0, 422), (19, 11, 1, 422), (19, 11, 2, 422), (19, 11, 3, 422), (19, 11, 4, 422),
   (19, 11, 5, 422), (19, 11, 6, 422), (19, 11, 7, 422), (19, 11, 8, 422), (19, 11, 9, 422),
   (19, 11, 10, 349), (19, 12, 0, 362), (19, 12, 1, 362), (19, 12, 2, 362), (19, 12, 3, 362),
   (19, 12, 4, 362), (19, 12, 5, 362), (19, 12, 6, 362), (19, 12, 7, 362), (19, 12, 8, 362),
   (19, 12, 9, 362), (19, 12, 10, 362), (19, 12, 11, 294), (19, 13, 0, 300), (19, 13, 1, 300),
   (19, 13, 2, 300), (19, 13, 3, 300), (19, 13, 4, 300), (19, 13, 5, 300), (19, 13, 6, 300),
   (19, 13, 7, 300), (19, 13, 8, 300), (19, 13, 9, 300), (19, 13, 10, 300), (19, 13, 11, 300),
   (19, 13, 12, 234), (19, 14, 0, 236), (19, 14, 1, 236), (19, 14, 2, 236), (19, 14, 3, 236),
   (19, 14, 4, 236), (19, 14, 5, 236), (19, 14, 6, 236), (19, 14, 7, 236), (19, 14, 8, 236),
   (19, 14, 9, 236), (19, 14, 10, 236), (19, 14, 11, 236), (19, 14, 12, 236), (19, 14, 13, 172),
   (19, 15, 0, 172), (19, 15, 1, 172), (19, 15, 2, 172), (19, 15, 3, 172), (19, 15, 4, 172),
   (19, 15, 5, 172), (19, 15, 6, 172), (19, 15, 7, 172), (19, 15, 8, 172), (19, 15, 9, 172),
   (19, 15, 10, 172), (19, 15, 11, 172), (19, 15, 12, 172), (19, 15, 13, 172), (19, 15, 14, 108),
   (19, 16, 0, 110), (19, 16, 1, 110), (19, 16, 2, 110), (19, 16, 3, 110), (19, 16, 4, 110),
   (19, 16, 5, 110), (19, 16, 6, 110), (19, 16, 7, 110), (19, 16, 8, 110), (19, 16, 9, 110),
   (19, 16, 10, 110), (19, 16, 11, 110), (19, 16, 12, 110), (19, 16, 13, 110), (19, 16, 14, 87),
   (19, 16, 15, 44), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 36), (19, 17, 10, 36), (19, 17, 11, 33), (19, 17, 12, 30), (19, 17, 13, 25),
   (19, 17, 14, 17), (19, 17, 15, 5)]

theorem tableRppW_19_3_1_pass :
    ∀ e ∈ tableRppW_19_3_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 51/16`, `M = 512`. -/
def tableRppW_19_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 628), (19, 4, 1, 628), (19, 4, 2, 628), (19, 4, 3, 486),
   (19, 5, 0, 632), (19, 5, 1, 632), (19, 5, 2, 632), (19, 5, 3, 632), (19, 5, 4, 500),
   (19, 6, 0, 622), (19, 6, 1, 622), (19, 6, 2, 622), (19, 6, 3, 622), (19, 6, 4, 622),
   (19, 6, 5, 504), (19, 7, 0, 599), (19, 7, 1, 599), (19, 7, 2, 599), (19, 7, 3, 599),
   (19, 7, 4, 599), (19, 7, 5, 599), (19, 7, 6, 494), (19, 8, 0, 566), (19, 8, 1, 566),
   (19, 8, 2, 566), (19, 8, 3, 566), (19, 8, 4, 566), (19, 8, 5, 566), (19, 8, 6, 566),
   (19, 8, 7, 471), (19, 9, 0, 523), (19, 9, 1, 523), (19, 9, 2, 523), (19, 9, 3, 523),
   (19, 9, 4, 523), (19, 9, 5, 523), (19, 9, 6, 523), (19, 9, 7, 523), (19, 9, 8, 438),
   (19, 10, 0, 474), (19, 10, 1, 474), (19, 10, 2, 474), (19, 10, 3, 474), (19, 10, 4, 474),
   (19, 10, 5, 474), (19, 10, 6, 474), (19, 10, 7, 474), (19, 10, 8, 474), (19, 10, 9, 395),
   (19, 11, 0, 419), (19, 11, 1, 419), (19, 11, 2, 419), (19, 11, 3, 419), (19, 11, 4, 419),
   (19, 11, 5, 419), (19, 11, 6, 419), (19, 11, 7, 419), (19, 11, 8, 419), (19, 11, 9, 419),
   (19, 11, 10, 346), (19, 12, 0, 360), (19, 12, 1, 360), (19, 12, 2, 360), (19, 12, 3, 360),
   (19, 12, 4, 360), (19, 12, 5, 360), (19, 12, 6, 360), (19, 12, 7, 360), (19, 12, 8, 360),
   (19, 12, 9, 360), (19, 12, 10, 360), (19, 12, 11, 291), (19, 13, 0, 298), (19, 13, 1, 298),
   (19, 13, 2, 298), (19, 13, 3, 298), (19, 13, 4, 298), (19, 13, 5, 298), (19, 13, 6, 298),
   (19, 13, 7, 298), (19, 13, 8, 298), (19, 13, 9, 298), (19, 13, 10, 298), (19, 13, 11, 298),
   (19, 13, 12, 232), (19, 14, 0, 234), (19, 14, 1, 234), (19, 14, 2, 234), (19, 14, 3, 234),
   (19, 14, 4, 234), (19, 14, 5, 234), (19, 14, 6, 234), (19, 14, 7, 234), (19, 14, 8, 234),
   (19, 14, 9, 234), (19, 14, 10, 234), (19, 14, 11, 234), (19, 14, 12, 234), (19, 14, 13, 170),
   (19, 15, 0, 170), (19, 15, 1, 170), (19, 15, 2, 170), (19, 15, 3, 170), (19, 15, 4, 170),
   (19, 15, 5, 170), (19, 15, 6, 170), (19, 15, 7, 170), (19, 15, 8, 170), (19, 15, 9, 170),
   (19, 15, 10, 170), (19, 15, 11, 170), (19, 15, 12, 170), (19, 15, 13, 170), (19, 15, 14, 106),
   (19, 16, 0, 109), (19, 16, 1, 109), (19, 16, 2, 109), (19, 16, 3, 109), (19, 16, 4, 109),
   (19, 16, 5, 109), (19, 16, 6, 109), (19, 16, 7, 109), (19, 16, 8, 109), (19, 16, 9, 109),
   (19, 16, 10, 109), (19, 16, 11, 109), (19, 16, 12, 109), (19, 16, 13, 109), (19, 16, 14, 86),
   (19, 16, 15, 42), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 36), (19, 17, 10, 35), (19, 17, 11, 32), (19, 17, 12, 29), (19, 17, 13, 24),
   (19, 17, 14, 16), (19, 17, 15, 4)]

theorem tableRppW_19_51_16_pass :
    ∀ e ∈ tableRppW_19_51_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 53/16`, `M = 512`. -/
def tableRppW_19_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 628), (19, 4, 1, 628), (19, 4, 2, 628), (19, 4, 3, 486),
   (19, 5, 0, 630), (19, 5, 1, 630), (19, 5, 2, 630), (19, 5, 3, 630), (19, 5, 4, 500),
   (19, 6, 0, 620), (19, 6, 1, 620), (19, 6, 2, 620), (19, 6, 3, 620), (19, 6, 4, 620),
   (19, 6, 5, 502), (19, 7, 0, 597), (19, 7, 1, 597), (19, 7, 2, 597), (19, 7, 3, 597),
   (19, 7, 4, 597), (19, 7, 5, 597), (19, 7, 6, 492), (19, 8, 0, 564), (19, 8, 1, 564),
   (19, 8, 2, 564), (19, 8, 3, 564), (19, 8, 4, 564), (19, 8, 5, 564), (19, 8, 6, 564),
   (19, 8, 7, 469), (19, 9, 0, 522), (19, 9, 1, 522), (19, 9, 2, 522), (19, 9, 3, 522),
   (19, 9, 4, 522), (19, 9, 5, 522), (19, 9, 6, 522), (19, 9, 7, 522), (19, 9, 8, 436),
   (19, 10, 0, 472), (19, 10, 1, 472), (19, 10, 2, 472), (19, 10, 3, 472), (19, 10, 4, 472),
   (19, 10, 5, 472), (19, 10, 6, 472), (19, 10, 7, 472), (19, 10, 8, 472), (19, 10, 9, 394),
   (19, 11, 0, 417), (19, 11, 1, 417), (19, 11, 2, 417), (19, 11, 3, 417), (19, 11, 4, 417),
   (19, 11, 5, 417), (19, 11, 6, 417), (19, 11, 7, 417), (19, 11, 8, 417), (19, 11, 9, 417),
   (19, 11, 10, 344), (19, 12, 0, 358), (19, 12, 1, 358), (19, 12, 2, 358), (19, 12, 3, 358),
   (19, 12, 4, 358), (19, 12, 5, 358), (19, 12, 6, 358), (19, 12, 7, 358), (19, 12, 8, 358),
   (19, 12, 9, 358), (19, 12, 10, 358), (19, 12, 11, 289), (19, 13, 0, 296), (19, 13, 1, 296),
   (19, 13, 2, 296), (19, 13, 3, 296), (19, 13, 4, 296), (19, 13, 5, 296), (19, 13, 6, 296),
   (19, 13, 7, 296), (19, 13, 8, 296), (19, 13, 9, 296), (19, 13, 10, 296), (19, 13, 11, 296),
   (19, 13, 12, 230), (19, 14, 0, 232), (19, 14, 1, 232), (19, 14, 2, 232), (19, 14, 3, 232),
   (19, 14, 4, 232), (19, 14, 5, 232), (19, 14, 6, 232), (19, 14, 7, 232), (19, 14, 8, 232),
   (19, 14, 9, 232), (19, 14, 10, 232), (19, 14, 11, 232), (19, 14, 12, 232), (19, 14, 13, 168),
   (19, 15, 0, 169), (19, 15, 1, 169), (19, 15, 2, 169), (19, 15, 3, 169), (19, 15, 4, 169),
   (19, 15, 5, 169), (19, 15, 6, 169), (19, 15, 7, 169), (19, 15, 8, 169), (19, 15, 9, 169),
   (19, 15, 10, 169), (19, 15, 11, 169), (19, 15, 12, 169), (19, 15, 13, 169), (19, 15, 14, 104),
   (19, 16, 0, 108), (19, 16, 1, 108), (19, 16, 2, 108), (19, 16, 3, 108), (19, 16, 4, 108),
   (19, 16, 5, 108), (19, 16, 6, 108), (19, 16, 7, 108), (19, 16, 8, 108), (19, 16, 9, 108),
   (19, 16, 10, 108), (19, 16, 11, 108), (19, 16, 12, 108), (19, 16, 13, 108), (19, 16, 14, 85),
   (19, 16, 15, 41), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 36), (19, 17, 10, 34), (19, 17, 11, 32), (19, 17, 12, 28), (19, 17, 13, 23),
   (19, 17, 14, 15), (19, 17, 15, 3)]

theorem tableRppW_19_53_16_pass :
    ∀ e ∈ tableRppW_19_53_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 27/8`, `M = 512`. -/
def tableRppW_19_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 627), (19, 4, 1, 627), (19, 4, 2, 627), (19, 4, 3, 486),
   (19, 5, 0, 629), (19, 5, 1, 629), (19, 5, 2, 629), (19, 5, 3, 629), (19, 5, 4, 499),
   (19, 6, 0, 619), (19, 6, 1, 619), (19, 6, 2, 619), (19, 6, 3, 619), (19, 6, 4, 619),
   (19, 6, 5, 501), (19, 7, 0, 596), (19, 7, 1, 596), (19, 7, 2, 596), (19, 7, 3, 596),
   (19, 7, 4, 596), (19, 7, 5, 596), (19, 7, 6, 491), (19, 8, 0, 563), (19, 8, 1, 563),
   (19, 8, 2, 563), (19, 8, 3, 563), (19, 8, 4, 563), (19, 8, 5, 563), (19, 8, 6, 563),
   (19, 8, 7, 468), (19, 9, 0, 521), (19, 9, 1, 521), (19, 9, 2, 521), (19, 9, 3, 521),
   (19, 9, 4, 521), (19, 9, 5, 521), (19, 9, 6, 521), (19, 9, 7, 521), (19, 9, 8, 435),
   (19, 10, 0, 471), (19, 10, 1, 471), (19, 10, 2, 471), (19, 10, 3, 471), (19, 10, 4, 471),
   (19, 10, 5, 471), (19, 10, 6, 471), (19, 10, 7, 471), (19, 10, 8, 471), (19, 10, 9, 393),
   (19, 11, 0, 417), (19, 11, 1, 417), (19, 11, 2, 417), (19, 11, 3, 417), (19, 11, 4, 417),
   (19, 11, 5, 417), (19, 11, 6, 417), (19, 11, 7, 417), (19, 11, 8, 417), (19, 11, 9, 417),
   (19, 11, 10, 343), (19, 12, 0, 358), (19, 12, 1, 358), (19, 12, 2, 358), (19, 12, 3, 358),
   (19, 12, 4, 358), (19, 12, 5, 358), (19, 12, 6, 358), (19, 12, 7, 358), (19, 12, 8, 358),
   (19, 12, 9, 358), (19, 12, 10, 358), (19, 12, 11, 289), (19, 13, 0, 295), (19, 13, 1, 295),
   (19, 13, 2, 295), (19, 13, 3, 295), (19, 13, 4, 295), (19, 13, 5, 295), (19, 13, 6, 295),
   (19, 13, 7, 295), (19, 13, 8, 295), (19, 13, 9, 295), (19, 13, 10, 295), (19, 13, 11, 295),
   (19, 13, 12, 230), (19, 14, 0, 232), (19, 14, 1, 232), (19, 14, 2, 232), (19, 14, 3, 232),
   (19, 14, 4, 232), (19, 14, 5, 232), (19, 14, 6, 232), (19, 14, 7, 232), (19, 14, 8, 232),
   (19, 14, 9, 232), (19, 14, 10, 232), (19, 14, 11, 232), (19, 14, 12, 232), (19, 14, 13, 167),
   (19, 15, 0, 168), (19, 15, 1, 168), (19, 15, 2, 168), (19, 15, 3, 168), (19, 15, 4, 168),
   (19, 15, 5, 168), (19, 15, 6, 168), (19, 15, 7, 168), (19, 15, 8, 168), (19, 15, 9, 168),
   (19, 15, 10, 168), (19, 15, 11, 168), (19, 15, 12, 168), (19, 15, 13, 168), (19, 15, 14, 104),
   (19, 16, 0, 107), (19, 16, 1, 107), (19, 16, 2, 107), (19, 16, 3, 107), (19, 16, 4, 107),
   (19, 16, 5, 107), (19, 16, 6, 107), (19, 16, 7, 107), (19, 16, 8, 107), (19, 16, 9, 107),
   (19, 16, 10, 107), (19, 16, 11, 107), (19, 16, 12, 107), (19, 16, 13, 107), (19, 16, 14, 84),
   (19, 16, 15, 40), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 36), (19, 17, 10, 34), (19, 17, 11, 31), (19, 17, 12, 28), (19, 17, 13, 23),
   (19, 17, 14, 15), (19, 17, 15, 3)]

theorem tableRppW_19_27_8_pass :
    ∀ e ∈ tableRppW_19_27_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 55/16`, `M = 512`. -/
def tableRppW_19_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 627), (19, 4, 1, 627), (19, 4, 2, 627), (19, 4, 3, 486),
   (19, 5, 0, 628), (19, 5, 1, 628), (19, 5, 2, 628), (19, 5, 3, 628), (19, 5, 4, 499),
   (19, 6, 0, 618), (19, 6, 1, 618), (19, 6, 2, 618), (19, 6, 3, 618), (19, 6, 4, 618),
   (19, 6, 5, 500), (19, 7, 0, 596), (19, 7, 1, 596), (19, 7, 2, 596), (19, 7, 3, 596),
   (19, 7, 4, 596), (19, 7, 5, 596), (19, 7, 6, 490), (19, 8, 0, 562), (19, 8, 1, 562),
   (19, 8, 2, 562), (19, 8, 3, 562), (19, 8, 4, 562), (19, 8, 5, 562), (19, 8, 6, 562),
   (19, 8, 7, 468), (19, 9, 0, 520), (19, 9, 1, 520), (19, 9, 2, 520), (19, 9, 3, 520),
   (19, 9, 4, 520), (19, 9, 5, 520), (19, 9, 6, 520), (19, 9, 7, 520), (19, 9, 8, 434),
   (19, 10, 0, 470), (19, 10, 1, 470), (19, 10, 2, 470), (19, 10, 3, 470), (19, 10, 4, 470),
   (19, 10, 5, 470), (19, 10, 6, 470), (19, 10, 7, 470), (19, 10, 8, 470), (19, 10, 9, 392),
   (19, 11, 0, 416), (19, 11, 1, 416), (19, 11, 2, 416), (19, 11, 3, 416), (19, 11, 4, 416),
   (19, 11, 5, 416), (19, 11, 6, 416), (19, 11, 7, 416), (19, 11, 8, 416), (19, 11, 9, 416),
   (19, 11, 10, 342), (19, 12, 0, 357), (19, 12, 1, 357), (19, 12, 2, 357), (19, 12, 3, 357),
   (19, 12, 4, 357), (19, 12, 5, 357), (19, 12, 6, 357), (19, 12, 7, 357), (19, 12, 8, 357),
   (19, 12, 9, 357), (19, 12, 10, 357), (19, 12, 11, 288), (19, 13, 0, 295), (19, 13, 1, 295),
   (19, 13, 2, 295), (19, 13, 3, 295), (19, 13, 4, 295), (19, 13, 5, 295), (19, 13, 6, 295),
   (19, 13, 7, 295), (19, 13, 8, 295), (19, 13, 9, 295), (19, 13, 10, 295), (19, 13, 11, 295),
   (19, 13, 12, 229), (19, 14, 0, 231), (19, 14, 1, 231), (19, 14, 2, 231), (19, 14, 3, 231),
   (19, 14, 4, 231), (19, 14, 5, 231), (19, 14, 6, 231), (19, 14, 7, 231), (19, 14, 8, 231),
   (19, 14, 9, 231), (19, 14, 10, 231), (19, 14, 11, 231), (19, 14, 12, 231), (19, 14, 13, 167),
   (19, 15, 0, 168), (19, 15, 1, 168), (19, 15, 2, 168), (19, 15, 3, 168), (19, 15, 4, 168),
   (19, 15, 5, 168), (19, 15, 6, 168), (19, 15, 7, 168), (19, 15, 8, 168), (19, 15, 9, 168),
   (19, 15, 10, 168), (19, 15, 11, 168), (19, 15, 12, 168), (19, 15, 13, 168), (19, 15, 14, 103),
   (19, 16, 0, 107), (19, 16, 1, 107), (19, 16, 2, 107), (19, 16, 3, 107), (19, 16, 4, 107),
   (19, 16, 5, 107), (19, 16, 6, 107), (19, 16, 7, 107), (19, 16, 8, 107), (19, 16, 9, 107),
   (19, 16, 10, 107), (19, 16, 11, 107), (19, 16, 12, 107), (19, 16, 13, 107), (19, 16, 14, 84),
   (19, 16, 15, 40), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 36), (19, 17, 10, 34), (19, 17, 11, 31), (19, 17, 12, 27), (19, 17, 13, 22),
   (19, 17, 14, 15), (19, 17, 15, 3)]

theorem tableRppW_19_55_16_pass :
    ∀ e ∈ tableRppW_19_55_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 57/16`, `M = 512`. -/
def tableRppW_19_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 627), (19, 4, 1, 627), (19, 4, 2, 627), (19, 4, 3, 486),
   (19, 5, 0, 626), (19, 5, 1, 626), (19, 5, 2, 626), (19, 5, 3, 626), (19, 5, 4, 499),
   (19, 6, 0, 617), (19, 6, 1, 617), (19, 6, 2, 617), (19, 6, 3, 617), (19, 6, 4, 617),
   (19, 6, 5, 498), (19, 7, 0, 594), (19, 7, 1, 594), (19, 7, 2, 594), (19, 7, 3, 594),
   (19, 7, 4, 594), (19, 7, 5, 594), (19, 7, 6, 489), (19, 8, 0, 560), (19, 8, 1, 560),
   (19, 8, 2, 560), (19, 8, 3, 560), (19, 8, 4, 560), (19, 8, 5, 560), (19, 8, 6, 560),
   (19, 8, 7, 466), (19, 9, 0, 518), (19, 9, 1, 518), (19, 9, 2, 518), (19, 9, 3, 518),
   (19, 9, 4, 518), (19, 9, 5, 518), (19, 9, 6, 518), (19, 9, 7, 518), (19, 9, 8, 432),
   (19, 10, 0, 469), (19, 10, 1, 469), (19, 10, 2, 469), (19, 10, 3, 469), (19, 10, 4, 469),
   (19, 10, 5, 469), (19, 10, 6, 469), (19, 10, 7, 469), (19, 10, 8, 469), (19, 10, 9, 390),
   (19, 11, 0, 414), (19, 11, 1, 414), (19, 11, 2, 414), (19, 11, 3, 414), (19, 11, 4, 414),
   (19, 11, 5, 414), (19, 11, 6, 414), (19, 11, 7, 414), (19, 11, 8, 414), (19, 11, 9, 414),
   (19, 11, 10, 341), (19, 12, 0, 355), (19, 12, 1, 355), (19, 12, 2, 355), (19, 12, 3, 355),
   (19, 12, 4, 355), (19, 12, 5, 355), (19, 12, 6, 355), (19, 12, 7, 355), (19, 12, 8, 355),
   (19, 12, 9, 355), (19, 12, 10, 355), (19, 12, 11, 286), (19, 13, 0, 293), (19, 13, 1, 293),
   (19, 13, 2, 293), (19, 13, 3, 293), (19, 13, 4, 293), (19, 13, 5, 293), (19, 13, 6, 293),
   (19, 13, 7, 293), (19, 13, 8, 293), (19, 13, 9, 293), (19, 13, 10, 293), (19, 13, 11, 293),
   (19, 13, 12, 227), (19, 14, 0, 230), (19, 14, 1, 230), (19, 14, 2, 230), (19, 14, 3, 230),
   (19, 14, 4, 230), (19, 14, 5, 230), (19, 14, 6, 230), (19, 14, 7, 230), (19, 14, 8, 230),
   (19, 14, 9, 230), (19, 14, 10, 230), (19, 14, 11, 230), (19, 14, 12, 230), (19, 14, 13, 165),
   (19, 15, 0, 167), (19, 15, 1, 167), (19, 15, 2, 167), (19, 15, 3, 167), (19, 15, 4, 167),
   (19, 15, 5, 167), (19, 15, 6, 167), (19, 15, 7, 167), (19, 15, 8, 167), (19, 15, 9, 167),
   (19, 15, 10, 167), (19, 15, 11, 167), (19, 15, 12, 167), (19, 15, 13, 167), (19, 15, 14, 102),
   (19, 16, 0, 106), (19, 16, 1, 106), (19, 16, 2, 106), (19, 16, 3, 106), (19, 16, 4, 106),
   (19, 16, 5, 106), (19, 16, 6, 106), (19, 16, 7, 106), (19, 16, 8, 106), (19, 16, 9, 106),
   (19, 16, 10, 106), (19, 16, 11, 106), (19, 16, 12, 106), (19, 16, 13, 106), (19, 16, 14, 83),
   (19, 16, 15, 39), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 35), (19, 17, 10, 33), (19, 17, 11, 30), (19, 17, 12, 27), (19, 17, 13, 22),
   (19, 17, 14, 14), (19, 17, 15, 2)]

theorem tableRppW_19_57_16_pass :
    ∀ e ∈ tableRppW_19_57_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 61/16`, `M = 512`. -/
def tableRppW_19_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 626), (19, 4, 1, 626), (19, 4, 2, 626), (19, 4, 3, 486),
   (19, 5, 0, 624), (19, 5, 1, 624), (19, 5, 2, 624), (19, 5, 3, 624), (19, 5, 4, 498),
   (19, 6, 0, 613), (19, 6, 1, 613), (19, 6, 2, 613), (19, 6, 3, 613), (19, 6, 4, 613),
   (19, 6, 5, 496), (19, 7, 0, 590), (19, 7, 1, 590), (19, 7, 2, 590), (19, 7, 3, 590),
   (19, 7, 4, 590), (19, 7, 5, 590), (19, 7, 6, 485), (19, 8, 0, 557), (19, 8, 1, 557),
   (19, 8, 2, 557), (19, 8, 3, 557), (19, 8, 4, 557), (19, 8, 5, 557), (19, 8, 6, 557),
   (19, 8, 7, 462), (19, 9, 0, 515), (19, 9, 1, 515), (19, 9, 2, 515), (19, 9, 3, 515),
   (19, 9, 4, 515), (19, 9, 5, 515), (19, 9, 6, 515), (19, 9, 7, 515), (19, 9, 8, 429),
   (19, 10, 0, 466), (19, 10, 1, 466), (19, 10, 2, 466), (19, 10, 3, 466), (19, 10, 4, 466),
   (19, 10, 5, 466), (19, 10, 6, 466), (19, 10, 7, 466), (19, 10, 8, 466), (19, 10, 9, 387),
   (19, 11, 0, 411), (19, 11, 1, 411), (19, 11, 2, 411), (19, 11, 3, 411), (19, 11, 4, 411),
   (19, 11, 5, 411), (19, 11, 6, 411), (19, 11, 7, 411), (19, 11, 8, 411), (19, 11, 9, 411),
   (19, 11, 10, 338), (19, 12, 0, 353), (19, 12, 1, 353), (19, 12, 2, 353), (19, 12, 3, 353),
   (19, 12, 4, 353), (19, 12, 5, 353), (19, 12, 6, 353), (19, 12, 7, 353), (19, 12, 8, 353),
   (19, 12, 9, 353), (19, 12, 10, 353), (19, 12, 11, 283), (19, 13, 0, 291), (19, 13, 1, 291),
   (19, 13, 2, 291), (19, 13, 3, 291), (19, 13, 4, 291), (19, 13, 5, 291), (19, 13, 6, 291),
   (19, 13, 7, 291), (19, 13, 8, 291), (19, 13, 9, 291), (19, 13, 10, 291), (19, 13, 11, 291),
   (19, 13, 12, 225), (19, 14, 0, 228), (19, 14, 1, 228), (19, 14, 2, 228), (19, 14, 3, 228),
   (19, 14, 4, 228), (19, 14, 5, 228), (19, 14, 6, 228), (19, 14, 7, 228), (19, 14, 8, 228),
   (19, 14, 9, 228), (19, 14, 10, 228), (19, 14, 11, 228), (19, 14, 12, 228), (19, 14, 13, 163),
   (19, 15, 0, 165), (19, 15, 1, 165), (19, 15, 2, 165), (19, 15, 3, 165), (19, 15, 4, 165),
   (19, 15, 5, 165), (19, 15, 6, 165), (19, 15, 7, 165), (19, 15, 8, 165), (19, 15, 9, 165),
   (19, 15, 10, 165), (19, 15, 11, 165), (19, 15, 12, 165), (19, 15, 13, 165), (19, 15, 14, 100),
   (19, 16, 0, 105), (19, 16, 1, 105), (19, 16, 2, 105), (19, 16, 3, 105), (19, 16, 4, 105),
   (19, 16, 5, 105), (19, 16, 6, 105), (19, 16, 7, 105), (19, 16, 8, 105), (19, 16, 9, 105),
   (19, 16, 10, 105), (19, 16, 11, 105), (19, 16, 12, 105), (19, 16, 13, 105), (19, 16, 14, 82),
   (19, 16, 15, 37), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 36),
   (19, 17, 9, 34), (19, 17, 10, 32), (19, 17, 11, 29), (19, 17, 12, 26), (19, 17, 13, 21),
   (19, 17, 14, 13), (19, 17, 15, 1)]

theorem tableRppW_19_61_16_pass :
    ∀ e ∈ tableRppW_19_61_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 69/16`, `M = 512`. -/
def tableRppW_19_69_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 626), (19, 4, 1, 626), (19, 4, 2, 626), (19, 4, 3, 486),
   (19, 5, 0, 621), (19, 5, 1, 621), (19, 5, 2, 621), (19, 5, 3, 621), (19, 5, 4, 498),
   (19, 6, 0, 606), (19, 6, 1, 606), (19, 6, 2, 606), (19, 6, 3, 606), (19, 6, 4, 606),
   (19, 6, 5, 493), (19, 7, 0, 583), (19, 7, 1, 583), (19, 7, 2, 583), (19, 7, 3, 583),
   (19, 7, 4, 583), (19, 7, 5, 583), (19, 7, 6, 478), (19, 8, 0, 550), (19, 8, 1, 550),
   (19, 8, 2, 550), (19, 8, 3, 550), (19, 8, 4, 550), (19, 8, 5, 550), (19, 8, 6, 550),
   (19, 8, 7, 455), (19, 9, 0, 508), (19, 9, 1, 508), (19, 9, 2, 508), (19, 9, 3, 508),
   (19, 9, 4, 508), (19, 9, 5, 508), (19, 9, 6, 508), (19, 9, 7, 508), (19, 9, 8, 422),
   (19, 10, 0, 460), (19, 10, 1, 460), (19, 10, 2, 460), (19, 10, 3, 460), (19, 10, 4, 460),
   (19, 10, 5, 460), (19, 10, 6, 460), (19, 10, 7, 460), (19, 10, 8, 460), (19, 10, 9, 380),
   (19, 11, 0, 406), (19, 11, 1, 406), (19, 11, 2, 406), (19, 11, 3, 406), (19, 11, 4, 406),
   (19, 11, 5, 406), (19, 11, 6, 406), (19, 11, 7, 406), (19, 11, 8, 406), (19, 11, 9, 406),
   (19, 11, 10, 332), (19, 12, 0, 348), (19, 12, 1, 348), (19, 12, 2, 348), (19, 12, 3, 348),
   (19, 12, 4, 348), (19, 12, 5, 348), (19, 12, 6, 348), (19, 12, 7, 348), (19, 12, 8, 348),
   (19, 12, 9, 348), (19, 12, 10, 348), (19, 12, 11, 278), (19, 13, 0, 287), (19, 13, 1, 287),
   (19, 13, 2, 287), (19, 13, 3, 287), (19, 13, 4, 287), (19, 13, 5, 287), (19, 13, 6, 287),
   (19, 13, 7, 287), (19, 13, 8, 287), (19, 13, 9, 287), (19, 13, 10, 287), (19, 13, 11, 287),
   (19, 13, 12, 220), (19, 14, 0, 224), (19, 14, 1, 224), (19, 14, 2, 224), (19, 14, 3, 224),
   (19, 14, 4, 224), (19, 14, 5, 224), (19, 14, 6, 224), (19, 14, 7, 224), (19, 14, 8, 224),
   (19, 14, 9, 224), (19, 14, 10, 224), (19, 14, 11, 224), (19, 14, 12, 224), (19, 14, 13, 159),
   (19, 15, 0, 162), (19, 15, 1, 162), (19, 15, 2, 162), (19, 15, 3, 162), (19, 15, 4, 162),
   (19, 15, 5, 162), (19, 15, 6, 162), (19, 15, 7, 162), (19, 15, 8, 162), (19, 15, 9, 162),
   (19, 15, 10, 162), (19, 15, 11, 162), (19, 15, 12, 162), (19, 15, 13, 162), (19, 15, 14, 96),
   (19, 16, 0, 102), (19, 16, 1, 102), (19, 16, 2, 102), (19, 16, 3, 102), (19, 16, 4, 102),
   (19, 16, 5, 102), (19, 16, 6, 102), (19, 16, 7, 102), (19, 16, 8, 102), (19, 16, 9, 102),
   (19, 16, 10, 102), (19, 16, 11, 102), (19, 16, 12, 102), (19, 16, 13, 102), (19, 16, 14, 79),
   (19, 16, 15, 34), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 36), (19, 17, 7, 36), (19, 17, 8, 34),
   (19, 17, 9, 32), (19, 17, 10, 30), (19, 17, 11, 27), (19, 17, 12, 24), (19, 17, 13, 19),
   (19, 17, 14, 11)]

theorem tableRppW_19_69_16_pass :
    ∀ e ∈ tableRppW_19_69_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((69 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 79/16`, `M = 512`. -/
def tableRppW_19_79_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 626), (19, 4, 1, 626), (19, 4, 2, 626), (19, 4, 3, 486),
   (19, 5, 0, 621), (19, 5, 1, 621), (19, 5, 2, 621), (19, 5, 3, 621), (19, 5, 4, 498),
   (19, 6, 0, 602), (19, 6, 1, 602), (19, 6, 2, 602), (19, 6, 3, 602), (19, 6, 4, 602),
   (19, 6, 5, 493), (19, 7, 0, 576), (19, 7, 1, 576), (19, 7, 2, 576), (19, 7, 3, 576),
   (19, 7, 4, 576), (19, 7, 5, 576), (19, 7, 6, 474), (19, 8, 0, 543), (19, 8, 1, 543),
   (19, 8, 2, 543), (19, 8, 3, 543), (19, 8, 4, 543), (19, 8, 5, 543), (19, 8, 6, 543),
   (19, 8, 7, 448), (19, 9, 0, 502), (19, 9, 1, 502), (19, 9, 2, 502), (19, 9, 3, 502),
   (19, 9, 4, 502), (19, 9, 5, 502), (19, 9, 6, 502), (19, 9, 7, 502), (19, 9, 8, 415),
   (19, 10, 0, 454), (19, 10, 1, 454), (19, 10, 2, 454), (19, 10, 3, 454), (19, 10, 4, 454),
   (19, 10, 5, 454), (19, 10, 6, 454), (19, 10, 7, 454), (19, 10, 8, 454), (19, 10, 9, 374),
   (19, 11, 0, 400), (19, 11, 1, 400), (19, 11, 2, 400), (19, 11, 3, 400), (19, 11, 4, 400),
   (19, 11, 5, 400), (19, 11, 6, 400), (19, 11, 7, 400), (19, 11, 8, 400), (19, 11, 9, 400),
   (19, 11, 10, 326), (19, 12, 0, 342), (19, 12, 1, 342), (19, 12, 2, 342), (19, 12, 3, 342),
   (19, 12, 4, 342), (19, 12, 5, 342), (19, 12, 6, 342), (19, 12, 7, 342), (19, 12, 8, 342),
   (19, 12, 9, 342), (19, 12, 10, 342), (19, 12, 11, 272), (19, 13, 0, 282), (19, 13, 1, 282),
   (19, 13, 2, 282), (19, 13, 3, 282), (19, 13, 4, 282), (19, 13, 5, 282), (19, 13, 6, 282),
   (19, 13, 7, 282), (19, 13, 8, 282), (19, 13, 9, 282), (19, 13, 10, 282), (19, 13, 11, 282),
   (19, 13, 12, 214), (19, 14, 0, 220), (19, 14, 1, 220), (19, 14, 2, 220), (19, 14, 3, 220),
   (19, 14, 4, 220), (19, 14, 5, 220), (19, 14, 6, 220), (19, 14, 7, 220), (19, 14, 8, 220),
   (19, 14, 9, 220), (19, 14, 10, 220), (19, 14, 11, 220), (19, 14, 12, 220), (19, 14, 13, 154),
   (19, 15, 0, 159), (19, 15, 1, 159), (19, 15, 2, 159), (19, 15, 3, 159), (19, 15, 4, 159),
   (19, 15, 5, 159), (19, 15, 6, 159), (19, 15, 7, 159), (19, 15, 8, 159), (19, 15, 9, 159),
   (19, 15, 10, 159), (19, 15, 11, 159), (19, 15, 12, 159), (19, 15, 13, 159), (19, 15, 14, 92),
   (19, 16, 0, 100), (19, 16, 1, 100), (19, 16, 2, 100), (19, 16, 3, 100), (19, 16, 4, 100),
   (19, 16, 5, 100), (19, 16, 6, 100), (19, 16, 7, 100), (19, 16, 8, 100), (19, 16, 9, 100),
   (19, 16, 10, 100), (19, 16, 11, 100), (19, 16, 12, 100), (19, 16, 13, 100), (19, 16, 14, 76),
   (19, 16, 15, 31), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 36), (19, 17, 6, 35), (19, 17, 7, 34), (19, 17, 8, 32),
   (19, 17, 9, 31), (19, 17, 10, 28), (19, 17, 11, 26), (19, 17, 12, 22), (19, 17, 13, 17),
   (19, 17, 14, 9)]

theorem tableRppW_19_79_16_pass :
    ∀ e ∈ tableRppW_19_79_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((79 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 11/2`, `M = 512`. -/
def tableRppW_19_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 626), (19, 4, 1, 626), (19, 4, 2, 626), (19, 4, 3, 486),
   (19, 5, 0, 621), (19, 5, 1, 621), (19, 5, 2, 621), (19, 5, 3, 621), (19, 5, 4, 498),
   (19, 6, 0, 602), (19, 6, 1, 602), (19, 6, 2, 602), (19, 6, 3, 602), (19, 6, 4, 602),
   (19, 6, 5, 493), (19, 7, 0, 573), (19, 7, 1, 573), (19, 7, 2, 573), (19, 7, 3, 573),
   (19, 7, 4, 573), (19, 7, 5, 573), (19, 7, 6, 474), (19, 8, 0, 538), (19, 8, 1, 538),
   (19, 8, 2, 538), (19, 8, 3, 538), (19, 8, 4, 538), (19, 8, 5, 538), (19, 8, 6, 538),
   (19, 8, 7, 445), (19, 9, 0, 497), (19, 9, 1, 497), (19, 9, 2, 497), (19, 9, 3, 497),
   (19, 9, 4, 497), (19, 9, 5, 497), (19, 9, 6, 497), (19, 9, 7, 497), (19, 9, 8, 410),
   (19, 10, 0, 449), (19, 10, 1, 449), (19, 10, 2, 449), (19, 10, 3, 449), (19, 10, 4, 449),
   (19, 10, 5, 449), (19, 10, 6, 449), (19, 10, 7, 449), (19, 10, 8, 449), (19, 10, 9, 369),
   (19, 11, 0, 396), (19, 11, 1, 396), (19, 11, 2, 396), (19, 11, 3, 396), (19, 11, 4, 396),
   (19, 11, 5, 396), (19, 11, 6, 396), (19, 11, 7, 396), (19, 11, 8, 396), (19, 11, 9, 396),
   (19, 11, 10, 321), (19, 12, 0, 338), (19, 12, 1, 338), (19, 12, 2, 338), (19, 12, 3, 338),
   (19, 12, 4, 338), (19, 12, 5, 338), (19, 12, 6, 338), (19, 12, 7, 338), (19, 12, 8, 338),
   (19, 12, 9, 338), (19, 12, 10, 338), (19, 12, 11, 268), (19, 13, 0, 278), (19, 13, 1, 278),
   (19, 13, 2, 278), (19, 13, 3, 278), (19, 13, 4, 278), (19, 13, 5, 278), (19, 13, 6, 278),
   (19, 13, 7, 278), (19, 13, 8, 278), (19, 13, 9, 278), (19, 13, 10, 278), (19, 13, 11, 278),
   (19, 13, 12, 210), (19, 14, 0, 217), (19, 14, 1, 217), (19, 14, 2, 217), (19, 14, 3, 217),
   (19, 14, 4, 217), (19, 14, 5, 217), (19, 14, 6, 217), (19, 14, 7, 217), (19, 14, 8, 217),
   (19, 14, 9, 217), (19, 14, 10, 217), (19, 14, 11, 217), (19, 14, 12, 217), (19, 14, 13, 150),
   (19, 15, 0, 156), (19, 15, 1, 156), (19, 15, 2, 156), (19, 15, 3, 156), (19, 15, 4, 156),
   (19, 15, 5, 156), (19, 15, 6, 156), (19, 15, 7, 156), (19, 15, 8, 156), (19, 15, 9, 156),
   (19, 15, 10, 156), (19, 15, 11, 156), (19, 15, 12, 156), (19, 15, 13, 156), (19, 15, 14, 89),
   (19, 16, 0, 98), (19, 16, 1, 98), (19, 16, 2, 98), (19, 16, 3, 98), (19, 16, 4, 98),
   (19, 16, 5, 98), (19, 16, 6, 98), (19, 16, 7, 98), (19, 16, 8, 98), (19, 16, 9, 98),
   (19, 16, 10, 98), (19, 16, 11, 98), (19, 16, 12, 98), (19, 16, 13, 98), (19, 16, 14, 74),
   (19, 16, 15, 28), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 36), (19, 17, 5, 35), (19, 17, 6, 34), (19, 17, 7, 33), (19, 17, 8, 31),
   (19, 17, 9, 29), (19, 17, 10, 27), (19, 17, 11, 24), (19, 17, 12, 21), (19, 17, 13, 15),
   (19, 17, 14, 7)]

theorem tableRppW_19_11_2_pass :
    ∀ e ∈ tableRppW_19_11_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 6/1`, `M = 512`. -/
def tableRppW_19_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 626), (19, 4, 1, 626), (19, 4, 2, 626), (19, 4, 3, 486),
   (19, 5, 0, 621), (19, 5, 1, 621), (19, 5, 2, 621), (19, 5, 3, 621), (19, 5, 4, 498),
   (19, 6, 0, 602), (19, 6, 1, 602), (19, 6, 2, 602), (19, 6, 3, 602), (19, 6, 4, 602),
   (19, 6, 5, 493), (19, 7, 0, 572), (19, 7, 1, 572), (19, 7, 2, 572), (19, 7, 3, 572),
   (19, 7, 4, 572), (19, 7, 5, 572), (19, 7, 6, 474), (19, 8, 0, 535), (19, 8, 1, 535),
   (19, 8, 2, 535), (19, 8, 3, 535), (19, 8, 4, 535), (19, 8, 5, 535), (19, 8, 6, 535),
   (19, 8, 7, 444), (19, 9, 0, 492), (19, 9, 1, 492), (19, 9, 2, 492), (19, 9, 3, 492),
   (19, 9, 4, 492), (19, 9, 5, 492), (19, 9, 6, 492), (19, 9, 7, 492), (19, 9, 8, 407),
   (19, 10, 0, 445), (19, 10, 1, 445), (19, 10, 2, 445), (19, 10, 3, 445), (19, 10, 4, 445),
   (19, 10, 5, 445), (19, 10, 6, 445), (19, 10, 7, 445), (19, 10, 8, 445), (19, 10, 9, 364),
   (19, 11, 0, 392), (19, 11, 1, 392), (19, 11, 2, 392), (19, 11, 3, 392), (19, 11, 4, 392),
   (19, 11, 5, 392), (19, 11, 6, 392), (19, 11, 7, 392), (19, 11, 8, 392), (19, 11, 9, 392),
   (19, 11, 10, 317), (19, 12, 0, 335), (19, 12, 1, 335), (19, 12, 2, 335), (19, 12, 3, 335),
   (19, 12, 4, 335), (19, 12, 5, 335), (19, 12, 6, 335), (19, 12, 7, 335), (19, 12, 8, 335),
   (19, 12, 9, 335), (19, 12, 10, 335), (19, 12, 11, 264), (19, 13, 0, 276), (19, 13, 1, 276),
   (19, 13, 2, 276), (19, 13, 3, 276), (19, 13, 4, 276), (19, 13, 5, 276), (19, 13, 6, 276),
   (19, 13, 7, 276), (19, 13, 8, 276), (19, 13, 9, 276), (19, 13, 10, 276), (19, 13, 11, 276),
   (19, 13, 12, 207), (19, 14, 0, 215), (19, 14, 1, 215), (19, 14, 2, 215), (19, 14, 3, 215),
   (19, 14, 4, 215), (19, 14, 5, 215), (19, 14, 6, 215), (19, 14, 7, 215), (19, 14, 8, 215),
   (19, 14, 9, 215), (19, 14, 10, 215), (19, 14, 11, 215), (19, 14, 12, 215), (19, 14, 13, 148),
   (19, 15, 0, 154), (19, 15, 1, 154), (19, 15, 2, 154), (19, 15, 3, 154), (19, 15, 4, 154),
   (19, 15, 5, 154), (19, 15, 6, 154), (19, 15, 7, 154), (19, 15, 8, 154), (19, 15, 9, 154),
   (19, 15, 10, 154), (19, 15, 11, 154), (19, 15, 12, 154), (19, 15, 13, 154), (19, 15, 14, 87),
   (19, 16, 0, 97), (19, 16, 1, 97), (19, 16, 2, 97), (19, 16, 3, 97), (19, 16, 4, 97),
   (19, 16, 5, 97), (19, 16, 6, 97), (19, 16, 7, 97), (19, 16, 8, 97), (19, 16, 9, 97),
   (19, 16, 10, 97), (19, 16, 11, 97), (19, 16, 12, 97), (19, 16, 13, 97), (19, 16, 14, 73),
   (19, 16, 15, 26), (19, 17, 0, 34), (19, 17, 1, 36), (19, 17, 2, 36), (19, 17, 3, 36),
   (19, 17, 4, 35), (19, 17, 5, 34), (19, 17, 6, 33), (19, 17, 7, 32), (19, 17, 8, 30),
   (19, 17, 9, 28), (19, 17, 10, 26), (19, 17, 11, 23), (19, 17, 12, 19), (19, 17, 13, 14),
   (19, 17, 14, 6)]

theorem tableRppW_19_6_1_pass :
    ∀ e ∈ tableRppW_19_6_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 19`, `W_hi = 19/2`, `M = 512`. -/
def tableRppW_19_19_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 229), (19, 2, 0, 577), (19, 2, 1, 369), (19, 3, 0, 614), (19, 3, 1, 614),
   (19, 3, 2, 449), (19, 4, 0, 626), (19, 4, 1, 626), (19, 4, 2, 626), (19, 4, 3, 486),
   (19, 5, 0, 621), (19, 5, 1, 621), (19, 5, 2, 621), (19, 5, 3, 621), (19, 5, 4, 498),
   (19, 6, 0, 602), (19, 6, 1, 602), (19, 6, 2, 602), (19, 6, 3, 602), (19, 6, 4, 602),
   (19, 6, 5, 493), (19, 7, 0, 572), (19, 7, 1, 572), (19, 7, 2, 572), (19, 7, 3, 572),
   (19, 7, 4, 572), (19, 7, 5, 572), (19, 7, 6, 474), (19, 8, 0, 534), (19, 8, 1, 534),
   (19, 8, 2, 534), (19, 8, 3, 534), (19, 8, 4, 534), (19, 8, 5, 534), (19, 8, 6, 534),
   (19, 8, 7, 444), (19, 9, 0, 489), (19, 9, 1, 489), (19, 9, 2, 489), (19, 9, 3, 489),
   (19, 9, 4, 489), (19, 9, 5, 489), (19, 9, 6, 489), (19, 9, 7, 489), (19, 9, 8, 406),
   (19, 10, 0, 438), (19, 10, 1, 438), (19, 10, 2, 438), (19, 10, 3, 438), (19, 10, 4, 438),
   (19, 10, 5, 438), (19, 10, 6, 438), (19, 10, 7, 438), (19, 10, 8, 438), (19, 10, 9, 361),
   (19, 11, 0, 384), (19, 11, 1, 384), (19, 11, 2, 384), (19, 11, 3, 384), (19, 11, 4, 384),
   (19, 11, 5, 384), (19, 11, 6, 384), (19, 11, 7, 384), (19, 11, 8, 384), (19, 11, 9, 384),
   (19, 11, 10, 310), (19, 12, 0, 326), (19, 12, 1, 326), (19, 12, 2, 326), (19, 12, 3, 326),
   (19, 12, 4, 326), (19, 12, 5, 326), (19, 12, 6, 326), (19, 12, 7, 326), (19, 12, 8, 326),
   (19, 12, 9, 326), (19, 12, 10, 326), (19, 12, 11, 256), (19, 13, 0, 266), (19, 13, 1, 266),
   (19, 13, 2, 266), (19, 13, 3, 266), (19, 13, 4, 266), (19, 13, 5, 266), (19, 13, 6, 266),
   (19, 13, 7, 266), (19, 13, 8, 266), (19, 13, 9, 266), (19, 13, 10, 266), (19, 13, 11, 266),
   (19, 13, 12, 198), (19, 14, 0, 206), (19, 14, 1, 206), (19, 14, 2, 206), (19, 14, 3, 206),
   (19, 14, 4, 206), (19, 14, 5, 206), (19, 14, 6, 206), (19, 14, 7, 206), (19, 14, 8, 206),
   (19, 14, 9, 206), (19, 14, 10, 206), (19, 14, 11, 206), (19, 14, 12, 206), (19, 14, 13, 138),
   (19, 15, 0, 147), (19, 15, 1, 147), (19, 15, 2, 147), (19, 15, 3, 147), (19, 15, 4, 147),
   (19, 15, 5, 147), (19, 15, 6, 147), (19, 15, 7, 147), (19, 15, 8, 147), (19, 15, 9, 147),
   (19, 15, 10, 147), (19, 15, 11, 147), (19, 15, 12, 147), (19, 15, 13, 147), (19, 15, 14, 78),
   (19, 16, 0, 91), (19, 16, 1, 91), (19, 16, 2, 91), (19, 16, 3, 91), (19, 16, 4, 91),
   (19, 16, 5, 91), (19, 16, 6, 91), (19, 16, 7, 91), (19, 16, 8, 91), (19, 16, 9, 91),
   (19, 16, 10, 91), (19, 16, 11, 91), (19, 16, 12, 91), (19, 16, 13, 91), (19, 16, 14, 67),
   (19, 16, 15, 19), (19, 17, 0, 34), (19, 17, 1, 34), (19, 17, 2, 33), (19, 17, 3, 33),
   (19, 17, 4, 32), (19, 17, 5, 31), (19, 17, 6, 30), (19, 17, 7, 28), (19, 17, 8, 27),
   (19, 17, 9, 25), (19, 17, 10, 23), (19, 17, 11, 20), (19, 17, 12, 16), (19, 17, 13, 10),
   (19, 17, 14, 2)]

theorem tableRppW_19_19_2_pass :
    ∀ e ∈ tableRppW_19_19_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 19..19`, `M = 512`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (19, (37 : ℚ) / 16, tableRppW_19_37_16),
  (19, (39 : ℚ) / 16, tableRppW_19_39_16),
  (19, (11 : ℚ) / 4, tableRppW_19_11_4),
  (19, (3 : ℚ), tableRppW_19_3_1),
  (19, (51 : ℚ) / 16, tableRppW_19_51_16),
  (19, (53 : ℚ) / 16, tableRppW_19_53_16),
  (19, (27 : ℚ) / 8, tableRppW_19_27_8),
  (19, (55 : ℚ) / 16, tableRppW_19_55_16),
  (19, (57 : ℚ) / 16, tableRppW_19_57_16),
  (19, (61 : ℚ) / 16, tableRppW_19_61_16),
  (19, (69 : ℚ) / 16, tableRppW_19_69_16),
  (19, (79 : ℚ) / 16, tableRppW_19_79_16),
  (19, (11 : ℚ) / 2, tableRppW_19_11_2),
  (19, (6 : ℚ), tableRppW_19_6_1),
  (19, (19 : ℚ) / 2, tableRppW_19_19_2)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 128 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_19_37_16_pass e he
  · exact tableRppW_19_39_16_pass e he
  · exact tableRppW_19_11_4_pass e he
  · exact tableRppW_19_3_1_pass e he
  · exact tableRppW_19_51_16_pass e he
  · exact tableRppW_19_53_16_pass e he
  · exact tableRppW_19_27_8_pass e he
  · exact tableRppW_19_55_16_pass e he
  · exact tableRppW_19_57_16_pass e he
  · exact tableRppW_19_61_16_pass e he
  · exact tableRppW_19_69_16_pass e he
  · exact tableRppW_19_79_16_pass e he
  · exact tableRppW_19_11_2_pass e he
  · exact tableRppW_19_6_1_pass e he
  · exact tableRppW_19_19_2_pass e he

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

end LonelyRunner.BudgetTablesW19
