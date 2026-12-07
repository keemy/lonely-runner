module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 17..17`, `Q = 128`, `ρmin = 2`, `M = 512`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 128 2 n j s a 512 W_hi` shifts across `n = 17..17` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQ` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW17

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 17`) -/

def certRowsW_17_25_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 560), (17, 3, 1, 560)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c0_pass :
    ∀ e ∈ certRowsW_17_25_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 577), (17, 4, 1, 577), (17, 4, 2, 577), (17, 4, 3, 432)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c1_pass :
    ∀ e ∈ certRowsW_17_25_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 573), (17, 5, 1, 573), (17, 5, 2, 573), (17, 5, 3, 573), (17, 5, 4, 449)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c2_pass :
    ∀ e ∈ certRowsW_17_25_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 555), (17, 6, 1, 555), (17, 6, 2, 555), (17, 6, 3, 555), (17, 6, 4, 555),
   (17, 6, 5, 445)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c3_pass :
    ∀ e ∈ certRowsW_17_25_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 523), (17, 7, 1, 523), (17, 7, 2, 523), (17, 7, 3, 523), (17, 7, 4, 523),
   (17, 7, 5, 523), (17, 7, 6, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c4_pass :
    ∀ e ∈ certRowsW_17_25_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 482), (17, 8, 1, 482), (17, 8, 2, 482), (17, 8, 3, 482), (17, 8, 4, 482),
   (17, 8, 5, 482), (17, 8, 6, 482), (17, 8, 7, 395)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c5_pass :
    ∀ e ∈ certRowsW_17_25_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 433), (17, 9, 1, 433), (17, 9, 2, 433), (17, 9, 3, 433), (17, 9, 4, 433),
   (17, 9, 5, 433), (17, 9, 6, 433), (17, 9, 7, 433), (17, 9, 8, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c6_pass :
    ∀ e ∈ certRowsW_17_25_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 378), (17, 10, 1, 378), (17, 10, 2, 378), (17, 10, 3, 378), (17, 10, 4, 378),
   (17, 10, 5, 378), (17, 10, 6, 378), (17, 10, 7, 378), (17, 10, 8, 378), (17, 10, 9, 305)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c7_pass :
    ∀ e ∈ certRowsW_17_25_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 318), (17, 11, 1, 318), (17, 11, 2, 318), (17, 11, 3, 318), (17, 11, 4, 318),
   (17, 11, 5, 318), (17, 11, 6, 318), (17, 11, 7, 318), (17, 11, 8, 318), (17, 11, 9, 318),
   (17, 11, 10, 250)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c8_pass :
    ∀ e ∈ certRowsW_17_25_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 254), (17, 12, 1, 254), (17, 12, 2, 254), (17, 12, 3, 254), (17, 12, 4, 254),
   (17, 12, 5, 254), (17, 12, 6, 254), (17, 12, 7, 254), (17, 12, 8, 254), (17, 12, 9, 254),
   (17, 12, 10, 254), (17, 12, 11, 190)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c9_pass :
    ∀ e ∈ certRowsW_17_25_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 190), (17, 13, 1, 190), (17, 13, 2, 190), (17, 13, 3, 190), (17, 13, 4, 190),
   (17, 13, 5, 190), (17, 13, 6, 190), (17, 13, 7, 190), (17, 13, 8, 190), (17, 13, 9, 190),
   (17, 13, 10, 190), (17, 13, 11, 190)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c10_pass :
    ∀ e ∈ certRowsW_17_25_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 126)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c11_pass :
    ∀ e ∈ certRowsW_17_25_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 126), (17, 14, 1, 126), (17, 14, 2, 126), (17, 14, 3, 126), (17, 14, 4, 126),
   (17, 14, 5, 126), (17, 14, 6, 126), (17, 14, 7, 126), (17, 14, 8, 126), (17, 14, 9, 126),
   (17, 14, 10, 126), (17, 14, 11, 126)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c12_pass :
    ∀ e ∈ certRowsW_17_25_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 104), (17, 14, 13, 62)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c13_pass :
    ∀ e ∈ certRowsW_17_25_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c13 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 32), (17, 15, 13, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c14_pass :
    ∀ e ∈ certRowsW_17_25_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c14 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 558), (17, 3, 1, 558)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c0_pass :
    ∀ e ∈ certRowsW_17_13_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 575), (17, 4, 1, 575), (17, 4, 2, 575), (17, 4, 3, 430)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c1_pass :
    ∀ e ∈ certRowsW_17_13_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 572), (17, 5, 1, 572), (17, 5, 2, 572), (17, 5, 3, 572), (17, 5, 4, 447)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c2_pass :
    ∀ e ∈ certRowsW_17_13_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 553), (17, 6, 1, 553), (17, 6, 2, 553), (17, 6, 3, 553), (17, 6, 4, 553),
   (17, 6, 5, 444)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c3_pass :
    ∀ e ∈ certRowsW_17_13_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 522), (17, 7, 1, 522), (17, 7, 2, 522), (17, 7, 3, 522), (17, 7, 4, 522),
   (17, 7, 5, 522), (17, 7, 6, 425)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c4_pass :
    ∀ e ∈ certRowsW_17_13_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 481), (17, 8, 1, 481), (17, 8, 2, 481), (17, 8, 3, 481), (17, 8, 4, 481),
   (17, 8, 5, 481), (17, 8, 6, 481), (17, 8, 7, 394)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c5_pass :
    ∀ e ∈ certRowsW_17_13_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 432), (17, 9, 1, 432), (17, 9, 2, 432), (17, 9, 3, 432), (17, 9, 4, 432),
   (17, 9, 5, 432), (17, 9, 6, 432), (17, 9, 7, 432), (17, 9, 8, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c6_pass :
    ∀ e ∈ certRowsW_17_13_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 376), (17, 10, 1, 376), (17, 10, 2, 376), (17, 10, 3, 376), (17, 10, 4, 376),
   (17, 10, 5, 376), (17, 10, 6, 376), (17, 10, 7, 376), (17, 10, 8, 376), (17, 10, 9, 304)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c7_pass :
    ∀ e ∈ certRowsW_17_13_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 316), (17, 11, 1, 316), (17, 11, 2, 316), (17, 11, 3, 316), (17, 11, 4, 316),
   (17, 11, 5, 316), (17, 11, 6, 316), (17, 11, 7, 316), (17, 11, 8, 316), (17, 11, 9, 316),
   (17, 11, 10, 248)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c8_pass :
    ∀ e ∈ certRowsW_17_13_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 253), (17, 12, 1, 253), (17, 12, 2, 253), (17, 12, 3, 253), (17, 12, 4, 253),
   (17, 12, 5, 253), (17, 12, 6, 253), (17, 12, 7, 253), (17, 12, 8, 253), (17, 12, 9, 253),
   (17, 12, 10, 253), (17, 12, 11, 188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c9_pass :
    ∀ e ∈ certRowsW_17_13_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 189), (17, 13, 1, 189), (17, 13, 2, 189), (17, 13, 3, 189), (17, 13, 4, 189),
   (17, 13, 5, 189), (17, 13, 6, 189), (17, 13, 7, 189), (17, 13, 8, 189), (17, 13, 9, 189),
   (17, 13, 10, 189), (17, 13, 11, 189)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c10_pass :
    ∀ e ∈ certRowsW_17_13_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 125)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c11_pass :
    ∀ e ∈ certRowsW_17_13_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 125), (17, 14, 1, 125), (17, 14, 2, 125), (17, 14, 3, 125), (17, 14, 4, 125),
   (17, 14, 5, 125), (17, 14, 6, 125), (17, 14, 7, 125), (17, 14, 8, 125), (17, 14, 9, 125),
   (17, 14, 10, 125), (17, 14, 11, 125)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c12_pass :
    ∀ e ∈ certRowsW_17_13_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 103), (17, 14, 13, 61)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c13_pass :
    ∀ e ∈ certRowsW_17_13_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c13 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 31), (17, 15, 13, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c14_pass :
    ∀ e ∈ certRowsW_17_13_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c14 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 557), (17, 3, 1, 557)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c0_pass :
    ∀ e ∈ certRowsW_17_27_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 574), (17, 4, 1, 574), (17, 4, 2, 574), (17, 4, 3, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c1_pass :
    ∀ e ∈ certRowsW_17_27_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 570), (17, 5, 1, 570), (17, 5, 2, 570), (17, 5, 3, 570), (17, 5, 4, 446)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c2_pass :
    ∀ e ∈ certRowsW_17_27_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 552), (17, 6, 1, 552), (17, 6, 2, 552), (17, 6, 3, 552), (17, 6, 4, 552),
   (17, 6, 5, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c3_pass :
    ∀ e ∈ certRowsW_17_27_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 520), (17, 7, 1, 520), (17, 7, 2, 520), (17, 7, 3, 520), (17, 7, 4, 520),
   (17, 7, 5, 520), (17, 7, 6, 424)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c4_pass :
    ∀ e ∈ certRowsW_17_27_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 479), (17, 8, 1, 479), (17, 8, 2, 479), (17, 8, 3, 479), (17, 8, 4, 479),
   (17, 8, 5, 479), (17, 8, 6, 479), (17, 8, 7, 392)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c5_pass :
    ∀ e ∈ certRowsW_17_27_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 430), (17, 9, 1, 430), (17, 9, 2, 430), (17, 9, 3, 430), (17, 9, 4, 430),
   (17, 9, 5, 430), (17, 9, 6, 430), (17, 9, 7, 430), (17, 9, 8, 351)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c6_pass :
    ∀ e ∈ certRowsW_17_27_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 375), (17, 10, 1, 375), (17, 10, 2, 375), (17, 10, 3, 375), (17, 10, 4, 375),
   (17, 10, 5, 375), (17, 10, 6, 375), (17, 10, 7, 375), (17, 10, 8, 375), (17, 10, 9, 302)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c7_pass :
    ∀ e ∈ certRowsW_17_27_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 315), (17, 11, 1, 315), (17, 11, 2, 315), (17, 11, 3, 315), (17, 11, 4, 315),
   (17, 11, 5, 315), (17, 11, 6, 315), (17, 11, 7, 315), (17, 11, 8, 315), (17, 11, 9, 315),
   (17, 11, 10, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c8_pass :
    ∀ e ∈ certRowsW_17_27_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 252), (17, 12, 1, 252), (17, 12, 2, 252), (17, 12, 3, 252), (17, 12, 4, 252),
   (17, 12, 5, 252), (17, 12, 6, 252), (17, 12, 7, 252), (17, 12, 8, 252), (17, 12, 9, 252),
   (17, 12, 10, 252), (17, 12, 11, 187)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c9_pass :
    ∀ e ∈ certRowsW_17_27_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 187), (17, 13, 1, 187), (17, 13, 2, 187), (17, 13, 3, 187), (17, 13, 4, 187),
   (17, 13, 5, 187), (17, 13, 6, 187), (17, 13, 7, 187), (17, 13, 8, 187), (17, 13, 9, 187),
   (17, 13, 10, 187), (17, 13, 11, 187)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c10_pass :
    ∀ e ∈ certRowsW_17_27_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 124)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c11_pass :
    ∀ e ∈ certRowsW_17_27_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 124), (17, 14, 1, 124), (17, 14, 2, 124), (17, 14, 3, 124), (17, 14, 4, 124),
   (17, 14, 5, 124), (17, 14, 6, 124), (17, 14, 7, 124), (17, 14, 8, 124), (17, 14, 9, 124),
   (17, 14, 10, 124), (17, 14, 11, 124)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c12_pass :
    ∀ e ∈ certRowsW_17_27_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 102), (17, 14, 13, 59)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c13_pass :
    ∀ e ∈ certRowsW_17_27_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 37), (17, 15, 12, 30), (17, 15, 13, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c14_pass :
    ∀ e ∈ certRowsW_17_27_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 556), (17, 3, 1, 556)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c0_pass :
    ∀ e ∈ certRowsW_17_7_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 572), (17, 4, 1, 572), (17, 4, 2, 572), (17, 4, 3, 428)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c1_pass :
    ∀ e ∈ certRowsW_17_7_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 569), (17, 5, 1, 569), (17, 5, 2, 569), (17, 5, 3, 569), (17, 5, 4, 444)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c2_pass :
    ∀ e ∈ certRowsW_17_7_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 550), (17, 6, 1, 550), (17, 6, 2, 550), (17, 6, 3, 550), (17, 6, 4, 550),
   (17, 6, 5, 441)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c3_pass :
    ∀ e ∈ certRowsW_17_7_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 519), (17, 7, 1, 519), (17, 7, 2, 519), (17, 7, 3, 519), (17, 7, 4, 519),
   (17, 7, 5, 519), (17, 7, 6, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c4_pass :
    ∀ e ∈ certRowsW_17_7_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 478), (17, 8, 1, 478), (17, 8, 2, 478), (17, 8, 3, 478), (17, 8, 4, 478),
   (17, 8, 5, 478), (17, 8, 6, 478), (17, 8, 7, 391)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c5_pass :
    ∀ e ∈ certRowsW_17_7_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 429), (17, 9, 1, 429), (17, 9, 2, 429), (17, 9, 3, 429), (17, 9, 4, 429),
   (17, 9, 5, 429), (17, 9, 6, 429), (17, 9, 7, 429), (17, 9, 8, 350)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c6_pass :
    ∀ e ∈ certRowsW_17_7_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 373), (17, 10, 1, 373), (17, 10, 2, 373), (17, 10, 3, 373), (17, 10, 4, 373),
   (17, 10, 5, 373), (17, 10, 6, 373), (17, 10, 7, 373), (17, 10, 8, 373), (17, 10, 9, 301)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c7_pass :
    ∀ e ∈ certRowsW_17_7_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 314), (17, 11, 1, 314), (17, 11, 2, 314), (17, 11, 3, 314), (17, 11, 4, 314),
   (17, 11, 5, 314), (17, 11, 6, 314), (17, 11, 7, 314), (17, 11, 8, 314), (17, 11, 9, 314),
   (17, 11, 10, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c8_pass :
    ∀ e ∈ certRowsW_17_7_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 251), (17, 12, 1, 251), (17, 12, 2, 251), (17, 12, 3, 251), (17, 12, 4, 251),
   (17, 12, 5, 251), (17, 12, 6, 251), (17, 12, 7, 251), (17, 12, 8, 251), (17, 12, 9, 251),
   (17, 12, 10, 251), (17, 12, 11, 186)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c9_pass :
    ∀ e ∈ certRowsW_17_7_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 186), (17, 13, 1, 186), (17, 13, 2, 186), (17, 13, 3, 186), (17, 13, 4, 186),
   (17, 13, 5, 186), (17, 13, 6, 186), (17, 13, 7, 186), (17, 13, 8, 186), (17, 13, 9, 186),
   (17, 13, 10, 186), (17, 13, 11, 186)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c10_pass :
    ∀ e ∈ certRowsW_17_7_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 123)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c11_pass :
    ∀ e ∈ certRowsW_17_7_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 123), (17, 14, 1, 123), (17, 14, 2, 123), (17, 14, 3, 123), (17, 14, 4, 123),
   (17, 14, 5, 123), (17, 14, 6, 123), (17, 14, 7, 123), (17, 14, 8, 123), (17, 14, 9, 123),
   (17, 14, 10, 123), (17, 14, 11, 123)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c12_pass :
    ∀ e ∈ certRowsW_17_7_4_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 101), (17, 14, 13, 58)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c13_pass :
    ∀ e ∈ certRowsW_17_7_4_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 13, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c14_pass :
    ∀ e ∈ certRowsW_17_7_4_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_29_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 554), (17, 3, 1, 554)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c0_pass :
    ∀ e ∈ certRowsW_17_29_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 571), (17, 4, 1, 571), (17, 4, 2, 571), (17, 4, 3, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c1_pass :
    ∀ e ∈ certRowsW_17_29_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 568), (17, 5, 1, 568), (17, 5, 2, 568), (17, 5, 3, 568), (17, 5, 4, 443)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c2_pass :
    ∀ e ∈ certRowsW_17_29_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 549), (17, 6, 1, 549), (17, 6, 2, 549), (17, 6, 3, 549), (17, 6, 4, 549),
   (17, 6, 5, 440)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c3_pass :
    ∀ e ∈ certRowsW_17_29_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 517), (17, 7, 1, 517), (17, 7, 2, 517), (17, 7, 3, 517), (17, 7, 4, 517),
   (17, 7, 5, 517), (17, 7, 6, 421)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c4_pass :
    ∀ e ∈ certRowsW_17_29_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 476), (17, 8, 1, 476), (17, 8, 2, 476), (17, 8, 3, 476), (17, 8, 4, 476),
   (17, 8, 5, 476), (17, 8, 6, 476), (17, 8, 7, 389)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c5_pass :
    ∀ e ∈ certRowsW_17_29_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 427), (17, 9, 1, 427), (17, 9, 2, 427), (17, 9, 3, 427), (17, 9, 4, 427),
   (17, 9, 5, 427), (17, 9, 6, 427), (17, 9, 7, 427), (17, 9, 8, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c6_pass :
    ∀ e ∈ certRowsW_17_29_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 372), (17, 10, 1, 372), (17, 10, 2, 372), (17, 10, 3, 372), (17, 10, 4, 372),
   (17, 10, 5, 372), (17, 10, 6, 372), (17, 10, 7, 372), (17, 10, 8, 372), (17, 10, 9, 299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c7_pass :
    ∀ e ∈ certRowsW_17_29_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 312), (17, 11, 1, 312), (17, 11, 2, 312), (17, 11, 3, 312), (17, 11, 4, 312),
   (17, 11, 5, 312), (17, 11, 6, 312), (17, 11, 7, 312), (17, 11, 8, 312), (17, 11, 9, 312),
   (17, 11, 10, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c8_pass :
    ∀ e ∈ certRowsW_17_29_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 249), (17, 12, 1, 249), (17, 12, 2, 249), (17, 12, 3, 249), (17, 12, 4, 249),
   (17, 12, 5, 249), (17, 12, 6, 249), (17, 12, 7, 249), (17, 12, 8, 249), (17, 12, 9, 249),
   (17, 12, 10, 249), (17, 12, 11, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c9_pass :
    ∀ e ∈ certRowsW_17_29_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 185), (17, 13, 1, 185), (17, 13, 2, 185), (17, 13, 3, 185), (17, 13, 4, 185),
   (17, 13, 5, 185), (17, 13, 6, 185), (17, 13, 7, 185), (17, 13, 8, 185), (17, 13, 9, 185),
   (17, 13, 10, 185), (17, 13, 11, 185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c10_pass :
    ∀ e ∈ certRowsW_17_29_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 121)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c11_pass :
    ∀ e ∈ certRowsW_17_29_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 122), (17, 14, 1, 122), (17, 14, 2, 122), (17, 14, 3, 122), (17, 14, 4, 122),
   (17, 14, 5, 122), (17, 14, 6, 122), (17, 14, 7, 122), (17, 14, 8, 122), (17, 14, 9, 122),
   (17, 14, 10, 122), (17, 14, 11, 122)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c12_pass :
    ∀ e ∈ certRowsW_17_29_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 100), (17, 14, 13, 57)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c13_pass :
    ∀ e ∈ certRowsW_17_29_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 36), (17, 15, 12, 29), (17, 15, 13, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c14_pass :
    ∀ e ∈ certRowsW_17_29_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 553), (17, 3, 1, 553)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c0_pass :
    ∀ e ∈ certRowsW_17_15_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 569), (17, 4, 1, 569), (17, 4, 2, 569), (17, 4, 3, 425)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c1_pass :
    ∀ e ∈ certRowsW_17_15_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 566), (17, 5, 1, 566), (17, 5, 2, 566), (17, 5, 3, 566), (17, 5, 4, 441)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c2_pass :
    ∀ e ∈ certRowsW_17_15_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 547), (17, 6, 1, 547), (17, 6, 2, 547), (17, 6, 3, 547), (17, 6, 4, 547),
   (17, 6, 5, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c3_pass :
    ∀ e ∈ certRowsW_17_15_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 516), (17, 7, 1, 516), (17, 7, 2, 516), (17, 7, 3, 516), (17, 7, 4, 516),
   (17, 7, 5, 516), (17, 7, 6, 419)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c4_pass :
    ∀ e ∈ certRowsW_17_15_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 475), (17, 8, 1, 475), (17, 8, 2, 475), (17, 8, 3, 475), (17, 8, 4, 475),
   (17, 8, 5, 475), (17, 8, 6, 475), (17, 8, 7, 388)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c5_pass :
    ∀ e ∈ certRowsW_17_15_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 426), (17, 9, 1, 426), (17, 9, 2, 426), (17, 9, 3, 426), (17, 9, 4, 426),
   (17, 9, 5, 426), (17, 9, 6, 426), (17, 9, 7, 426), (17, 9, 8, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c6_pass :
    ∀ e ∈ certRowsW_17_15_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 371), (17, 10, 1, 371), (17, 10, 2, 371), (17, 10, 3, 371), (17, 10, 4, 371),
   (17, 10, 5, 371), (17, 10, 6, 371), (17, 10, 7, 371), (17, 10, 8, 371), (17, 10, 9, 298)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c7_pass :
    ∀ e ∈ certRowsW_17_15_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 311), (17, 11, 1, 311), (17, 11, 2, 311), (17, 11, 3, 311), (17, 11, 4, 311),
   (17, 11, 5, 311), (17, 11, 6, 311), (17, 11, 7, 311), (17, 11, 8, 311), (17, 11, 9, 311),
   (17, 11, 10, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c8_pass :
    ∀ e ∈ certRowsW_17_15_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 248), (17, 12, 1, 248), (17, 12, 2, 248), (17, 12, 3, 248), (17, 12, 4, 248),
   (17, 12, 5, 248), (17, 12, 6, 248), (17, 12, 7, 248), (17, 12, 8, 248), (17, 12, 9, 248),
   (17, 12, 10, 248), (17, 12, 11, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c9_pass :
    ∀ e ∈ certRowsW_17_15_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 184), (17, 13, 1, 184), (17, 13, 2, 184), (17, 13, 3, 184), (17, 13, 4, 184),
   (17, 13, 5, 184), (17, 13, 6, 184), (17, 13, 7, 184), (17, 13, 8, 184), (17, 13, 9, 184),
   (17, 13, 10, 184), (17, 13, 11, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c10_pass :
    ∀ e ∈ certRowsW_17_15_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c11_pass :
    ∀ e ∈ certRowsW_17_15_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 99), (17, 14, 13, 56)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c12_pass :
    ∀ e ∈ certRowsW_17_15_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 35), (17, 15, 12, 28), (17, 15, 13, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c13_pass :
    ∀ e ∈ certRowsW_17_15_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c13 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_31_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 552), (17, 3, 1, 552)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c0_pass :
    ∀ e ∈ certRowsW_17_31_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 568), (17, 4, 1, 568), (17, 4, 2, 568), (17, 4, 3, 424)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c1_pass :
    ∀ e ∈ certRowsW_17_31_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 565), (17, 5, 1, 565), (17, 5, 2, 565), (17, 5, 3, 565), (17, 5, 4, 440)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c2_pass :
    ∀ e ∈ certRowsW_17_31_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 546), (17, 6, 1, 546), (17, 6, 2, 546), (17, 6, 3, 546), (17, 6, 4, 546),
   (17, 6, 5, 437)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c3_pass :
    ∀ e ∈ certRowsW_17_31_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 515), (17, 7, 1, 515), (17, 7, 2, 515), (17, 7, 3, 515), (17, 7, 4, 515),
   (17, 7, 5, 515), (17, 7, 6, 418)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c4_pass :
    ∀ e ∈ certRowsW_17_31_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 473), (17, 8, 1, 473), (17, 8, 2, 473), (17, 8, 3, 473), (17, 8, 4, 473),
   (17, 8, 5, 473), (17, 8, 6, 473), (17, 8, 7, 387)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c5_pass :
    ∀ e ∈ certRowsW_17_31_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 424), (17, 9, 1, 424), (17, 9, 2, 424), (17, 9, 3, 424), (17, 9, 4, 424),
   (17, 9, 5, 424), (17, 9, 6, 424), (17, 9, 7, 424), (17, 9, 8, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c6_pass :
    ∀ e ∈ certRowsW_17_31_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 369), (17, 10, 1, 369), (17, 10, 2, 369), (17, 10, 3, 369), (17, 10, 4, 369),
   (17, 10, 5, 369), (17, 10, 6, 369), (17, 10, 7, 369), (17, 10, 8, 369), (17, 10, 9, 296)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c7_pass :
    ∀ e ∈ certRowsW_17_31_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 310), (17, 11, 1, 310), (17, 11, 2, 310), (17, 11, 3, 310), (17, 11, 4, 310),
   (17, 11, 5, 310), (17, 11, 6, 310), (17, 11, 7, 310), (17, 11, 8, 310), (17, 11, 9, 310),
   (17, 11, 10, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c8_pass :
    ∀ e ∈ certRowsW_17_31_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 247), (17, 12, 1, 247), (17, 12, 2, 247), (17, 12, 3, 247), (17, 12, 4, 247),
   (17, 12, 5, 247), (17, 12, 6, 247), (17, 12, 7, 247), (17, 12, 8, 247), (17, 12, 9, 247),
   (17, 12, 10, 247), (17, 12, 11, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c9_pass :
    ∀ e ∈ certRowsW_17_31_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 183), (17, 13, 1, 183), (17, 13, 2, 183), (17, 13, 3, 183), (17, 13, 4, 183),
   (17, 13, 5, 183), (17, 13, 6, 183), (17, 13, 7, 183), (17, 13, 8, 183), (17, 13, 9, 183),
   (17, 13, 10, 183), (17, 13, 11, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c10_pass :
    ∀ e ∈ certRowsW_17_31_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c11_pass :
    ∀ e ∈ certRowsW_17_31_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 121), (17, 14, 1, 121), (17, 14, 2, 121), (17, 14, 3, 121), (17, 14, 4, 121),
   (17, 14, 5, 121), (17, 14, 6, 121), (17, 14, 7, 121), (17, 14, 8, 121), (17, 14, 9, 121),
   (17, 14, 10, 121), (17, 14, 11, 121)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c12_pass :
    ∀ e ∈ certRowsW_17_31_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 13, 55)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c13_pass :
    ∀ e ∈ certRowsW_17_31_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c14_pass :
    ∀ e ∈ certRowsW_17_31_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 551), (17, 3, 1, 551)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c0_pass :
    ∀ e ∈ certRowsW_17_2_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 567), (17, 4, 1, 567), (17, 4, 2, 567), (17, 4, 3, 423)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c1_pass :
    ∀ e ∈ certRowsW_17_2_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 563), (17, 5, 1, 563), (17, 5, 2, 563), (17, 5, 3, 563), (17, 5, 4, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c2_pass :
    ∀ e ∈ certRowsW_17_2_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 544), (17, 6, 1, 544), (17, 6, 2, 544), (17, 6, 3, 544), (17, 6, 4, 544),
   (17, 6, 5, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c3_pass :
    ∀ e ∈ certRowsW_17_2_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c3 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 513), (17, 7, 1, 513), (17, 7, 2, 513), (17, 7, 3, 513), (17, 7, 4, 513),
   (17, 7, 5, 513), (17, 7, 6, 416)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c4_pass :
    ∀ e ∈ certRowsW_17_2_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c4 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 472), (17, 8, 1, 472), (17, 8, 2, 472), (17, 8, 3, 472), (17, 8, 4, 472),
   (17, 8, 5, 472), (17, 8, 6, 472), (17, 8, 7, 385)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c5_pass :
    ∀ e ∈ certRowsW_17_2_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c5 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 423), (17, 9, 1, 423), (17, 9, 2, 423), (17, 9, 3, 423), (17, 9, 4, 423),
   (17, 9, 5, 423), (17, 9, 6, 423), (17, 9, 7, 423), (17, 9, 8, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c6_pass :
    ∀ e ∈ certRowsW_17_2_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c6 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 368), (17, 10, 1, 368), (17, 10, 2, 368), (17, 10, 3, 368), (17, 10, 4, 368),
   (17, 10, 5, 368), (17, 10, 6, 368), (17, 10, 7, 368), (17, 10, 8, 368), (17, 10, 9, 295)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c7_pass :
    ∀ e ∈ certRowsW_17_2_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c7 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 309), (17, 11, 1, 309), (17, 11, 2, 309), (17, 11, 3, 309), (17, 11, 4, 309),
   (17, 11, 5, 309), (17, 11, 6, 309), (17, 11, 7, 309), (17, 11, 8, 309), (17, 11, 9, 309),
   (17, 11, 10, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c8_pass :
    ∀ e ∈ certRowsW_17_2_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c8 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 246), (17, 12, 1, 246), (17, 12, 2, 246), (17, 12, 3, 246), (17, 12, 4, 246),
   (17, 12, 5, 246), (17, 12, 6, 246), (17, 12, 7, 246), (17, 12, 8, 246), (17, 12, 9, 246),
   (17, 12, 10, 246), (17, 12, 11, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c9_pass :
    ∀ e ∈ certRowsW_17_2_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c9 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 182), (17, 13, 1, 182), (17, 13, 2, 182), (17, 13, 3, 182), (17, 13, 4, 182),
   (17, 13, 5, 182), (17, 13, 6, 182), (17, 13, 7, 182), (17, 13, 8, 182), (17, 13, 9, 182),
   (17, 13, 10, 182), (17, 13, 11, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c10_pass :
    ∀ e ∈ certRowsW_17_2_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c10 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c11_pass :
    ∀ e ∈ certRowsW_17_2_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c11 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 120), (17, 14, 1, 120), (17, 14, 2, 120), (17, 14, 3, 120), (17, 14, 4, 120),
   (17, 14, 5, 120), (17, 14, 6, 120), (17, 14, 7, 120), (17, 14, 8, 120), (17, 14, 9, 120),
   (17, 14, 10, 120), (17, 14, 11, 120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c12_pass :
    ∀ e ∈ certRowsW_17_2_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c12 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 98), (17, 14, 13, 54)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c13_pass :
    ∀ e ∈ certRowsW_17_2_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c13 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 34), (17, 15, 13, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c14_pass :
    ∀ e ∈ certRowsW_17_2_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c14 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_33_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 550), (17, 3, 1, 550)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c0_pass :
    ∀ e ∈ certRowsW_17_33_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 566), (17, 4, 1, 566), (17, 4, 2, 566), (17, 4, 3, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c1_pass :
    ∀ e ∈ certRowsW_17_33_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 562), (17, 5, 1, 562), (17, 5, 2, 562), (17, 5, 3, 562), (17, 5, 4, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c2_pass :
    ∀ e ∈ certRowsW_17_33_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 543), (17, 6, 1, 543), (17, 6, 2, 543), (17, 6, 3, 543), (17, 6, 4, 543),
   (17, 6, 5, 434)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c3_pass :
    ∀ e ∈ certRowsW_17_33_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 512), (17, 7, 1, 512), (17, 7, 2, 512), (17, 7, 3, 512), (17, 7, 4, 512),
   (17, 7, 5, 512), (17, 7, 6, 415)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c4_pass :
    ∀ e ∈ certRowsW_17_33_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 471), (17, 8, 1, 471), (17, 8, 2, 471), (17, 8, 3, 471), (17, 8, 4, 471),
   (17, 8, 5, 471), (17, 8, 6, 471), (17, 8, 7, 384)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c5_pass :
    ∀ e ∈ certRowsW_17_33_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 422), (17, 9, 1, 422), (17, 9, 2, 422), (17, 9, 3, 422), (17, 9, 4, 422),
   (17, 9, 5, 422), (17, 9, 6, 422), (17, 9, 7, 422), (17, 9, 8, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c6_pass :
    ∀ e ∈ certRowsW_17_33_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 367), (17, 10, 1, 367), (17, 10, 2, 367), (17, 10, 3, 367), (17, 10, 4, 367),
   (17, 10, 5, 367), (17, 10, 6, 367), (17, 10, 7, 367), (17, 10, 8, 367), (17, 10, 9, 294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c7_pass :
    ∀ e ∈ certRowsW_17_33_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 307), (17, 11, 1, 307), (17, 11, 2, 307), (17, 11, 3, 307), (17, 11, 4, 307),
   (17, 11, 5, 307), (17, 11, 6, 307), (17, 11, 7, 307), (17, 11, 8, 307), (17, 11, 9, 307),
   (17, 11, 10, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c8_pass :
    ∀ e ∈ certRowsW_17_33_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 245), (17, 12, 1, 245), (17, 12, 2, 245), (17, 12, 3, 245), (17, 12, 4, 245),
   (17, 12, 5, 245), (17, 12, 6, 245), (17, 12, 7, 245), (17, 12, 8, 245), (17, 12, 9, 245),
   (17, 12, 10, 245), (17, 12, 11, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c9_pass :
    ∀ e ∈ certRowsW_17_33_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 181), (17, 13, 1, 181), (17, 13, 2, 181), (17, 13, 3, 181), (17, 13, 4, 181),
   (17, 13, 5, 181), (17, 13, 6, 181), (17, 13, 7, 181), (17, 13, 8, 181), (17, 13, 9, 181),
   (17, 13, 10, 181), (17, 13, 11, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c10_pass :
    ∀ e ∈ certRowsW_17_33_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c11_pass :
    ∀ e ∈ certRowsW_17_33_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 119), (17, 14, 1, 119), (17, 14, 2, 119), (17, 14, 3, 119), (17, 14, 4, 119),
   (17, 14, 5, 119), (17, 14, 6, 119), (17, 14, 7, 119), (17, 14, 8, 119), (17, 14, 9, 119),
   (17, 14, 10, 119), (17, 14, 11, 119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c12_pass :
    ∀ e ∈ certRowsW_17_33_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 97), (17, 14, 13, 53)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c13_pass :
    ∀ e ∈ certRowsW_17_33_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 33), (17, 15, 12, 26), (17, 15, 13, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c14_pass :
    ∀ e ∈ certRowsW_17_33_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 549), (17, 3, 1, 549)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c0_pass :
    ∀ e ∈ certRowsW_17_17_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 564), (17, 4, 1, 564), (17, 4, 2, 564), (17, 4, 3, 421)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c1_pass :
    ∀ e ∈ certRowsW_17_17_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 561), (17, 5, 1, 561), (17, 5, 2, 561), (17, 5, 3, 561), (17, 5, 4, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c2_pass :
    ∀ e ∈ certRowsW_17_17_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 542), (17, 6, 1, 542), (17, 6, 2, 542), (17, 6, 3, 542), (17, 6, 4, 542),
   (17, 6, 5, 433)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c3_pass :
    ∀ e ∈ certRowsW_17_17_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 511), (17, 7, 1, 511), (17, 7, 2, 511), (17, 7, 3, 511), (17, 7, 4, 511),
   (17, 7, 5, 511), (17, 7, 6, 414)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c4_pass :
    ∀ e ∈ certRowsW_17_17_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 469), (17, 8, 1, 469), (17, 8, 2, 469), (17, 8, 3, 469), (17, 8, 4, 469),
   (17, 8, 5, 469), (17, 8, 6, 469), (17, 8, 7, 383)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c5_pass :
    ∀ e ∈ certRowsW_17_17_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 421), (17, 9, 1, 421), (17, 9, 2, 421), (17, 9, 3, 421), (17, 9, 4, 421),
   (17, 9, 5, 421), (17, 9, 6, 421), (17, 9, 7, 421), (17, 9, 8, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c6_pass :
    ∀ e ∈ certRowsW_17_17_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 366), (17, 10, 1, 366), (17, 10, 2, 366), (17, 10, 3, 366), (17, 10, 4, 366),
   (17, 10, 5, 366), (17, 10, 6, 366), (17, 10, 7, 366), (17, 10, 8, 366), (17, 10, 9, 293)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c7_pass :
    ∀ e ∈ certRowsW_17_17_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 306), (17, 11, 1, 306), (17, 11, 2, 306), (17, 11, 3, 306), (17, 11, 4, 306),
   (17, 11, 5, 306), (17, 11, 6, 306), (17, 11, 7, 306), (17, 11, 8, 306), (17, 11, 9, 306),
   (17, 11, 10, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c8_pass :
    ∀ e ∈ certRowsW_17_17_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 244), (17, 12, 1, 244), (17, 12, 2, 244), (17, 12, 3, 244), (17, 12, 4, 244),
   (17, 12, 5, 244), (17, 12, 6, 244), (17, 12, 7, 244), (17, 12, 8, 244), (17, 12, 9, 244),
   (17, 12, 10, 244), (17, 12, 11, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c9_pass :
    ∀ e ∈ certRowsW_17_17_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c10_pass :
    ∀ e ∈ certRowsW_17_17_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c11_pass :
    ∀ e ∈ certRowsW_17_17_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c12_pass :
    ∀ e ∈ certRowsW_17_17_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_35_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 548), (17, 3, 1, 548)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c0_pass :
    ∀ e ∈ certRowsW_17_35_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c0 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 563), (17, 4, 1, 563), (17, 4, 2, 563), (17, 4, 3, 420)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c1_pass :
    ∀ e ∈ certRowsW_17_35_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c1 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 559), (17, 5, 1, 559), (17, 5, 2, 559), (17, 5, 3, 559), (17, 5, 4, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c2_pass :
    ∀ e ∈ certRowsW_17_35_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c2 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 540), (17, 6, 1, 540), (17, 6, 2, 540), (17, 6, 3, 540), (17, 6, 4, 540),
   (17, 6, 5, 431)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c3_pass :
    ∀ e ∈ certRowsW_17_35_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c3 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 509), (17, 7, 1, 509), (17, 7, 2, 509), (17, 7, 3, 509), (17, 7, 4, 509),
   (17, 7, 5, 509), (17, 7, 6, 412)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c4_pass :
    ∀ e ∈ certRowsW_17_35_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c4 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 468), (17, 8, 1, 468), (17, 8, 2, 468), (17, 8, 3, 468), (17, 8, 4, 468),
   (17, 8, 5, 468), (17, 8, 6, 468), (17, 8, 7, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c5_pass :
    ∀ e ∈ certRowsW_17_35_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c5 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 419), (17, 9, 1, 419), (17, 9, 2, 419), (17, 9, 3, 419), (17, 9, 4, 419),
   (17, 9, 5, 419), (17, 9, 6, 419), (17, 9, 7, 419), (17, 9, 8, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c6_pass :
    ∀ e ∈ certRowsW_17_35_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c6 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 365), (17, 10, 1, 365), (17, 10, 2, 365), (17, 10, 3, 365), (17, 10, 4, 365),
   (17, 10, 5, 365), (17, 10, 6, 365), (17, 10, 7, 365), (17, 10, 8, 365), (17, 10, 9, 291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c7_pass :
    ∀ e ∈ certRowsW_17_35_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c7 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 305), (17, 11, 1, 305), (17, 11, 2, 305), (17, 11, 3, 305), (17, 11, 4, 305),
   (17, 11, 5, 305), (17, 11, 6, 305), (17, 11, 7, 305), (17, 11, 8, 305), (17, 11, 9, 305),
   (17, 11, 10, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c8_pass :
    ∀ e ∈ certRowsW_17_35_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c8 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 243), (17, 12, 1, 243), (17, 12, 2, 243), (17, 12, 3, 243), (17, 12, 4, 243),
   (17, 12, 5, 243), (17, 12, 6, 243), (17, 12, 7, 243), (17, 12, 8, 243), (17, 12, 9, 243),
   (17, 12, 10, 243), (17, 12, 11, 177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c9_pass :
    ∀ e ∈ certRowsW_17_35_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c9 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 180), (17, 13, 1, 180), (17, 13, 2, 180), (17, 13, 3, 180), (17, 13, 4, 180),
   (17, 13, 5, 180), (17, 13, 6, 180), (17, 13, 7, 180), (17, 13, 8, 180), (17, 13, 9, 180),
   (17, 13, 10, 180), (17, 13, 11, 180)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c10_pass :
    ∀ e ∈ certRowsW_17_35_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c10 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c11_pass :
    ∀ e ∈ certRowsW_17_35_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c11 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 118), (17, 14, 1, 118), (17, 14, 2, 118), (17, 14, 3, 118), (17, 14, 4, 118),
   (17, 14, 5, 118), (17, 14, 6, 118), (17, 14, 7, 118), (17, 14, 8, 118), (17, 14, 9, 118),
   (17, 14, 10, 118), (17, 14, 11, 118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c12_pass :
    ∀ e ∈ certRowsW_17_35_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c12 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 95), (17, 14, 13, 52)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c13_pass :
    ∀ e ∈ certRowsW_17_35_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c13 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 37), (17, 15, 11, 32), (17, 15, 13, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c14_pass :
    ∀ e ∈ certRowsW_17_35_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c14 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 562), (17, 4, 1, 562), (17, 4, 2, 562)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c0_pass :
    ∀ e ∈ certRowsW_17_9_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 558), (17, 5, 1, 558), (17, 5, 2, 558), (17, 5, 3, 558), (17, 5, 4, 434)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c1_pass :
    ∀ e ∈ certRowsW_17_9_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 539), (17, 6, 1, 539), (17, 6, 2, 539), (17, 6, 3, 539), (17, 6, 4, 539),
   (17, 6, 5, 430)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c2_pass :
    ∀ e ∈ certRowsW_17_9_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 508), (17, 7, 1, 508), (17, 7, 2, 508), (17, 7, 3, 508), (17, 7, 4, 508),
   (17, 7, 5, 508), (17, 7, 6, 411)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c3_pass :
    ∀ e ∈ certRowsW_17_9_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 467), (17, 8, 1, 467), (17, 8, 2, 467), (17, 8, 3, 467), (17, 8, 4, 467),
   (17, 8, 5, 467), (17, 8, 6, 467), (17, 8, 7, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c4_pass :
    ∀ e ∈ certRowsW_17_9_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 418), (17, 9, 1, 418), (17, 9, 2, 418), (17, 9, 3, 418), (17, 9, 4, 418),
   (17, 9, 5, 418), (17, 9, 6, 418), (17, 9, 7, 418), (17, 9, 8, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c5_pass :
    ∀ e ∈ certRowsW_17_9_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 363), (17, 10, 1, 363), (17, 10, 2, 363), (17, 10, 3, 363), (17, 10, 4, 363),
   (17, 10, 5, 363), (17, 10, 6, 363), (17, 10, 7, 363), (17, 10, 8, 363), (17, 10, 9, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c6_pass :
    ∀ e ∈ certRowsW_17_9_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 304), (17, 11, 1, 304), (17, 11, 2, 304), (17, 11, 3, 304), (17, 11, 4, 304),
   (17, 11, 5, 304), (17, 11, 6, 304), (17, 11, 7, 304), (17, 11, 8, 304), (17, 11, 9, 304),
   (17, 11, 10, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c7_pass :
    ∀ e ∈ certRowsW_17_9_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 242), (17, 12, 1, 242), (17, 12, 2, 242), (17, 12, 3, 242), (17, 12, 4, 242),
   (17, 12, 5, 242), (17, 12, 6, 242), (17, 12, 7, 242), (17, 12, 8, 242), (17, 12, 9, 242),
   (17, 12, 10, 242), (17, 12, 11, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c8_pass :
    ∀ e ∈ certRowsW_17_9_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 179), (17, 13, 1, 179), (17, 13, 2, 179), (17, 13, 3, 179), (17, 13, 4, 179),
   (17, 13, 5, 179), (17, 13, 6, 179), (17, 13, 7, 179), (17, 13, 8, 179), (17, 13, 9, 179),
   (17, 13, 10, 179), (17, 13, 11, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c9_pass :
    ∀ e ∈ certRowsW_17_9_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c10_pass :
    ∀ e ∈ certRowsW_17_9_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 117), (17, 14, 1, 117), (17, 14, 2, 117), (17, 14, 3, 117), (17, 14, 4, 117),
   (17, 14, 5, 117), (17, 14, 6, 117), (17, 14, 7, 117), (17, 14, 8, 117), (17, 14, 9, 117),
   (17, 14, 10, 117), (17, 14, 11, 117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c11_pass :
    ∀ e ∈ certRowsW_17_9_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 13, 51)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c12_pass :
    ∀ e ∈ certRowsW_17_9_4_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 36), (17, 15, 12, 24), (17, 15, 13, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c13_pass :
    ∀ e ∈ certRowsW_17_9_4_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 547), (17, 3, 1, 547)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c0_pass :
    ∀ e ∈ certRowsW_17_37_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 561), (17, 4, 1, 561), (17, 4, 2, 561), (17, 4, 3, 419)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c1_pass :
    ∀ e ∈ certRowsW_17_37_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 557), (17, 5, 1, 557), (17, 5, 2, 557), (17, 5, 3, 557), (17, 5, 4, 433)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c2_pass :
    ∀ e ∈ certRowsW_17_37_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 538), (17, 6, 1, 538), (17, 6, 2, 538), (17, 6, 3, 538), (17, 6, 4, 538),
   (17, 6, 5, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c3_pass :
    ∀ e ∈ certRowsW_17_37_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 507), (17, 7, 1, 507), (17, 7, 2, 507), (17, 7, 3, 507), (17, 7, 4, 507),
   (17, 7, 5, 507), (17, 7, 6, 410)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c4_pass :
    ∀ e ∈ certRowsW_17_37_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 466), (17, 8, 1, 466), (17, 8, 2, 466), (17, 8, 3, 466), (17, 8, 4, 466),
   (17, 8, 5, 466), (17, 8, 6, 466), (17, 8, 7, 379)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c5_pass :
    ∀ e ∈ certRowsW_17_37_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 417), (17, 9, 1, 417), (17, 9, 2, 417), (17, 9, 3, 417), (17, 9, 4, 417),
   (17, 9, 5, 417), (17, 9, 6, 417), (17, 9, 7, 417), (17, 9, 8, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c6_pass :
    ∀ e ∈ certRowsW_17_37_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 362), (17, 10, 1, 362), (17, 10, 2, 362), (17, 10, 3, 362), (17, 10, 4, 362),
   (17, 10, 5, 362), (17, 10, 6, 362), (17, 10, 7, 362), (17, 10, 8, 362), (17, 10, 9, 289)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c7_pass :
    ∀ e ∈ certRowsW_17_37_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 303), (17, 11, 1, 303), (17, 11, 2, 303), (17, 11, 3, 303), (17, 11, 4, 303),
   (17, 11, 5, 303), (17, 11, 6, 303), (17, 11, 7, 303), (17, 11, 8, 303), (17, 11, 9, 303),
   (17, 11, 10, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c8_pass :
    ∀ e ∈ certRowsW_17_37_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 241), (17, 12, 1, 241), (17, 12, 2, 241), (17, 12, 3, 241), (17, 12, 4, 241),
   (17, 12, 5, 241), (17, 12, 6, 241), (17, 12, 7, 241), (17, 12, 8, 241), (17, 12, 9, 241),
   (17, 12, 10, 241), (17, 12, 11, 175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c9_pass :
    ∀ e ∈ certRowsW_17_37_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 178), (17, 13, 1, 178), (17, 13, 2, 178), (17, 13, 3, 178), (17, 13, 4, 178),
   (17, 13, 5, 178), (17, 13, 6, 178), (17, 13, 7, 178), (17, 13, 8, 178), (17, 13, 9, 178),
   (17, 13, 10, 178), (17, 13, 11, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c10_pass :
    ∀ e ∈ certRowsW_17_37_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c11_pass :
    ∀ e ∈ certRowsW_17_37_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 94), (17, 14, 13, 50)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c12_pass :
    ∀ e ∈ certRowsW_17_37_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c13_pass :
    ∀ e ∈ certRowsW_17_37_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 559), (17, 4, 1, 559), (17, 4, 2, 559)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c0_pass :
    ∀ e ∈ certRowsW_17_19_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 556), (17, 5, 1, 556), (17, 5, 2, 556), (17, 5, 3, 556), (17, 5, 4, 431)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c1_pass :
    ∀ e ∈ certRowsW_17_19_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 537), (17, 6, 1, 537), (17, 6, 2, 537), (17, 6, 3, 537), (17, 6, 4, 537),
   (17, 6, 5, 428)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c2_pass :
    ∀ e ∈ certRowsW_17_19_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 506), (17, 7, 1, 506), (17, 7, 2, 506), (17, 7, 3, 506), (17, 7, 4, 506),
   (17, 7, 5, 506), (17, 7, 6, 409)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c3_pass :
    ∀ e ∈ certRowsW_17_19_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 465), (17, 8, 1, 465), (17, 8, 2, 465), (17, 8, 3, 465), (17, 8, 4, 465),
   (17, 8, 5, 465), (17, 8, 6, 465), (17, 8, 7, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c4_pass :
    ∀ e ∈ certRowsW_17_19_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 416), (17, 9, 1, 416), (17, 9, 2, 416), (17, 9, 3, 416), (17, 9, 4, 416),
   (17, 9, 5, 416), (17, 9, 6, 416), (17, 9, 7, 416), (17, 9, 8, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c5_pass :
    ∀ e ∈ certRowsW_17_19_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 361), (17, 10, 1, 361), (17, 10, 2, 361), (17, 10, 3, 361), (17, 10, 4, 361),
   (17, 10, 5, 361), (17, 10, 6, 361), (17, 10, 7, 361), (17, 10, 8, 361), (17, 10, 9, 288)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c6_pass :
    ∀ e ∈ certRowsW_17_19_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 302), (17, 11, 1, 302), (17, 11, 2, 302), (17, 11, 3, 302), (17, 11, 4, 302),
   (17, 11, 5, 302), (17, 11, 6, 302), (17, 11, 7, 302), (17, 11, 8, 302), (17, 11, 9, 302),
   (17, 11, 10, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c7_pass :
    ∀ e ∈ certRowsW_17_19_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 240), (17, 12, 1, 240), (17, 12, 2, 240), (17, 12, 3, 240), (17, 12, 4, 240),
   (17, 12, 5, 240), (17, 12, 6, 240), (17, 12, 7, 240), (17, 12, 8, 240), (17, 12, 9, 240),
   (17, 12, 10, 240), (17, 12, 11, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c8_pass :
    ∀ e ∈ certRowsW_17_19_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 177), (17, 13, 1, 177), (17, 13, 2, 177), (17, 13, 3, 177), (17, 13, 4, 177),
   (17, 13, 5, 177), (17, 13, 6, 177), (17, 13, 7, 177), (17, 13, 8, 177), (17, 13, 9, 177),
   (17, 13, 10, 177), (17, 13, 11, 177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c9_pass :
    ∀ e ∈ certRowsW_17_19_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c10_pass :
    ∀ e ∈ certRowsW_17_19_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 116), (17, 14, 1, 116), (17, 14, 2, 116), (17, 14, 3, 116), (17, 14, 4, 116),
   (17, 14, 5, 116), (17, 14, 6, 116), (17, 14, 7, 116), (17, 14, 8, 116), (17, 14, 9, 116),
   (17, 14, 10, 116), (17, 14, 11, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c11_pass :
    ∀ e ∈ certRowsW_17_19_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 93), (17, 14, 13, 49)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c12_pass :
    ∀ e ∈ certRowsW_17_19_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 35), (17, 15, 11, 30), (17, 15, 12, 23), (17, 15, 13, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c13_pass :
    ∀ e ∈ certRowsW_17_19_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_39_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 558), (17, 4, 1, 558), (17, 4, 2, 558)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c0_pass :
    ∀ e ∈ certRowsW_17_39_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 555), (17, 5, 1, 555), (17, 5, 2, 555), (17, 5, 3, 555), (17, 5, 4, 430)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c1_pass :
    ∀ e ∈ certRowsW_17_39_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 536), (17, 6, 1, 536), (17, 6, 2, 536), (17, 6, 3, 536), (17, 6, 4, 536),
   (17, 6, 5, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c2_pass :
    ∀ e ∈ certRowsW_17_39_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 504), (17, 7, 1, 504), (17, 7, 2, 504), (17, 7, 3, 504), (17, 7, 4, 504),
   (17, 7, 5, 504), (17, 7, 6, 408)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c3_pass :
    ∀ e ∈ certRowsW_17_39_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 463), (17, 8, 1, 463), (17, 8, 2, 463), (17, 8, 3, 463), (17, 8, 4, 463),
   (17, 8, 5, 463), (17, 8, 6, 463), (17, 8, 7, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c4_pass :
    ∀ e ∈ certRowsW_17_39_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 415), (17, 9, 1, 415), (17, 9, 2, 415), (17, 9, 3, 415), (17, 9, 4, 415),
   (17, 9, 5, 415), (17, 9, 6, 415), (17, 9, 7, 415), (17, 9, 8, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c5_pass :
    ∀ e ∈ certRowsW_17_39_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 360), (17, 10, 1, 360), (17, 10, 2, 360), (17, 10, 3, 360), (17, 10, 4, 360),
   (17, 10, 5, 360), (17, 10, 6, 360), (17, 10, 7, 360), (17, 10, 8, 360), (17, 10, 9, 287)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c6_pass :
    ∀ e ∈ certRowsW_17_39_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 301), (17, 11, 1, 301), (17, 11, 2, 301), (17, 11, 3, 301), (17, 11, 4, 301),
   (17, 11, 5, 301), (17, 11, 6, 301), (17, 11, 7, 301), (17, 11, 8, 301), (17, 11, 9, 301),
   (17, 11, 10, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c7_pass :
    ∀ e ∈ certRowsW_17_39_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 239), (17, 12, 1, 239), (17, 12, 2, 239), (17, 12, 3, 239), (17, 12, 4, 239),
   (17, 12, 5, 239), (17, 12, 6, 239), (17, 12, 7, 239), (17, 12, 8, 239), (17, 12, 9, 239),
   (17, 12, 10, 239), (17, 12, 11, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c8_pass :
    ∀ e ∈ certRowsW_17_39_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c9_pass :
    ∀ e ∈ certRowsW_17_39_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 115), (17, 14, 1, 115), (17, 14, 2, 115), (17, 14, 3, 115), (17, 14, 4, 115),
   (17, 14, 5, 115), (17, 14, 6, 115), (17, 14, 7, 115), (17, 14, 8, 115), (17, 14, 9, 115),
   (17, 14, 10, 115), (17, 14, 11, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c10_pass :
    ∀ e ∈ certRowsW_17_39_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 546), (17, 3, 1, 546)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c0_pass :
    ∀ e ∈ certRowsW_17_5_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 557), (17, 4, 1, 557), (17, 4, 2, 557), (17, 4, 3, 418)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c1_pass :
    ∀ e ∈ certRowsW_17_5_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 553), (17, 5, 1, 553), (17, 5, 2, 553), (17, 5, 3, 553), (17, 5, 4, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c2_pass :
    ∀ e ∈ certRowsW_17_5_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 534), (17, 6, 1, 534), (17, 6, 2, 534), (17, 6, 3, 534), (17, 6, 4, 534),
   (17, 6, 5, 425)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c3_pass :
    ∀ e ∈ certRowsW_17_5_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 503), (17, 7, 1, 503), (17, 7, 2, 503), (17, 7, 3, 503), (17, 7, 4, 503),
   (17, 7, 5, 503), (17, 7, 6, 406)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c4_pass :
    ∀ e ∈ certRowsW_17_5_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 462), (17, 8, 1, 462), (17, 8, 2, 462), (17, 8, 3, 462), (17, 8, 4, 462),
   (17, 8, 5, 462), (17, 8, 6, 462), (17, 8, 7, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c5_pass :
    ∀ e ∈ certRowsW_17_5_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 414), (17, 9, 1, 414), (17, 9, 2, 414), (17, 9, 3, 414), (17, 9, 4, 414),
   (17, 9, 5, 414), (17, 9, 6, 414), (17, 9, 7, 414), (17, 9, 8, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c6_pass :
    ∀ e ∈ certRowsW_17_5_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 359), (17, 10, 1, 359), (17, 10, 2, 359), (17, 10, 3, 359), (17, 10, 4, 359),
   (17, 10, 5, 359), (17, 10, 6, 359), (17, 10, 7, 359), (17, 10, 8, 359), (17, 10, 9, 286)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c7_pass :
    ∀ e ∈ certRowsW_17_5_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 300), (17, 11, 1, 300), (17, 11, 2, 300), (17, 11, 3, 300), (17, 11, 4, 300),
   (17, 11, 5, 300), (17, 11, 6, 300), (17, 11, 7, 300), (17, 11, 8, 300), (17, 11, 9, 300),
   (17, 11, 10, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c8_pass :
    ∀ e ∈ certRowsW_17_5_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 11, 172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c9_pass :
    ∀ e ∈ certRowsW_17_5_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 176), (17, 13, 1, 176), (17, 13, 2, 176), (17, 13, 3, 176), (17, 13, 4, 176),
   (17, 13, 5, 176), (17, 13, 6, 176), (17, 13, 7, 176), (17, 13, 8, 176), (17, 13, 9, 176),
   (17, 13, 10, 176), (17, 13, 11, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c10_pass :
    ∀ e ∈ certRowsW_17_5_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 92), (17, 14, 13, 48)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c11_pass :
    ∀ e ∈ certRowsW_17_5_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 34), (17, 15, 11, 29), (17, 15, 12, 22), (17, 15, 13, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c12_pass :
    ∀ e ∈ certRowsW_17_5_2_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_41_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 556), (17, 4, 1, 556), (17, 4, 2, 556)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c0_pass :
    ∀ e ∈ certRowsW_17_41_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c0 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 552), (17, 5, 1, 552), (17, 5, 2, 552), (17, 5, 3, 552), (17, 5, 4, 428)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c1_pass :
    ∀ e ∈ certRowsW_17_41_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c1 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 533), (17, 6, 1, 533), (17, 6, 2, 533), (17, 6, 3, 533), (17, 6, 4, 533),
   (17, 6, 5, 424)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c2_pass :
    ∀ e ∈ certRowsW_17_41_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c2 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 502), (17, 7, 1, 502), (17, 7, 2, 502), (17, 7, 3, 502), (17, 7, 4, 502),
   (17, 7, 5, 502), (17, 7, 6, 405)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c3_pass :
    ∀ e ∈ certRowsW_17_41_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c3 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 461), (17, 8, 1, 461), (17, 8, 2, 461), (17, 8, 3, 461), (17, 8, 4, 461),
   (17, 8, 5, 461), (17, 8, 6, 461), (17, 8, 7, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c4_pass :
    ∀ e ∈ certRowsW_17_41_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c4 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 413), (17, 9, 1, 413), (17, 9, 2, 413), (17, 9, 3, 413), (17, 9, 4, 413),
   (17, 9, 5, 413), (17, 9, 6, 413), (17, 9, 7, 413), (17, 9, 8, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c5_pass :
    ∀ e ∈ certRowsW_17_41_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c5 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 358), (17, 10, 1, 358), (17, 10, 2, 358), (17, 10, 3, 358), (17, 10, 4, 358),
   (17, 10, 5, 358), (17, 10, 6, 358), (17, 10, 7, 358), (17, 10, 8, 358), (17, 10, 9, 285)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c6_pass :
    ∀ e ∈ certRowsW_17_41_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c6 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 299), (17, 11, 1, 299), (17, 11, 2, 299), (17, 11, 3, 299), (17, 11, 4, 299),
   (17, 11, 5, 299), (17, 11, 6, 299), (17, 11, 7, 299), (17, 11, 8, 299), (17, 11, 9, 299),
   (17, 11, 10, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c7_pass :
    ∀ e ∈ certRowsW_17_41_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c7 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 238), (17, 12, 1, 238), (17, 12, 2, 238), (17, 12, 3, 238), (17, 12, 4, 238),
   (17, 12, 5, 238), (17, 12, 6, 238), (17, 12, 7, 238), (17, 12, 8, 238), (17, 12, 9, 238),
   (17, 12, 10, 238), (17, 12, 11, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c8_pass :
    ∀ e ∈ certRowsW_17_41_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c8 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 175), (17, 13, 1, 175), (17, 13, 2, 175), (17, 13, 3, 175), (17, 13, 4, 175),
   (17, 13, 5, 175), (17, 13, 6, 175), (17, 13, 7, 175), (17, 13, 8, 175), (17, 13, 9, 175),
   (17, 13, 10, 175), (17, 13, 11, 175)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c9_pass :
    ∀ e ∈ certRowsW_17_41_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c9 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c10_pass :
    ∀ e ∈ certRowsW_17_41_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c10 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 114), (17, 14, 1, 114), (17, 14, 2, 114), (17, 14, 3, 114), (17, 14, 4, 114),
   (17, 14, 5, 114), (17, 14, 6, 114), (17, 14, 7, 114), (17, 14, 8, 114), (17, 14, 9, 114),
   (17, 14, 10, 114), (17, 14, 11, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c11_pass :
    ∀ e ∈ certRowsW_17_41_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c11 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 91), (17, 14, 13, 47)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c12_pass :
    ∀ e ∈ certRowsW_17_41_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c12 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 555), (17, 4, 1, 555), (17, 4, 2, 555)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c0_pass :
    ∀ e ∈ certRowsW_17_21_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 551), (17, 5, 1, 551), (17, 5, 2, 551), (17, 5, 3, 551), (17, 5, 4, 427)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c1_pass :
    ∀ e ∈ certRowsW_17_21_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 532), (17, 6, 1, 532), (17, 6, 2, 532), (17, 6, 3, 532), (17, 6, 4, 532),
   (17, 6, 5, 423)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c2_pass :
    ∀ e ∈ certRowsW_17_21_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 501), (17, 7, 1, 501), (17, 7, 2, 501), (17, 7, 3, 501), (17, 7, 4, 501),
   (17, 7, 5, 501), (17, 7, 6, 404)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c3_pass :
    ∀ e ∈ certRowsW_17_21_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 460), (17, 8, 1, 460), (17, 8, 2, 460), (17, 8, 3, 460), (17, 8, 4, 460),
   (17, 8, 5, 460), (17, 8, 6, 460), (17, 8, 7, 373)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c4_pass :
    ∀ e ∈ certRowsW_17_21_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 412), (17, 9, 1, 412), (17, 9, 2, 412), (17, 9, 3, 412), (17, 9, 4, 412),
   (17, 9, 5, 412), (17, 9, 6, 412), (17, 9, 7, 412), (17, 9, 8, 332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c5_pass :
    ∀ e ∈ certRowsW_17_21_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 357), (17, 10, 1, 357), (17, 10, 2, 357), (17, 10, 3, 357), (17, 10, 4, 357),
   (17, 10, 5, 357), (17, 10, 6, 357), (17, 10, 7, 357), (17, 10, 8, 357), (17, 10, 9, 284)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c6_pass :
    ∀ e ∈ certRowsW_17_21_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 10, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c7_pass :
    ∀ e ∈ certRowsW_17_21_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 237), (17, 12, 1, 237), (17, 12, 2, 237), (17, 12, 3, 237), (17, 12, 4, 237),
   (17, 12, 5, 237), (17, 12, 6, 237), (17, 12, 7, 237), (17, 12, 8, 237), (17, 12, 9, 237),
   (17, 12, 10, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c8_pass :
    ∀ e ∈ certRowsW_17_21_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c9_pass :
    ∀ e ∈ certRowsW_17_21_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c9 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 37), (17, 15, 12, 21), (17, 15, 13, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c10_pass :
    ∀ e ∈ certRowsW_17_21_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c10 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 554), (17, 4, 1, 554), (17, 4, 2, 554)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c0_pass :
    ∀ e ∈ certRowsW_17_43_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 550), (17, 5, 1, 550), (17, 5, 2, 550), (17, 5, 3, 550), (17, 5, 4, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c1_pass :
    ∀ e ∈ certRowsW_17_43_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 531), (17, 6, 1, 531), (17, 6, 2, 531), (17, 6, 3, 531), (17, 6, 4, 531),
   (17, 6, 5, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c2_pass :
    ∀ e ∈ certRowsW_17_43_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 500), (17, 7, 1, 500), (17, 7, 2, 500), (17, 7, 3, 500), (17, 7, 4, 500),
   (17, 7, 5, 500), (17, 7, 6, 403)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c3_pass :
    ∀ e ∈ certRowsW_17_43_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 459), (17, 8, 1, 459), (17, 8, 2, 459), (17, 8, 3, 459), (17, 8, 4, 459),
   (17, 8, 5, 459), (17, 8, 6, 459), (17, 8, 7, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c4_pass :
    ∀ e ∈ certRowsW_17_43_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 411), (17, 9, 1, 411), (17, 9, 2, 411), (17, 9, 3, 411), (17, 9, 4, 411),
   (17, 9, 5, 411), (17, 9, 6, 411), (17, 9, 7, 411), (17, 9, 8, 331)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c5_pass :
    ∀ e ∈ certRowsW_17_43_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 356), (17, 10, 1, 356), (17, 10, 2, 356), (17, 10, 3, 356), (17, 10, 4, 356),
   (17, 10, 5, 356), (17, 10, 6, 356), (17, 10, 7, 356), (17, 10, 8, 356), (17, 10, 9, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c6_pass :
    ∀ e ∈ certRowsW_17_43_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 298), (17, 11, 1, 298), (17, 11, 2, 298), (17, 11, 3, 298), (17, 11, 4, 298),
   (17, 11, 5, 298), (17, 11, 6, 298), (17, 11, 7, 298), (17, 11, 8, 298), (17, 11, 9, 298),
   (17, 11, 10, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c7_pass :
    ∀ e ∈ certRowsW_17_43_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 236), (17, 12, 1, 236), (17, 12, 2, 236), (17, 12, 3, 236), (17, 12, 4, 236),
   (17, 12, 5, 236), (17, 12, 6, 236), (17, 12, 7, 236), (17, 12, 8, 236), (17, 12, 9, 236),
   (17, 12, 10, 236), (17, 12, 11, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c8_pass :
    ∀ e ∈ certRowsW_17_43_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c8 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 174), (17, 13, 1, 174), (17, 13, 2, 174), (17, 13, 3, 174), (17, 13, 4, 174),
   (17, 13, 5, 174), (17, 13, 6, 174), (17, 13, 7, 174), (17, 13, 8, 174), (17, 13, 9, 174),
   (17, 13, 10, 174), (17, 13, 11, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c9_pass :
    ∀ e ∈ certRowsW_17_43_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c9 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c10_pass :
    ∀ e ∈ certRowsW_17_43_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c10 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 113), (17, 14, 1, 113), (17, 14, 2, 113), (17, 14, 3, 113), (17, 14, 4, 113),
   (17, 14, 5, 113), (17, 14, 6, 113), (17, 14, 7, 113), (17, 14, 8, 113), (17, 14, 9, 113),
   (17, 14, 10, 113), (17, 14, 11, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c11_pass :
    ∀ e ∈ certRowsW_17_43_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c11 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 90), (17, 14, 13, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c12_pass :
    ∀ e ∈ certRowsW_17_43_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c12 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 33), (17, 15, 11, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c13_pass :
    ∀ e ∈ certRowsW_17_43_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c13 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 553), (17, 4, 1, 553), (17, 4, 2, 553)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c0_pass :
    ∀ e ∈ certRowsW_17_11_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 549), (17, 5, 1, 549), (17, 5, 2, 549), (17, 5, 3, 549), (17, 5, 4, 425)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c1_pass :
    ∀ e ∈ certRowsW_17_11_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 530), (17, 6, 1, 530), (17, 6, 2, 530), (17, 6, 3, 530), (17, 6, 4, 530),
   (17, 6, 5, 421)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c2_pass :
    ∀ e ∈ certRowsW_17_11_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 499), (17, 7, 1, 499), (17, 7, 2, 499), (17, 7, 3, 499), (17, 7, 4, 499),
   (17, 7, 5, 499), (17, 7, 6, 402)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c3_pass :
    ∀ e ∈ certRowsW_17_11_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 458), (17, 8, 1, 458), (17, 8, 2, 458), (17, 8, 3, 458), (17, 8, 4, 458),
   (17, 8, 5, 458), (17, 8, 6, 458), (17, 8, 7, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c4_pass :
    ∀ e ∈ certRowsW_17_11_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 410), (17, 9, 1, 410), (17, 9, 2, 410), (17, 9, 3, 410), (17, 9, 4, 410),
   (17, 9, 5, 410), (17, 9, 6, 410), (17, 9, 7, 410), (17, 9, 8, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c5_pass :
    ∀ e ∈ certRowsW_17_11_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 355), (17, 10, 1, 355), (17, 10, 2, 355), (17, 10, 3, 355), (17, 10, 4, 355),
   (17, 10, 5, 355), (17, 10, 6, 355), (17, 10, 7, 355), (17, 10, 8, 355), (17, 10, 9, 282)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c6_pass :
    ∀ e ∈ certRowsW_17_11_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 297), (17, 11, 1, 297), (17, 11, 2, 297), (17, 11, 3, 297), (17, 11, 4, 297),
   (17, 11, 5, 297), (17, 11, 6, 297), (17, 11, 7, 297), (17, 11, 8, 297), (17, 11, 9, 297),
   (17, 11, 10, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c7_pass :
    ∀ e ∈ certRowsW_17_11_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 235), (17, 12, 1, 235), (17, 12, 2, 235), (17, 12, 3, 235), (17, 12, 4, 235),
   (17, 12, 5, 235), (17, 12, 6, 235), (17, 12, 7, 235), (17, 12, 8, 235), (17, 12, 9, 235),
   (17, 12, 10, 235), (17, 12, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c8_pass :
    ∀ e ∈ certRowsW_17_11_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 173), (17, 13, 1, 173), (17, 13, 2, 173), (17, 13, 3, 173), (17, 13, 4, 173),
   (17, 13, 5, 173), (17, 13, 6, 173), (17, 13, 7, 173), (17, 13, 8, 173), (17, 13, 9, 173),
   (17, 13, 10, 173), (17, 13, 11, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c9_pass :
    ∀ e ∈ certRowsW_17_11_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c10_pass :
    ∀ e ∈ certRowsW_17_11_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 13, 45)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c11_pass :
    ∀ e ∈ certRowsW_17_11_4_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 36), (17, 15, 12, 20), (17, 15, 13, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c12_pass :
    ∀ e ∈ certRowsW_17_11_4_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 552), (17, 4, 1, 552), (17, 4, 2, 552)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c0_pass :
    ∀ e ∈ certRowsW_17_45_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 548), (17, 5, 1, 548), (17, 5, 2, 548), (17, 5, 3, 548), (17, 5, 4, 424)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c1_pass :
    ∀ e ∈ certRowsW_17_45_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 529), (17, 6, 1, 529), (17, 6, 2, 529), (17, 6, 3, 529), (17, 6, 4, 529),
   (17, 6, 5, 420)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c2_pass :
    ∀ e ∈ certRowsW_17_45_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 498), (17, 7, 1, 498), (17, 7, 2, 498), (17, 7, 3, 498), (17, 7, 4, 498),
   (17, 7, 5, 498), (17, 7, 6, 401)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c3_pass :
    ∀ e ∈ certRowsW_17_45_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 457), (17, 8, 1, 457), (17, 8, 2, 457), (17, 8, 3, 457), (17, 8, 4, 457),
   (17, 8, 5, 457), (17, 8, 6, 457), (17, 8, 7, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c4_pass :
    ∀ e ∈ certRowsW_17_45_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 409), (17, 9, 1, 409), (17, 9, 2, 409), (17, 9, 3, 409), (17, 9, 4, 409),
   (17, 9, 5, 409), (17, 9, 6, 409), (17, 9, 7, 409), (17, 9, 8, 329)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c5_pass :
    ∀ e ∈ certRowsW_17_45_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 9, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c6_pass :
    ∀ e ∈ certRowsW_17_45_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 296), (17, 11, 1, 296), (17, 11, 2, 296), (17, 11, 3, 296), (17, 11, 4, 296),
   (17, 11, 5, 296), (17, 11, 6, 296), (17, 11, 7, 296), (17, 11, 8, 296), (17, 11, 9, 296)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c7_pass :
    ∀ e ∈ certRowsW_17_45_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c8_pass :
    ∀ e ∈ certRowsW_17_45_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 112), (17, 14, 1, 112), (17, 14, 2, 112), (17, 14, 3, 112), (17, 14, 4, 112),
   (17, 14, 5, 112), (17, 14, 6, 112), (17, 14, 7, 112), (17, 14, 8, 112), (17, 14, 9, 112),
   (17, 14, 10, 112), (17, 14, 11, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c9_pass :
    ∀ e ∈ certRowsW_17_45_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 89)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c10_pass :
    ∀ e ∈ certRowsW_17_45_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c10 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 32), (17, 15, 11, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c11_pass :
    ∀ e ∈ certRowsW_17_45_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c11 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 551), (17, 4, 1, 551), (17, 4, 2, 551)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c0_pass :
    ∀ e ∈ certRowsW_17_23_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 547), (17, 5, 1, 547), (17, 5, 2, 547), (17, 5, 3, 547), (17, 5, 4, 423)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c1_pass :
    ∀ e ∈ certRowsW_17_23_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 528), (17, 6, 1, 528), (17, 6, 2, 528), (17, 6, 3, 528), (17, 6, 4, 528),
   (17, 6, 5, 419)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c2_pass :
    ∀ e ∈ certRowsW_17_23_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 497), (17, 7, 1, 497), (17, 7, 2, 497), (17, 7, 3, 497), (17, 7, 4, 497),
   (17, 7, 5, 497), (17, 7, 6, 400)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c3_pass :
    ∀ e ∈ certRowsW_17_23_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 456), (17, 8, 1, 456), (17, 8, 2, 456), (17, 8, 3, 456), (17, 8, 4, 456),
   (17, 8, 5, 456), (17, 8, 6, 456), (17, 8, 7, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c4_pass :
    ∀ e ∈ certRowsW_17_23_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 408), (17, 9, 1, 408), (17, 9, 2, 408), (17, 9, 3, 408), (17, 9, 4, 408),
   (17, 9, 5, 408), (17, 9, 6, 408), (17, 9, 7, 408), (17, 9, 8, 328)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c5_pass :
    ∀ e ∈ certRowsW_17_23_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 354), (17, 10, 1, 354), (17, 10, 2, 354), (17, 10, 3, 354), (17, 10, 4, 354),
   (17, 10, 5, 354), (17, 10, 6, 354), (17, 10, 7, 354), (17, 10, 8, 354), (17, 10, 9, 280)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c6_pass :
    ∀ e ∈ certRowsW_17_23_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 295), (17, 11, 1, 295), (17, 11, 2, 295), (17, 11, 3, 295), (17, 11, 4, 295),
   (17, 11, 5, 295), (17, 11, 6, 295), (17, 11, 7, 295), (17, 11, 8, 295), (17, 11, 9, 295),
   (17, 11, 10, 226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c7_pass :
    ∀ e ∈ certRowsW_17_23_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 234), (17, 12, 1, 234), (17, 12, 2, 234), (17, 12, 3, 234), (17, 12, 4, 234),
   (17, 12, 5, 234), (17, 12, 6, 234), (17, 12, 7, 234), (17, 12, 8, 234), (17, 12, 9, 234),
   (17, 12, 10, 234), (17, 12, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c8_pass :
    ∀ e ∈ certRowsW_17_23_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 172), (17, 13, 1, 172), (17, 13, 2, 172), (17, 13, 3, 172), (17, 13, 4, 172),
   (17, 13, 5, 172), (17, 13, 6, 172), (17, 13, 7, 172), (17, 13, 8, 172), (17, 13, 9, 172),
   (17, 13, 10, 172), (17, 13, 11, 172)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c9_pass :
    ∀ e ∈ certRowsW_17_23_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c10_pass :
    ∀ e ∈ certRowsW_17_23_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 13, 44)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c11_pass :
    ∀ e ∈ certRowsW_17_23_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 13, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c12_pass :
    ∀ e ∈ certRowsW_17_23_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 546), (17, 5, 1, 546), (17, 5, 2, 546), (17, 5, 3, 546)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c0_pass :
    ∀ e ∈ certRowsW_17_47_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 527), (17, 6, 1, 527), (17, 6, 2, 527), (17, 6, 3, 527), (17, 6, 4, 527),
   (17, 6, 5, 418)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c1_pass :
    ∀ e ∈ certRowsW_17_47_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 496), (17, 7, 1, 496), (17, 7, 2, 496), (17, 7, 3, 496), (17, 7, 4, 496),
   (17, 7, 5, 496), (17, 7, 6, 399)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c2_pass :
    ∀ e ∈ certRowsW_17_47_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 455), (17, 8, 1, 455), (17, 8, 2, 455), (17, 8, 3, 455), (17, 8, 4, 455),
   (17, 8, 5, 455), (17, 8, 6, 455), (17, 8, 7, 368)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c3_pass :
    ∀ e ∈ certRowsW_17_47_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 407), (17, 9, 1, 407), (17, 9, 2, 407), (17, 9, 3, 407), (17, 9, 4, 407),
   (17, 9, 5, 407), (17, 9, 6, 407), (17, 9, 7, 407), (17, 9, 8, 327)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c4_pass :
    ∀ e ∈ certRowsW_17_47_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 353), (17, 10, 1, 353), (17, 10, 2, 353), (17, 10, 3, 353), (17, 10, 4, 353),
   (17, 10, 5, 353), (17, 10, 6, 353), (17, 10, 7, 353), (17, 10, 8, 353), (17, 10, 9, 279)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c5_pass :
    ∀ e ∈ certRowsW_17_47_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 294), (17, 11, 1, 294), (17, 11, 2, 294), (17, 11, 3, 294), (17, 11, 4, 294),
   (17, 11, 5, 294), (17, 11, 6, 294), (17, 11, 7, 294), (17, 11, 8, 294), (17, 11, 9, 294),
   (17, 11, 10, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c6_pass :
    ∀ e ∈ certRowsW_17_47_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 233), (17, 12, 1, 233), (17, 12, 2, 233), (17, 12, 3, 233), (17, 12, 4, 233),
   (17, 12, 5, 233), (17, 12, 6, 233), (17, 12, 7, 233), (17, 12, 8, 233), (17, 12, 9, 233),
   (17, 12, 10, 233), (17, 12, 11, 166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c7_pass :
    ∀ e ∈ certRowsW_17_47_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c7 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 171), (17, 13, 1, 171), (17, 13, 2, 171), (17, 13, 3, 171), (17, 13, 4, 171),
   (17, 13, 5, 171), (17, 13, 6, 171), (17, 13, 7, 171), (17, 13, 8, 171), (17, 13, 9, 171),
   (17, 13, 10, 171), (17, 13, 11, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c8_pass :
    ∀ e ∈ certRowsW_17_47_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c8 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c9_pass :
    ∀ e ∈ certRowsW_17_47_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c9 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 111), (17, 14, 1, 111), (17, 14, 2, 111), (17, 14, 3, 111), (17, 14, 4, 111),
   (17, 14, 5, 111), (17, 14, 6, 111), (17, 14, 7, 111), (17, 14, 8, 111), (17, 14, 9, 111),
   (17, 14, 10, 111), (17, 14, 11, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c10_pass :
    ∀ e ∈ certRowsW_17_47_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c10 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 88), (17, 14, 13, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c11_pass :
    ∀ e ∈ certRowsW_17_47_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c11 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 35), (17, 15, 12, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c12_pass :
    ∀ e ∈ certRowsW_17_47_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c12 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 550), (17, 4, 1, 550), (17, 4, 2, 550)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c0_pass :
    ∀ e ∈ certRowsW_17_3_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 545), (17, 5, 1, 545), (17, 5, 2, 545), (17, 5, 3, 545), (17, 5, 4, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c1_pass :
    ∀ e ∈ certRowsW_17_3_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 526), (17, 6, 1, 526), (17, 6, 2, 526), (17, 6, 3, 526), (17, 6, 4, 526),
   (17, 6, 5, 417)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c2_pass :
    ∀ e ∈ certRowsW_17_3_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 495), (17, 7, 1, 495), (17, 7, 2, 495), (17, 7, 3, 495), (17, 7, 4, 495),
   (17, 7, 5, 495), (17, 7, 6, 398)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c3_pass :
    ∀ e ∈ certRowsW_17_3_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 454), (17, 8, 1, 454), (17, 8, 2, 454), (17, 8, 3, 454), (17, 8, 4, 454),
   (17, 8, 5, 454), (17, 8, 6, 454), (17, 8, 7, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c4_pass :
    ∀ e ∈ certRowsW_17_3_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 406), (17, 9, 1, 406), (17, 9, 2, 406), (17, 9, 3, 406), (17, 9, 4, 406),
   (17, 9, 5, 406), (17, 9, 6, 406), (17, 9, 7, 406), (17, 9, 8, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c5_pass :
    ∀ e ∈ certRowsW_17_3_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 352), (17, 10, 1, 352), (17, 10, 2, 352), (17, 10, 3, 352), (17, 10, 4, 352),
   (17, 10, 5, 352), (17, 10, 6, 352), (17, 10, 7, 352), (17, 10, 8, 352), (17, 10, 9, 278)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c6_pass :
    ∀ e ∈ certRowsW_17_3_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 10, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c7_pass :
    ∀ e ∈ certRowsW_17_3_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 31), (17, 15, 11, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c8_pass :
    ∀ e ∈ certRowsW_17_3_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 545), (17, 3, 1, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c0_pass :
    ∀ e ∈ certRowsW_17_49_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 3, 417)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c1_pass :
    ∀ e ∈ certRowsW_17_49_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 544), (17, 5, 1, 544), (17, 5, 2, 544), (17, 5, 3, 544)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c2_pass :
    ∀ e ∈ certRowsW_17_49_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 525), (17, 6, 1, 525), (17, 6, 2, 525), (17, 6, 3, 525), (17, 6, 4, 525),
   (17, 6, 5, 416)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c3_pass :
    ∀ e ∈ certRowsW_17_49_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 494), (17, 7, 1, 494), (17, 7, 2, 494), (17, 7, 3, 494), (17, 7, 4, 494),
   (17, 7, 5, 494), (17, 7, 6, 397)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c4_pass :
    ∀ e ∈ certRowsW_17_49_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 453), (17, 8, 1, 453), (17, 8, 2, 453), (17, 8, 3, 453), (17, 8, 4, 453),
   (17, 8, 5, 453), (17, 8, 6, 453), (17, 8, 7, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c5_pass :
    ∀ e ∈ certRowsW_17_49_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 405), (17, 9, 1, 405), (17, 9, 2, 405), (17, 9, 3, 405), (17, 9, 4, 405),
   (17, 9, 5, 405), (17, 9, 6, 405), (17, 9, 7, 405), (17, 9, 8, 325)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c6_pass :
    ∀ e ∈ certRowsW_17_49_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 351), (17, 10, 1, 351), (17, 10, 2, 351), (17, 10, 3, 351), (17, 10, 4, 351),
   (17, 10, 5, 351), (17, 10, 6, 351), (17, 10, 7, 351), (17, 10, 8, 351), (17, 10, 9, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c7_pass :
    ∀ e ∈ certRowsW_17_49_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 293), (17, 11, 1, 293), (17, 11, 2, 293), (17, 11, 3, 293), (17, 11, 4, 293),
   (17, 11, 5, 293), (17, 11, 6, 293), (17, 11, 7, 293), (17, 11, 8, 293), (17, 11, 9, 293),
   (17, 11, 10, 223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c8_pass :
    ∀ e ∈ certRowsW_17_49_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 232), (17, 12, 1, 232), (17, 12, 2, 232), (17, 12, 3, 232), (17, 12, 4, 232),
   (17, 12, 5, 232), (17, 12, 6, 232), (17, 12, 7, 232), (17, 12, 8, 232), (17, 12, 9, 232),
   (17, 12, 10, 232), (17, 12, 11, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c9_pass :
    ∀ e ∈ certRowsW_17_49_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 170), (17, 13, 1, 170), (17, 13, 2, 170), (17, 13, 3, 170), (17, 13, 4, 170),
   (17, 13, 5, 170), (17, 13, 6, 170), (17, 13, 7, 170), (17, 13, 8, 170), (17, 13, 9, 170),
   (17, 13, 10, 170), (17, 13, 11, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c10_pass :
    ∀ e ∈ certRowsW_17_49_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c10 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c11_pass :
    ∀ e ∈ certRowsW_17_49_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c11 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 110), (17, 14, 1, 110), (17, 14, 2, 110), (17, 14, 3, 110), (17, 14, 4, 110),
   (17, 14, 5, 110), (17, 14, 6, 110), (17, 14, 7, 110), (17, 14, 8, 110), (17, 14, 9, 110),
   (17, 14, 10, 110), (17, 14, 11, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c12_pass :
    ∀ e ∈ certRowsW_17_49_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c12 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 87), (17, 14, 13, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c13_pass :
    ∀ e ∈ certRowsW_17_49_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c13 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 8, 37), (17, 15, 9, 34), (17, 15, 12, 18), (17, 15, 13, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c14_pass :
    ∀ e ∈ certRowsW_17_49_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c14 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 549), (17, 4, 1, 549), (17, 4, 2, 549)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c0_pass :
    ∀ e ∈ certRowsW_17_25_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 543), (17, 5, 1, 543), (17, 5, 2, 543), (17, 5, 3, 543), (17, 5, 4, 421)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c1_pass :
    ∀ e ∈ certRowsW_17_25_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 524), (17, 6, 1, 524), (17, 6, 2, 524), (17, 6, 3, 524), (17, 6, 4, 524),
   (17, 6, 5, 415)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c2_pass :
    ∀ e ∈ certRowsW_17_25_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 493), (17, 7, 1, 493), (17, 7, 2, 493), (17, 7, 3, 493), (17, 7, 4, 493),
   (17, 7, 5, 493), (17, 7, 6, 396)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c3_pass :
    ∀ e ∈ certRowsW_17_25_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 452), (17, 8, 1, 452), (17, 8, 2, 452), (17, 8, 3, 452), (17, 8, 4, 452),
   (17, 8, 5, 452), (17, 8, 6, 452), (17, 8, 7, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c4_pass :
    ∀ e ∈ certRowsW_17_25_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 404), (17, 9, 1, 404), (17, 9, 2, 404), (17, 9, 3, 404), (17, 9, 4, 404),
   (17, 9, 5, 404), (17, 9, 6, 404), (17, 9, 7, 404), (17, 9, 8, 324)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c5_pass :
    ∀ e ∈ certRowsW_17_25_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 350), (17, 10, 1, 350), (17, 10, 2, 350), (17, 10, 3, 350), (17, 10, 4, 350),
   (17, 10, 5, 350), (17, 10, 6, 350), (17, 10, 7, 350), (17, 10, 8, 350), (17, 10, 9, 276)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c6_pass :
    ∀ e ∈ certRowsW_17_25_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 292), (17, 11, 1, 292), (17, 11, 2, 292), (17, 11, 3, 292), (17, 11, 4, 292),
   (17, 11, 5, 292), (17, 11, 6, 292), (17, 11, 7, 292), (17, 11, 8, 292), (17, 11, 9, 292),
   (17, 11, 10, 222)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c7_pass :
    ∀ e ∈ certRowsW_17_25_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 231), (17, 12, 1, 231), (17, 12, 2, 231), (17, 12, 3, 231), (17, 12, 4, 231),
   (17, 12, 5, 231), (17, 12, 6, 231), (17, 12, 7, 231), (17, 12, 8, 231), (17, 12, 9, 231),
   (17, 12, 10, 231), (17, 12, 11, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c8_pass :
    ∀ e ∈ certRowsW_17_25_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 169), (17, 13, 1, 169), (17, 13, 2, 169), (17, 13, 3, 169), (17, 13, 4, 169),
   (17, 13, 5, 169), (17, 13, 6, 169), (17, 13, 7, 169), (17, 13, 8, 169), (17, 13, 9, 169),
   (17, 13, 10, 169), (17, 13, 11, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c9_pass :
    ∀ e ∈ certRowsW_17_25_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c10_pass :
    ∀ e ∈ certRowsW_17_25_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 109), (17, 14, 1, 109), (17, 14, 2, 109), (17, 14, 3, 109), (17, 14, 4, 109),
   (17, 14, 5, 109), (17, 14, 6, 109), (17, 14, 7, 109), (17, 14, 8, 109), (17, 14, 9, 109),
   (17, 14, 10, 109), (17, 14, 11, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c11_pass :
    ∀ e ∈ certRowsW_17_25_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 86), (17, 14, 13, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c12_pass :
    ∀ e ∈ certRowsW_17_25_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 30), (17, 15, 11, 25), (17, 15, 13, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c13_pass :
    ∀ e ∈ certRowsW_17_25_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c13 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 548), (17, 4, 1, 548), (17, 4, 2, 548)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c0_pass :
    ∀ e ∈ certRowsW_17_13_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 541), (17, 5, 1, 541), (17, 5, 2, 541), (17, 5, 3, 541), (17, 5, 4, 420)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c1_pass :
    ∀ e ∈ certRowsW_17_13_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 522), (17, 6, 1, 522), (17, 6, 2, 522), (17, 6, 3, 522), (17, 6, 4, 522),
   (17, 6, 5, 413)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c2_pass :
    ∀ e ∈ certRowsW_17_13_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 491), (17, 7, 1, 491), (17, 7, 2, 491), (17, 7, 3, 491), (17, 7, 4, 491),
   (17, 7, 5, 491), (17, 7, 6, 394)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c3_pass :
    ∀ e ∈ certRowsW_17_13_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 451), (17, 8, 1, 451), (17, 8, 2, 451), (17, 8, 3, 451), (17, 8, 4, 451),
   (17, 8, 5, 451), (17, 8, 6, 451), (17, 8, 7, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c4_pass :
    ∀ e ∈ certRowsW_17_13_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 8, 323)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c5_pass :
    ∀ e ∈ certRowsW_17_13_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 349), (17, 10, 1, 349), (17, 10, 2, 349), (17, 10, 3, 349), (17, 10, 4, 349),
   (17, 10, 5, 349), (17, 10, 6, 349), (17, 10, 7, 349), (17, 10, 8, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c6_pass :
    ∀ e ∈ certRowsW_17_13_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 291), (17, 11, 1, 291), (17, 11, 2, 291), (17, 11, 3, 291), (17, 11, 4, 291),
   (17, 11, 5, 291), (17, 11, 6, 291), (17, 11, 7, 291), (17, 11, 8, 291), (17, 11, 9, 291),
   (17, 11, 10, 221)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c7_pass :
    ∀ e ∈ certRowsW_17_13_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 230), (17, 12, 1, 230), (17, 12, 2, 230), (17, 12, 3, 230), (17, 12, 4, 230),
   (17, 12, 5, 230), (17, 12, 6, 230), (17, 12, 7, 230), (17, 12, 8, 230), (17, 12, 9, 230),
   (17, 12, 10, 230), (17, 12, 11, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c8_pass :
    ∀ e ∈ certRowsW_17_13_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c9_pass :
    ∀ e ∈ certRowsW_17_13_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 8, 36), (17, 15, 12, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c10_pass :
    ∀ e ∈ certRowsW_17_13_4_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_53_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 540), (17, 5, 1, 540), (17, 5, 2, 540), (17, 5, 3, 540)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c0_pass :
    ∀ e ∈ certRowsW_17_53_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c0 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 521), (17, 6, 1, 521), (17, 6, 2, 521), (17, 6, 3, 521), (17, 6, 4, 521),
   (17, 6, 5, 412)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c1_pass :
    ∀ e ∈ certRowsW_17_53_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c1 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 490), (17, 7, 1, 490), (17, 7, 2, 490), (17, 7, 3, 490), (17, 7, 4, 490),
   (17, 7, 5, 490), (17, 7, 6, 393)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c2_pass :
    ∀ e ∈ certRowsW_17_53_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c2 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 450), (17, 8, 1, 450), (17, 8, 2, 450), (17, 8, 3, 450), (17, 8, 4, 450),
   (17, 8, 5, 450), (17, 8, 6, 450), (17, 8, 7, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c3_pass :
    ∀ e ∈ certRowsW_17_53_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c3 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 402), (17, 9, 1, 402), (17, 9, 2, 402), (17, 9, 3, 402), (17, 9, 4, 402),
   (17, 9, 5, 402), (17, 9, 6, 402), (17, 9, 7, 402), (17, 9, 8, 322)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c4_pass :
    ∀ e ∈ certRowsW_17_53_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c4 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 348), (17, 10, 1, 348), (17, 10, 2, 348), (17, 10, 3, 348), (17, 10, 4, 348),
   (17, 10, 5, 348), (17, 10, 6, 348), (17, 10, 7, 348), (17, 10, 8, 348), (17, 10, 9, 274)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c5_pass :
    ∀ e ∈ certRowsW_17_53_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c5 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 290), (17, 11, 1, 290), (17, 11, 2, 290), (17, 11, 3, 290), (17, 11, 4, 290),
   (17, 11, 5, 290), (17, 11, 6, 290), (17, 11, 7, 290), (17, 11, 8, 290), (17, 11, 9, 290),
   (17, 11, 10, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c6_pass :
    ∀ e ∈ certRowsW_17_53_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c6 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 11, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c7_pass :
    ∀ e ∈ certRowsW_17_53_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c7 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 168), (17, 13, 1, 168), (17, 13, 2, 168), (17, 13, 3, 168), (17, 13, 4, 168),
   (17, 13, 5, 168), (17, 13, 6, 168), (17, 13, 7, 168), (17, 13, 8, 168), (17, 13, 9, 168),
   (17, 13, 10, 168), (17, 13, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c8_pass :
    ∀ e ∈ certRowsW_17_53_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c8 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 85), (17, 14, 13, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c9_pass :
    ∀ e ∈ certRowsW_17_53_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c9 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c10_pass :
    ∀ e ∈ certRowsW_17_53_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c10 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 539), (17, 5, 1, 539), (17, 5, 2, 539), (17, 5, 3, 539)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c0_pass :
    ∀ e ∈ certRowsW_17_27_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 520), (17, 6, 1, 520), (17, 6, 2, 520), (17, 6, 3, 520), (17, 6, 4, 520),
   (17, 6, 5, 411)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c1_pass :
    ∀ e ∈ certRowsW_17_27_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 489), (17, 7, 1, 489), (17, 7, 2, 489), (17, 7, 3, 489), (17, 7, 4, 489),
   (17, 7, 5, 489), (17, 7, 6, 392)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c2_pass :
    ∀ e ∈ certRowsW_17_27_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 449), (17, 8, 1, 449), (17, 8, 2, 449), (17, 8, 3, 449), (17, 8, 4, 449),
   (17, 8, 5, 449), (17, 8, 6, 449), (17, 8, 7, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c3_pass :
    ∀ e ∈ certRowsW_17_27_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 401), (17, 9, 1, 401), (17, 9, 2, 401), (17, 9, 3, 401), (17, 9, 4, 401),
   (17, 9, 5, 401), (17, 9, 6, 401), (17, 9, 7, 401), (17, 9, 8, 321)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c4_pass :
    ∀ e ∈ certRowsW_17_27_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 347), (17, 10, 1, 347), (17, 10, 2, 347), (17, 10, 3, 347), (17, 10, 4, 347),
   (17, 10, 5, 347), (17, 10, 6, 347), (17, 10, 7, 347), (17, 10, 8, 347), (17, 10, 9, 273)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c5_pass :
    ∀ e ∈ certRowsW_17_27_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 289), (17, 11, 1, 289), (17, 11, 2, 289), (17, 11, 3, 289), (17, 11, 4, 289),
   (17, 11, 5, 289), (17, 11, 6, 289), (17, 11, 7, 289), (17, 11, 8, 289), (17, 11, 9, 289),
   (17, 11, 10, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c6_pass :
    ∀ e ∈ certRowsW_17_27_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 229), (17, 12, 1, 229), (17, 12, 2, 229), (17, 12, 3, 229), (17, 12, 4, 229),
   (17, 12, 5, 229), (17, 12, 6, 229), (17, 12, 7, 229), (17, 12, 8, 229), (17, 12, 9, 229),
   (17, 12, 10, 229), (17, 12, 11, 161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c7_pass :
    ∀ e ∈ certRowsW_17_27_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c8_pass :
    ∀ e ∈ certRowsW_17_27_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 108), (17, 14, 1, 108), (17, 14, 2, 108), (17, 14, 3, 108), (17, 14, 4, 108),
   (17, 14, 5, 108), (17, 14, 6, 108), (17, 14, 7, 108), (17, 14, 8, 108), (17, 14, 9, 108),
   (17, 14, 10, 108), (17, 14, 11, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c9_pass :
    ∀ e ∈ certRowsW_17_27_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 29), (17, 15, 11, 24), (17, 15, 13, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c10_pass :
    ∀ e ∈ certRowsW_17_27_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_55_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 538), (17, 5, 1, 538), (17, 5, 2, 538), (17, 5, 3, 538)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c0_pass :
    ∀ e ∈ certRowsW_17_55_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c0 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 519), (17, 6, 1, 519), (17, 6, 2, 519), (17, 6, 3, 519), (17, 6, 4, 519),
   (17, 6, 5, 410)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c1_pass :
    ∀ e ∈ certRowsW_17_55_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c1 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 488), (17, 7, 1, 488), (17, 7, 2, 488), (17, 7, 3, 488), (17, 7, 4, 488),
   (17, 7, 5, 488), (17, 7, 6, 391)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c2_pass :
    ∀ e ∈ certRowsW_17_55_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c2 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 448), (17, 8, 1, 448), (17, 8, 2, 448), (17, 8, 3, 448), (17, 8, 4, 448),
   (17, 8, 5, 448), (17, 8, 6, 448), (17, 8, 7, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c3_pass :
    ∀ e ∈ certRowsW_17_55_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c3 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 400), (17, 9, 1, 400), (17, 9, 2, 400), (17, 9, 3, 400), (17, 9, 4, 400),
   (17, 9, 5, 400), (17, 9, 6, 400), (17, 9, 7, 400), (17, 9, 8, 320)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c4_pass :
    ∀ e ∈ certRowsW_17_55_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c4 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 346), (17, 10, 1, 346), (17, 10, 2, 346), (17, 10, 3, 346), (17, 10, 4, 346),
   (17, 10, 5, 346), (17, 10, 6, 346), (17, 10, 7, 346), (17, 10, 8, 346), (17, 10, 9, 272)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c5_pass :
    ∀ e ∈ certRowsW_17_55_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c5 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 288), (17, 11, 1, 288), (17, 11, 2, 288), (17, 11, 3, 288), (17, 11, 4, 288),
   (17, 11, 5, 288), (17, 11, 6, 288), (17, 11, 7, 288), (17, 11, 8, 288), (17, 11, 9, 288),
   (17, 11, 10, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c6_pass :
    ∀ e ∈ certRowsW_17_55_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c6 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 228), (17, 12, 1, 228), (17, 12, 2, 228), (17, 12, 3, 228), (17, 12, 4, 228),
   (17, 12, 5, 228), (17, 12, 6, 228), (17, 12, 7, 228), (17, 12, 8, 228), (17, 12, 9, 228),
   (17, 12, 10, 228), (17, 12, 11, 160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c7_pass :
    ∀ e ∈ certRowsW_17_55_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c7 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 167), (17, 13, 1, 167), (17, 13, 2, 167), (17, 13, 3, 167), (17, 13, 4, 167),
   (17, 13, 5, 167), (17, 13, 6, 167), (17, 13, 7, 167), (17, 13, 8, 167), (17, 13, 9, 167),
   (17, 13, 10, 167), (17, 13, 11, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c8_pass :
    ∀ e ∈ certRowsW_17_55_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c8 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c9_pass :
    ∀ e ∈ certRowsW_17_55_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c9 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 84), (17, 14, 13, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c10_pass :
    ∀ e ∈ certRowsW_17_55_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c10 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 7, 37), (17, 15, 8, 35), (17, 15, 9, 32), (17, 15, 12, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c11_pass :
    ∀ e ∈ certRowsW_17_55_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c11 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 547), (17, 4, 1, 547), (17, 4, 2, 547)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c0_pass :
    ∀ e ∈ certRowsW_17_57_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c0 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 537), (17, 5, 1, 537), (17, 5, 2, 537), (17, 5, 3, 537), (17, 5, 4, 419)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c1_pass :
    ∀ e ∈ certRowsW_17_57_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c1 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 518), (17, 6, 1, 518), (17, 6, 2, 518), (17, 6, 3, 518), (17, 6, 4, 518),
   (17, 6, 5, 409)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c2_pass :
    ∀ e ∈ certRowsW_17_57_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c2 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 487), (17, 7, 1, 487), (17, 7, 2, 487), (17, 7, 3, 487), (17, 7, 4, 487),
   (17, 7, 5, 487), (17, 7, 6, 390)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c3_pass :
    ∀ e ∈ certRowsW_17_57_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c3 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 446), (17, 8, 1, 446), (17, 8, 2, 446), (17, 8, 3, 446), (17, 8, 4, 446),
   (17, 8, 5, 446), (17, 8, 6, 446), (17, 8, 7, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c4_pass :
    ∀ e ∈ certRowsW_17_57_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c4 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 399), (17, 9, 1, 399), (17, 9, 2, 399), (17, 9, 3, 399), (17, 9, 4, 399),
   (17, 9, 5, 399), (17, 9, 6, 399), (17, 9, 7, 399), (17, 9, 8, 318)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c5_pass :
    ∀ e ∈ certRowsW_17_57_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c5 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 345), (17, 10, 1, 345), (17, 10, 2, 345), (17, 10, 3, 345), (17, 10, 4, 345),
   (17, 10, 5, 345), (17, 10, 6, 345), (17, 10, 7, 345), (17, 10, 8, 345), (17, 10, 9, 271)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c6_pass :
    ∀ e ∈ certRowsW_17_57_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c6 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 287), (17, 11, 1, 287), (17, 11, 2, 287), (17, 11, 3, 287), (17, 11, 4, 287),
   (17, 11, 5, 287), (17, 11, 6, 287), (17, 11, 7, 287), (17, 11, 8, 287), (17, 11, 9, 287),
   (17, 11, 10, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c7_pass :
    ∀ e ∈ certRowsW_17_57_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c7 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 227), (17, 12, 1, 227), (17, 12, 2, 227), (17, 12, 3, 227), (17, 12, 4, 227),
   (17, 12, 5, 227), (17, 12, 6, 227), (17, 12, 7, 227), (17, 12, 8, 227), (17, 12, 9, 227),
   (17, 12, 10, 227), (17, 12, 11, 159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c8_pass :
    ∀ e ∈ certRowsW_17_57_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c8 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 166), (17, 13, 1, 166), (17, 13, 2, 166), (17, 13, 3, 166), (17, 13, 4, 166),
   (17, 13, 5, 166), (17, 13, 6, 166), (17, 13, 7, 166), (17, 13, 8, 166), (17, 13, 9, 166),
   (17, 13, 10, 166), (17, 13, 11, 166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c9_pass :
    ∀ e ∈ certRowsW_17_57_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c9 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 99)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c10_pass :
    ∀ e ∈ certRowsW_17_57_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c10 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 107), (17, 14, 1, 107), (17, 14, 2, 107), (17, 14, 3, 107), (17, 14, 4, 107),
   (17, 14, 5, 107), (17, 14, 6, 107), (17, 14, 7, 107), (17, 14, 8, 107), (17, 14, 9, 107),
   (17, 14, 10, 107), (17, 14, 11, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c11_pass :
    ∀ e ∈ certRowsW_17_57_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c11 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 83), (17, 14, 13, 38)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c12_pass :
    ∀ e ∈ certRowsW_17_57_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c12 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 7, 36), (17, 15, 8, 34), (17, 15, 9, 31), (17, 15, 10, 28), (17, 15, 11, 23),
   (17, 15, 12, 15), (17, 15, 13, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c13_pass :
    ∀ e ∈ certRowsW_17_57_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c13 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 513), (17, 6, 1, 513), (17, 6, 2, 513), (17, 6, 3, 513), (17, 6, 4, 513)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c0_pass :
    ∀ e ∈ certRowsW_17_63_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c0 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 482), (17, 7, 1, 482), (17, 7, 2, 482), (17, 7, 3, 482), (17, 7, 4, 482),
   (17, 7, 5, 482), (17, 7, 6, 385)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c1_pass :
    ∀ e ∈ certRowsW_17_63_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c1 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 442), (17, 8, 1, 442), (17, 8, 2, 442), (17, 8, 3, 442), (17, 8, 4, 442),
   (17, 8, 5, 442), (17, 8, 6, 442), (17, 8, 7, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c2_pass :
    ∀ e ∈ certRowsW_17_63_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c2 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 394), (17, 9, 1, 394), (17, 9, 2, 394), (17, 9, 3, 394), (17, 9, 4, 394),
   (17, 9, 5, 394), (17, 9, 6, 394), (17, 9, 7, 394), (17, 9, 8, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c3_pass :
    ∀ e ∈ certRowsW_17_63_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c3 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 341), (17, 10, 1, 341), (17, 10, 2, 341), (17, 10, 3, 341), (17, 10, 4, 341),
   (17, 10, 5, 341), (17, 10, 6, 341), (17, 10, 7, 341), (17, 10, 8, 341), (17, 10, 9, 266)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c4_pass :
    ∀ e ∈ certRowsW_17_63_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c4 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 284), (17, 11, 1, 284), (17, 11, 2, 284), (17, 11, 3, 284), (17, 11, 4, 284),
   (17, 11, 5, 284), (17, 11, 6, 284), (17, 11, 7, 284), (17, 11, 8, 284), (17, 11, 9, 284),
   (17, 11, 10, 213)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c5_pass :
    ∀ e ∈ certRowsW_17_63_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c5 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 224), (17, 12, 1, 224), (17, 12, 2, 224), (17, 12, 3, 224), (17, 12, 4, 224),
   (17, 12, 5, 224), (17, 12, 6, 224), (17, 12, 7, 224), (17, 12, 8, 224), (17, 12, 9, 224),
   (17, 12, 10, 224), (17, 12, 11, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c6_pass :
    ∀ e ∈ certRowsW_17_63_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c6 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 163), (17, 13, 1, 163), (17, 13, 2, 163), (17, 13, 3, 163), (17, 13, 4, 163),
   (17, 13, 5, 163), (17, 13, 6, 163), (17, 13, 7, 163), (17, 13, 8, 163), (17, 13, 9, 163),
   (17, 13, 10, 163), (17, 13, 11, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c7_pass :
    ∀ e ∈ certRowsW_17_63_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c7 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c8_pass :
    ∀ e ∈ certRowsW_17_63_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c8 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 105), (17, 14, 1, 105), (17, 14, 2, 105), (17, 14, 3, 105), (17, 14, 4, 105),
   (17, 14, 5, 105), (17, 14, 6, 105), (17, 14, 7, 105), (17, 14, 8, 105), (17, 14, 9, 105),
   (17, 14, 10, 105), (17, 14, 11, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c9_pass :
    ∀ e ∈ certRowsW_17_63_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c9 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 81), (17, 14, 13, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c10_pass :
    ∀ e ∈ certRowsW_17_63_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c10 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_63_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 6, 37), (17, 15, 7, 35), (17, 15, 8, 33), (17, 15, 9, 30), (17, 15, 13, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_63_16_c11_pass :
    ∀ e ∈ certRowsW_17_63_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c11 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 533), (17, 5, 1, 533), (17, 5, 2, 533), (17, 5, 3, 533)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c0_pass :
    ∀ e ∈ certRowsW_17_65_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c0 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 511), (17, 6, 1, 511), (17, 6, 2, 511), (17, 6, 3, 511), (17, 6, 4, 511),
   (17, 6, 5, 405)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c1_pass :
    ∀ e ∈ certRowsW_17_65_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c1 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 481), (17, 7, 1, 481), (17, 7, 2, 481), (17, 7, 3, 481), (17, 7, 4, 481),
   (17, 7, 5, 481), (17, 7, 6, 383)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c2_pass :
    ∀ e ∈ certRowsW_17_65_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c2 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 440), (17, 8, 1, 440), (17, 8, 2, 440), (17, 8, 3, 440), (17, 8, 4, 440),
   (17, 8, 5, 440), (17, 8, 6, 440), (17, 8, 7, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c3_pass :
    ∀ e ∈ certRowsW_17_65_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c3 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 393), (17, 9, 1, 393), (17, 9, 2, 393), (17, 9, 3, 393), (17, 9, 4, 393),
   (17, 9, 5, 393), (17, 9, 6, 393), (17, 9, 7, 393), (17, 9, 8, 312)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c4_pass :
    ∀ e ∈ certRowsW_17_65_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c4 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 340), (17, 10, 1, 340), (17, 10, 2, 340), (17, 10, 3, 340), (17, 10, 4, 340),
   (17, 10, 5, 340), (17, 10, 6, 340), (17, 10, 7, 340), (17, 10, 8, 340), (17, 10, 9, 265)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c5_pass :
    ∀ e ∈ certRowsW_17_65_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c5 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 283), (17, 11, 1, 283), (17, 11, 2, 283), (17, 11, 3, 283), (17, 11, 4, 283),
   (17, 11, 5, 283), (17, 11, 6, 283), (17, 11, 7, 283), (17, 11, 8, 283), (17, 11, 9, 283),
   (17, 11, 10, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c6_pass :
    ∀ e ∈ certRowsW_17_65_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c6 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 223), (17, 12, 1, 223), (17, 12, 2, 223), (17, 12, 3, 223), (17, 12, 4, 223),
   (17, 12, 5, 223), (17, 12, 6, 223), (17, 12, 7, 223), (17, 12, 8, 223), (17, 12, 9, 223),
   (17, 12, 10, 223), (17, 12, 11, 155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c7_pass :
    ∀ e ∈ certRowsW_17_65_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c7 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 162), (17, 13, 1, 162), (17, 13, 2, 162), (17, 13, 3, 162), (17, 13, 4, 162),
   (17, 13, 5, 162), (17, 13, 6, 162), (17, 13, 7, 162), (17, 13, 8, 162), (17, 13, 9, 162),
   (17, 13, 10, 162), (17, 13, 11, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c8_pass :
    ∀ e ∈ certRowsW_17_65_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c8 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 95)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c9_pass :
    ∀ e ∈ certRowsW_17_65_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c9 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 104), (17, 14, 1, 104), (17, 14, 2, 104), (17, 14, 3, 104), (17, 14, 4, 104),
   (17, 14, 5, 104), (17, 14, 6, 104), (17, 14, 7, 104), (17, 14, 8, 104), (17, 14, 9, 104),
   (17, 14, 10, 104), (17, 14, 11, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c10_pass :
    ∀ e ∈ certRowsW_17_65_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c10 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 80), (17, 14, 13, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c11_pass :
    ∀ e ∈ certRowsW_17_65_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c11 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 4, 37), (17, 15, 5, 37), (17, 15, 6, 36), (17, 15, 7, 34), (17, 15, 8, 32),
   (17, 15, 9, 29), (17, 15, 10, 26), (17, 15, 11, 21), (17, 15, 12, 13), (17, 15, 13, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c12_pass :
    ∀ e ∈ certRowsW_17_65_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c12 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 470), (17, 7, 1, 470), (17, 7, 2, 470), (17, 7, 3, 470), (17, 7, 4, 470),
   (17, 7, 5, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c0_pass :
    ∀ e ∈ certRowsW_17_81_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c0 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 431), (17, 8, 1, 431), (17, 8, 2, 431), (17, 8, 3, 431), (17, 8, 4, 431),
   (17, 8, 5, 431), (17, 8, 6, 431), (17, 8, 7, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c1_pass :
    ∀ e ∈ certRowsW_17_81_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c1 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 384), (17, 9, 1, 384), (17, 9, 2, 384), (17, 9, 3, 384), (17, 9, 4, 384),
   (17, 9, 5, 384), (17, 9, 6, 384), (17, 9, 7, 384), (17, 9, 8, 303)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c2_pass :
    ∀ e ∈ certRowsW_17_81_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c2 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 332), (17, 10, 1, 332), (17, 10, 2, 332), (17, 10, 3, 332), (17, 10, 4, 332),
   (17, 10, 5, 332), (17, 10, 6, 332), (17, 10, 7, 332), (17, 10, 8, 332), (17, 10, 9, 256)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c3_pass :
    ∀ e ∈ certRowsW_17_81_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c3 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 275), (17, 11, 1, 275), (17, 11, 2, 275), (17, 11, 3, 275), (17, 11, 4, 275),
   (17, 11, 5, 275), (17, 11, 6, 275), (17, 11, 7, 275), (17, 11, 8, 275), (17, 11, 9, 275),
   (17, 11, 10, 204)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c4_pass :
    ∀ e ∈ certRowsW_17_81_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c4 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 216), (17, 12, 1, 216), (17, 12, 2, 216), (17, 12, 3, 216), (17, 12, 4, 216),
   (17, 12, 5, 216), (17, 12, 6, 216), (17, 12, 7, 216), (17, 12, 8, 216), (17, 12, 9, 216),
   (17, 12, 10, 216), (17, 12, 11, 147)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c5_pass :
    ∀ e ∈ certRowsW_17_81_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c5 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 157), (17, 13, 1, 157), (17, 13, 2, 157), (17, 13, 3, 157), (17, 13, 4, 157),
   (17, 13, 5, 157), (17, 13, 6, 157), (17, 13, 7, 157), (17, 13, 8, 157), (17, 13, 9, 157),
   (17, 13, 10, 157), (17, 13, 11, 157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c6_pass :
    ∀ e ∈ certRowsW_17_81_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c6 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c7_pass :
    ∀ e ∈ certRowsW_17_81_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c7 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 100), (17, 14, 1, 100), (17, 14, 2, 100), (17, 14, 3, 100), (17, 14, 4, 100),
   (17, 14, 5, 100), (17, 14, 6, 100), (17, 14, 7, 100), (17, 14, 8, 100), (17, 14, 9, 100),
   (17, 14, 10, 100), (17, 14, 11, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c8_pass :
    ∀ e ∈ certRowsW_17_81_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c8 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 76), (17, 14, 13, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c9_pass :
    ∀ e ∈ certRowsW_17_81_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c9 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_81_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 36), (17, 15, 5, 35), (17, 15, 6, 33),
   (17, 15, 7, 32), (17, 15, 8, 29), (17, 15, 9, 26), (17, 15, 10, 23), (17, 15, 11, 17),
   (17, 15, 12, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_81_16_c10_pass :
    ∀ e ∈ certRowsW_17_81_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 81 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_81_16_c10 (by decide +kernel)
  rwa [show (((81 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((81 : ℚ) / 16) by norm_num] at h

def certRowsW_17_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 377), (17, 9, 1, 377), (17, 9, 2, 377), (17, 9, 3, 377), (17, 9, 4, 377),
   (17, 9, 5, 377), (17, 9, 6, 377), (17, 9, 7, 377)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c0_pass :
    ∀ e ∈ certRowsW_17_6_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 325), (17, 10, 1, 325), (17, 10, 2, 325), (17, 10, 3, 325), (17, 10, 4, 325),
   (17, 10, 5, 325), (17, 10, 6, 325), (17, 10, 7, 325), (17, 10, 8, 325), (17, 10, 9, 249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c1_pass :
    ∀ e ∈ certRowsW_17_6_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 270), (17, 11, 1, 270), (17, 11, 2, 270), (17, 11, 3, 270), (17, 11, 4, 270),
   (17, 11, 5, 270), (17, 11, 6, 270), (17, 11, 7, 270), (17, 11, 8, 270), (17, 11, 9, 270),
   (17, 11, 10, 197)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c2_pass :
    ∀ e ∈ certRowsW_17_6_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_6_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 212), (17, 12, 1, 212), (17, 12, 2, 212), (17, 12, 3, 212), (17, 12, 4, 212),
   (17, 12, 5, 212), (17, 12, 6, 212), (17, 12, 7, 212), (17, 12, 8, 212), (17, 12, 9, 212),
   (17, 12, 10, 212), (17, 12, 11, 142)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c3_pass :
    ∀ e ∈ certRowsW_17_6_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c3 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_6_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 153), (17, 13, 1, 153), (17, 13, 2, 153), (17, 13, 3, 153), (17, 13, 4, 153),
   (17, 13, 5, 153), (17, 13, 6, 153), (17, 13, 7, 153), (17, 13, 8, 153), (17, 13, 9, 153),
   (17, 13, 10, 153), (17, 13, 11, 153)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c4_pass :
    ∀ e ∈ certRowsW_17_6_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c4 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_6_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c5_pass :
    ∀ e ∈ certRowsW_17_6_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c5 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_6_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 97), (17, 14, 1, 97), (17, 14, 2, 97), (17, 14, 3, 97), (17, 14, 4, 97),
   (17, 14, 5, 97), (17, 14, 6, 97), (17, 14, 7, 97), (17, 14, 8, 97), (17, 14, 9, 97),
   (17, 14, 10, 97), (17, 14, 11, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c6_pass :
    ∀ e ∈ certRowsW_17_6_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c6 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_6_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 73), (17, 14, 13, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c7_pass :
    ∀ e ∈ certRowsW_17_6_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c7 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_6_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 1, 37), (17, 15, 2, 36), (17, 15, 3, 35), (17, 15, 4, 34), (17, 15, 5, 33),
   (17, 15, 6, 31), (17, 15, 7, 30), (17, 15, 8, 27), (17, 15, 9, 24), (17, 15, 10, 21),
   (17, 15, 11, 15), (17, 15, 12, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_6_1_c8_pass :
    ∀ e ∈ certRowsW_17_6_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c8 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c0_pass :
    ∀ e ∈ certRowsW_17_9_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 521), (17, 2, 1, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c1_pass :
    ∀ e ∈ certRowsW_17_9_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 544), (17, 3, 1, 544), (17, 3, 2, 393)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c2_pass :
    ∀ e ∈ certRowsW_17_9_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 546), (17, 4, 1, 546), (17, 4, 2, 546), (17, 4, 3, 416)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c3_pass :
    ∀ e ∈ certRowsW_17_9_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 532), (17, 5, 1, 532), (17, 5, 2, 532), (17, 5, 3, 532), (17, 5, 4, 418)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c4_pass :
    ∀ e ∈ certRowsW_17_9_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 505), (17, 6, 1, 505), (17, 6, 2, 505), (17, 6, 3, 505), (17, 6, 4, 505),
   (17, 6, 5, 404)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c5_pass :
    ∀ e ∈ certRowsW_17_9_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 469), (17, 7, 1, 469), (17, 7, 2, 469), (17, 7, 3, 469), (17, 7, 4, 469),
   (17, 7, 5, 469), (17, 7, 6, 377)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c6_pass :
    ∀ e ∈ certRowsW_17_9_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 425), (17, 8, 1, 425), (17, 8, 2, 425), (17, 8, 3, 425), (17, 8, 4, 425),
   (17, 8, 5, 425), (17, 8, 6, 425), (17, 8, 7, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c7_pass :
    ∀ e ∈ certRowsW_17_9_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 376), (17, 9, 1, 376), (17, 9, 2, 376), (17, 9, 3, 376), (17, 9, 4, 376),
   (17, 9, 5, 376), (17, 9, 6, 376), (17, 9, 7, 376), (17, 9, 8, 297)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c8_pass :
    ∀ e ∈ certRowsW_17_9_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 322), (17, 10, 1, 322), (17, 10, 2, 322), (17, 10, 3, 322), (17, 10, 4, 322),
   (17, 10, 5, 322), (17, 10, 6, 322), (17, 10, 7, 322), (17, 10, 8, 322), (17, 10, 9, 248)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c9_pass :
    ∀ e ∈ certRowsW_17_9_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 265), (17, 11, 1, 265), (17, 11, 2, 265), (17, 11, 3, 265), (17, 11, 4, 265),
   (17, 11, 5, 265), (17, 11, 6, 265), (17, 11, 7, 265), (17, 11, 8, 265), (17, 11, 9, 265),
   (17, 11, 10, 194)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c10_pass :
    ∀ e ∈ certRowsW_17_9_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 206), (17, 12, 1, 206), (17, 12, 2, 206), (17, 12, 3, 206), (17, 12, 4, 206),
   (17, 12, 5, 206), (17, 12, 6, 206), (17, 12, 7, 206), (17, 12, 8, 206), (17, 12, 9, 206),
   (17, 12, 10, 206), (17, 12, 11, 137)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c11_pass :
    ∀ e ∈ certRowsW_17_9_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 148), (17, 13, 1, 148), (17, 13, 2, 148), (17, 13, 3, 148), (17, 13, 4, 148),
   (17, 13, 5, 148), (17, 13, 6, 148), (17, 13, 7, 148), (17, 13, 8, 148), (17, 13, 9, 148),
   (17, 13, 10, 148), (17, 13, 11, 148)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c12_pass :
    ∀ e ∈ certRowsW_17_9_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c13_pass :
    ∀ e ∈ certRowsW_17_9_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 93), (17, 14, 1, 93), (17, 14, 2, 93), (17, 14, 3, 93), (17, 14, 4, 93),
   (17, 14, 5, 93), (17, 14, 6, 93), (17, 14, 7, 93), (17, 14, 8, 93), (17, 14, 9, 93),
   (17, 14, 10, 93), (17, 14, 11, 93)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c14_pass :
    ∀ e ∈ certRowsW_17_9_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 69), (17, 14, 13, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c15_pass :
    ∀ e ∈ certRowsW_17_9_1_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 36), (17, 15, 1, 35), (17, 15, 2, 34), (17, 15, 3, 33), (17, 15, 4, 32),
   (17, 15, 5, 31), (17, 15, 6, 29), (17, 15, 7, 27), (17, 15, 8, 25), (17, 15, 9, 22),
   (17, 15, 10, 18), (17, 15, 11, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c16_pass :
    ∀ e ∈ certRowsW_17_9_1_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c17_pass :
    ∀ e ∈ certRowsW_17_9_1_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c17 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certTableW_17_g0 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((25 : ℚ) / 16, certRowsW_17_25_16_c0),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c1),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c2),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c3),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c4),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c5),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c6),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c7),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c8),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c9),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c10),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c11),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c12),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c13),
  ((25 : ℚ) / 16, certRowsW_17_25_16_c14),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c2),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c3),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c4),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c5),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c6),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c7),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c8),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c9),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c10),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c11),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c12),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c13),
  ((13 : ℚ) / 8, certRowsW_17_13_8_c14),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c0),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c1)
]

theorem certTableW_17_g0_pass :
    ∀ p ∈ certTableW_17_g0, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_25_16_c0_pass e he
  · exact certRowsW_17_25_16_c1_pass e he
  · exact certRowsW_17_25_16_c2_pass e he
  · exact certRowsW_17_25_16_c3_pass e he
  · exact certRowsW_17_25_16_c4_pass e he
  · exact certRowsW_17_25_16_c5_pass e he
  · exact certRowsW_17_25_16_c6_pass e he
  · exact certRowsW_17_25_16_c7_pass e he
  · exact certRowsW_17_25_16_c8_pass e he
  · exact certRowsW_17_25_16_c9_pass e he
  · exact certRowsW_17_25_16_c10_pass e he
  · exact certRowsW_17_25_16_c11_pass e he
  · exact certRowsW_17_25_16_c12_pass e he
  · exact certRowsW_17_25_16_c13_pass e he
  · exact certRowsW_17_25_16_c14_pass e he
  · exact certRowsW_17_13_8_c0_pass e he
  · exact certRowsW_17_13_8_c1_pass e he
  · exact certRowsW_17_13_8_c2_pass e he
  · exact certRowsW_17_13_8_c3_pass e he
  · exact certRowsW_17_13_8_c4_pass e he
  · exact certRowsW_17_13_8_c5_pass e he
  · exact certRowsW_17_13_8_c6_pass e he
  · exact certRowsW_17_13_8_c7_pass e he
  · exact certRowsW_17_13_8_c8_pass e he
  · exact certRowsW_17_13_8_c9_pass e he
  · exact certRowsW_17_13_8_c10_pass e he
  · exact certRowsW_17_13_8_c11_pass e he
  · exact certRowsW_17_13_8_c12_pass e he
  · exact certRowsW_17_13_8_c13_pass e he
  · exact certRowsW_17_13_8_c14_pass e he
  · exact certRowsW_17_27_16_c0_pass e he
  · exact certRowsW_17_27_16_c1_pass e he

def certTableW_17_g1 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((27 : ℚ) / 16, certRowsW_17_27_16_c2),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c3),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c4),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c5),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c6),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c7),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c8),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c9),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c10),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c11),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c12),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c13),
  ((27 : ℚ) / 16, certRowsW_17_27_16_c14),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c0),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c1),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c2),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c3),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c4),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c5),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c6),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c7),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c8),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c9),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c10),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c11),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c12),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c13),
  ((7 : ℚ) / 4, certRowsW_17_7_4_c14),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c0),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c1),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c2),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c3)
]

theorem certTableW_17_g1_pass :
    ∀ p ∈ certTableW_17_g1, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_27_16_c2_pass e he
  · exact certRowsW_17_27_16_c3_pass e he
  · exact certRowsW_17_27_16_c4_pass e he
  · exact certRowsW_17_27_16_c5_pass e he
  · exact certRowsW_17_27_16_c6_pass e he
  · exact certRowsW_17_27_16_c7_pass e he
  · exact certRowsW_17_27_16_c8_pass e he
  · exact certRowsW_17_27_16_c9_pass e he
  · exact certRowsW_17_27_16_c10_pass e he
  · exact certRowsW_17_27_16_c11_pass e he
  · exact certRowsW_17_27_16_c12_pass e he
  · exact certRowsW_17_27_16_c13_pass e he
  · exact certRowsW_17_27_16_c14_pass e he
  · exact certRowsW_17_7_4_c0_pass e he
  · exact certRowsW_17_7_4_c1_pass e he
  · exact certRowsW_17_7_4_c2_pass e he
  · exact certRowsW_17_7_4_c3_pass e he
  · exact certRowsW_17_7_4_c4_pass e he
  · exact certRowsW_17_7_4_c5_pass e he
  · exact certRowsW_17_7_4_c6_pass e he
  · exact certRowsW_17_7_4_c7_pass e he
  · exact certRowsW_17_7_4_c8_pass e he
  · exact certRowsW_17_7_4_c9_pass e he
  · exact certRowsW_17_7_4_c10_pass e he
  · exact certRowsW_17_7_4_c11_pass e he
  · exact certRowsW_17_7_4_c12_pass e he
  · exact certRowsW_17_7_4_c13_pass e he
  · exact certRowsW_17_7_4_c14_pass e he
  · exact certRowsW_17_29_16_c0_pass e he
  · exact certRowsW_17_29_16_c1_pass e he
  · exact certRowsW_17_29_16_c2_pass e he
  · exact certRowsW_17_29_16_c3_pass e he

def certTableW_17_g2 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((29 : ℚ) / 16, certRowsW_17_29_16_c4),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c5),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c6),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c7),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c8),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c9),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c10),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c11),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c12),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c13),
  ((29 : ℚ) / 16, certRowsW_17_29_16_c14),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c2),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c3),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c4),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c5),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c6),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c7),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c8),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c9),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c10),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c11),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c12),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c13),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c0),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c1),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c2),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c3),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c4),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c5),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c6)
]

theorem certTableW_17_g2_pass :
    ∀ p ∈ certTableW_17_g2, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_29_16_c4_pass e he
  · exact certRowsW_17_29_16_c5_pass e he
  · exact certRowsW_17_29_16_c6_pass e he
  · exact certRowsW_17_29_16_c7_pass e he
  · exact certRowsW_17_29_16_c8_pass e he
  · exact certRowsW_17_29_16_c9_pass e he
  · exact certRowsW_17_29_16_c10_pass e he
  · exact certRowsW_17_29_16_c11_pass e he
  · exact certRowsW_17_29_16_c12_pass e he
  · exact certRowsW_17_29_16_c13_pass e he
  · exact certRowsW_17_29_16_c14_pass e he
  · exact certRowsW_17_15_8_c0_pass e he
  · exact certRowsW_17_15_8_c1_pass e he
  · exact certRowsW_17_15_8_c2_pass e he
  · exact certRowsW_17_15_8_c3_pass e he
  · exact certRowsW_17_15_8_c4_pass e he
  · exact certRowsW_17_15_8_c5_pass e he
  · exact certRowsW_17_15_8_c6_pass e he
  · exact certRowsW_17_15_8_c7_pass e he
  · exact certRowsW_17_15_8_c8_pass e he
  · exact certRowsW_17_15_8_c9_pass e he
  · exact certRowsW_17_15_8_c10_pass e he
  · exact certRowsW_17_15_8_c11_pass e he
  · exact certRowsW_17_15_8_c12_pass e he
  · exact certRowsW_17_15_8_c13_pass e he
  · exact certRowsW_17_31_16_c0_pass e he
  · exact certRowsW_17_31_16_c1_pass e he
  · exact certRowsW_17_31_16_c2_pass e he
  · exact certRowsW_17_31_16_c3_pass e he
  · exact certRowsW_17_31_16_c4_pass e he
  · exact certRowsW_17_31_16_c5_pass e he
  · exact certRowsW_17_31_16_c6_pass e he

def certTableW_17_g3 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((31 : ℚ) / 16, certRowsW_17_31_16_c7),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c8),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c9),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c10),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c11),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c12),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c13),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c14),
  ((2 : ℚ), certRowsW_17_2_1_c0),
  ((2 : ℚ), certRowsW_17_2_1_c1),
  ((2 : ℚ), certRowsW_17_2_1_c2),
  ((2 : ℚ), certRowsW_17_2_1_c3),
  ((2 : ℚ), certRowsW_17_2_1_c4),
  ((2 : ℚ), certRowsW_17_2_1_c5),
  ((2 : ℚ), certRowsW_17_2_1_c6),
  ((2 : ℚ), certRowsW_17_2_1_c7),
  ((2 : ℚ), certRowsW_17_2_1_c8),
  ((2 : ℚ), certRowsW_17_2_1_c9),
  ((2 : ℚ), certRowsW_17_2_1_c10),
  ((2 : ℚ), certRowsW_17_2_1_c11),
  ((2 : ℚ), certRowsW_17_2_1_c12),
  ((2 : ℚ), certRowsW_17_2_1_c13),
  ((2 : ℚ), certRowsW_17_2_1_c14),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c0),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c1),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c2),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c3),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c4),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c5),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c6),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c7),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c8)
]

theorem certTableW_17_g3_pass :
    ∀ p ∈ certTableW_17_g3, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_31_16_c7_pass e he
  · exact certRowsW_17_31_16_c8_pass e he
  · exact certRowsW_17_31_16_c9_pass e he
  · exact certRowsW_17_31_16_c10_pass e he
  · exact certRowsW_17_31_16_c11_pass e he
  · exact certRowsW_17_31_16_c12_pass e he
  · exact certRowsW_17_31_16_c13_pass e he
  · exact certRowsW_17_31_16_c14_pass e he
  · exact certRowsW_17_2_1_c0_pass e he
  · exact certRowsW_17_2_1_c1_pass e he
  · exact certRowsW_17_2_1_c2_pass e he
  · exact certRowsW_17_2_1_c3_pass e he
  · exact certRowsW_17_2_1_c4_pass e he
  · exact certRowsW_17_2_1_c5_pass e he
  · exact certRowsW_17_2_1_c6_pass e he
  · exact certRowsW_17_2_1_c7_pass e he
  · exact certRowsW_17_2_1_c8_pass e he
  · exact certRowsW_17_2_1_c9_pass e he
  · exact certRowsW_17_2_1_c10_pass e he
  · exact certRowsW_17_2_1_c11_pass e he
  · exact certRowsW_17_2_1_c12_pass e he
  · exact certRowsW_17_2_1_c13_pass e he
  · exact certRowsW_17_2_1_c14_pass e he
  · exact certRowsW_17_33_16_c0_pass e he
  · exact certRowsW_17_33_16_c1_pass e he
  · exact certRowsW_17_33_16_c2_pass e he
  · exact certRowsW_17_33_16_c3_pass e he
  · exact certRowsW_17_33_16_c4_pass e he
  · exact certRowsW_17_33_16_c5_pass e he
  · exact certRowsW_17_33_16_c6_pass e he
  · exact certRowsW_17_33_16_c7_pass e he
  · exact certRowsW_17_33_16_c8_pass e he

def certTableW_17_g4 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((33 : ℚ) / 16, certRowsW_17_33_16_c9),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c10),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c11),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c12),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c13),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c14),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c1),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c2),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c3),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c4),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c5),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c6),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c7),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c8),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c9),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c10),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c11),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c12),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c0),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c1),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c2),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c3),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c4),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c5),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c6),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c7),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c8),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c9),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c10),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c11),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c12)
]

theorem certTableW_17_g4_pass :
    ∀ p ∈ certTableW_17_g4, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_33_16_c9_pass e he
  · exact certRowsW_17_33_16_c10_pass e he
  · exact certRowsW_17_33_16_c11_pass e he
  · exact certRowsW_17_33_16_c12_pass e he
  · exact certRowsW_17_33_16_c13_pass e he
  · exact certRowsW_17_33_16_c14_pass e he
  · exact certRowsW_17_17_8_c0_pass e he
  · exact certRowsW_17_17_8_c1_pass e he
  · exact certRowsW_17_17_8_c2_pass e he
  · exact certRowsW_17_17_8_c3_pass e he
  · exact certRowsW_17_17_8_c4_pass e he
  · exact certRowsW_17_17_8_c5_pass e he
  · exact certRowsW_17_17_8_c6_pass e he
  · exact certRowsW_17_17_8_c7_pass e he
  · exact certRowsW_17_17_8_c8_pass e he
  · exact certRowsW_17_17_8_c9_pass e he
  · exact certRowsW_17_17_8_c10_pass e he
  · exact certRowsW_17_17_8_c11_pass e he
  · exact certRowsW_17_17_8_c12_pass e he
  · exact certRowsW_17_35_16_c0_pass e he
  · exact certRowsW_17_35_16_c1_pass e he
  · exact certRowsW_17_35_16_c2_pass e he
  · exact certRowsW_17_35_16_c3_pass e he
  · exact certRowsW_17_35_16_c4_pass e he
  · exact certRowsW_17_35_16_c5_pass e he
  · exact certRowsW_17_35_16_c6_pass e he
  · exact certRowsW_17_35_16_c7_pass e he
  · exact certRowsW_17_35_16_c8_pass e he
  · exact certRowsW_17_35_16_c9_pass e he
  · exact certRowsW_17_35_16_c10_pass e he
  · exact certRowsW_17_35_16_c11_pass e he
  · exact certRowsW_17_35_16_c12_pass e he

def certTableW_17_g5 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((35 : ℚ) / 16, certRowsW_17_35_16_c13),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c14),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c1),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c2),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c3),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c4),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c5),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c6),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c7),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c8),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c9),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c10),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c11),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c12),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c13),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c0),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c1),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c2),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c3),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c4),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c5),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c6),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c7),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c8),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c9),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c10),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c11),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c12),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c13),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c1)
]

theorem certTableW_17_g5_pass :
    ∀ p ∈ certTableW_17_g5, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_35_16_c13_pass e he
  · exact certRowsW_17_35_16_c14_pass e he
  · exact certRowsW_17_9_4_c0_pass e he
  · exact certRowsW_17_9_4_c1_pass e he
  · exact certRowsW_17_9_4_c2_pass e he
  · exact certRowsW_17_9_4_c3_pass e he
  · exact certRowsW_17_9_4_c4_pass e he
  · exact certRowsW_17_9_4_c5_pass e he
  · exact certRowsW_17_9_4_c6_pass e he
  · exact certRowsW_17_9_4_c7_pass e he
  · exact certRowsW_17_9_4_c8_pass e he
  · exact certRowsW_17_9_4_c9_pass e he
  · exact certRowsW_17_9_4_c10_pass e he
  · exact certRowsW_17_9_4_c11_pass e he
  · exact certRowsW_17_9_4_c12_pass e he
  · exact certRowsW_17_9_4_c13_pass e he
  · exact certRowsW_17_37_16_c0_pass e he
  · exact certRowsW_17_37_16_c1_pass e he
  · exact certRowsW_17_37_16_c2_pass e he
  · exact certRowsW_17_37_16_c3_pass e he
  · exact certRowsW_17_37_16_c4_pass e he
  · exact certRowsW_17_37_16_c5_pass e he
  · exact certRowsW_17_37_16_c6_pass e he
  · exact certRowsW_17_37_16_c7_pass e he
  · exact certRowsW_17_37_16_c8_pass e he
  · exact certRowsW_17_37_16_c9_pass e he
  · exact certRowsW_17_37_16_c10_pass e he
  · exact certRowsW_17_37_16_c11_pass e he
  · exact certRowsW_17_37_16_c12_pass e he
  · exact certRowsW_17_37_16_c13_pass e he
  · exact certRowsW_17_19_8_c0_pass e he
  · exact certRowsW_17_19_8_c1_pass e he

def certTableW_17_g6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((19 : ℚ) / 8, certRowsW_17_19_8_c2),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c3),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c4),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c5),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c6),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c7),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c8),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c9),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c10),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c11),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c12),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c13),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c0),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c1),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c2),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c3),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c4),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c5),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c6),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c7),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c8),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c9),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c10),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c2),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c3),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c4),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c5),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c6),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c7),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c8)
]

theorem certTableW_17_g6_pass :
    ∀ p ∈ certTableW_17_g6, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_19_8_c2_pass e he
  · exact certRowsW_17_19_8_c3_pass e he
  · exact certRowsW_17_19_8_c4_pass e he
  · exact certRowsW_17_19_8_c5_pass e he
  · exact certRowsW_17_19_8_c6_pass e he
  · exact certRowsW_17_19_8_c7_pass e he
  · exact certRowsW_17_19_8_c8_pass e he
  · exact certRowsW_17_19_8_c9_pass e he
  · exact certRowsW_17_19_8_c10_pass e he
  · exact certRowsW_17_19_8_c11_pass e he
  · exact certRowsW_17_19_8_c12_pass e he
  · exact certRowsW_17_19_8_c13_pass e he
  · exact certRowsW_17_39_16_c0_pass e he
  · exact certRowsW_17_39_16_c1_pass e he
  · exact certRowsW_17_39_16_c2_pass e he
  · exact certRowsW_17_39_16_c3_pass e he
  · exact certRowsW_17_39_16_c4_pass e he
  · exact certRowsW_17_39_16_c5_pass e he
  · exact certRowsW_17_39_16_c6_pass e he
  · exact certRowsW_17_39_16_c7_pass e he
  · exact certRowsW_17_39_16_c8_pass e he
  · exact certRowsW_17_39_16_c9_pass e he
  · exact certRowsW_17_39_16_c10_pass e he
  · exact certRowsW_17_5_2_c0_pass e he
  · exact certRowsW_17_5_2_c1_pass e he
  · exact certRowsW_17_5_2_c2_pass e he
  · exact certRowsW_17_5_2_c3_pass e he
  · exact certRowsW_17_5_2_c4_pass e he
  · exact certRowsW_17_5_2_c5_pass e he
  · exact certRowsW_17_5_2_c6_pass e he
  · exact certRowsW_17_5_2_c7_pass e he
  · exact certRowsW_17_5_2_c8_pass e he

def certTableW_17_g7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 2, certRowsW_17_5_2_c9),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c10),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c11),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c12),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c0),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c1),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c2),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c3),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c4),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c5),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c6),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c7),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c8),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c9),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c10),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c11),
  ((41 : ℚ) / 16, certRowsW_17_41_16_c12),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c0),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c1),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c2),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c3),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c4),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c5),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c6),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c7),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c8),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c9),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c10),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c3)
]

theorem certTableW_17_g7_pass :
    ∀ p ∈ certTableW_17_g7, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_5_2_c9_pass e he
  · exact certRowsW_17_5_2_c10_pass e he
  · exact certRowsW_17_5_2_c11_pass e he
  · exact certRowsW_17_5_2_c12_pass e he
  · exact certRowsW_17_41_16_c0_pass e he
  · exact certRowsW_17_41_16_c1_pass e he
  · exact certRowsW_17_41_16_c2_pass e he
  · exact certRowsW_17_41_16_c3_pass e he
  · exact certRowsW_17_41_16_c4_pass e he
  · exact certRowsW_17_41_16_c5_pass e he
  · exact certRowsW_17_41_16_c6_pass e he
  · exact certRowsW_17_41_16_c7_pass e he
  · exact certRowsW_17_41_16_c8_pass e he
  · exact certRowsW_17_41_16_c9_pass e he
  · exact certRowsW_17_41_16_c10_pass e he
  · exact certRowsW_17_41_16_c11_pass e he
  · exact certRowsW_17_41_16_c12_pass e he
  · exact certRowsW_17_21_8_c0_pass e he
  · exact certRowsW_17_21_8_c1_pass e he
  · exact certRowsW_17_21_8_c2_pass e he
  · exact certRowsW_17_21_8_c3_pass e he
  · exact certRowsW_17_21_8_c4_pass e he
  · exact certRowsW_17_21_8_c5_pass e he
  · exact certRowsW_17_21_8_c6_pass e he
  · exact certRowsW_17_21_8_c7_pass e he
  · exact certRowsW_17_21_8_c8_pass e he
  · exact certRowsW_17_21_8_c9_pass e he
  · exact certRowsW_17_21_8_c10_pass e he
  · exact certRowsW_17_43_16_c0_pass e he
  · exact certRowsW_17_43_16_c1_pass e he
  · exact certRowsW_17_43_16_c2_pass e he
  · exact certRowsW_17_43_16_c3_pass e he

def certTableW_17_g8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((43 : ℚ) / 16, certRowsW_17_43_16_c4),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c5),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c6),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c7),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c8),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c9),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c10),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c11),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c12),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c13),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c0),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c1),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c2),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c3),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c4),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c5),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c6),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c7),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c8),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c9),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c10),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c11),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c12),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c8)
]

theorem certTableW_17_g8_pass :
    ∀ p ∈ certTableW_17_g8, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_43_16_c4_pass e he
  · exact certRowsW_17_43_16_c5_pass e he
  · exact certRowsW_17_43_16_c6_pass e he
  · exact certRowsW_17_43_16_c7_pass e he
  · exact certRowsW_17_43_16_c8_pass e he
  · exact certRowsW_17_43_16_c9_pass e he
  · exact certRowsW_17_43_16_c10_pass e he
  · exact certRowsW_17_43_16_c11_pass e he
  · exact certRowsW_17_43_16_c12_pass e he
  · exact certRowsW_17_43_16_c13_pass e he
  · exact certRowsW_17_11_4_c0_pass e he
  · exact certRowsW_17_11_4_c1_pass e he
  · exact certRowsW_17_11_4_c2_pass e he
  · exact certRowsW_17_11_4_c3_pass e he
  · exact certRowsW_17_11_4_c4_pass e he
  · exact certRowsW_17_11_4_c5_pass e he
  · exact certRowsW_17_11_4_c6_pass e he
  · exact certRowsW_17_11_4_c7_pass e he
  · exact certRowsW_17_11_4_c8_pass e he
  · exact certRowsW_17_11_4_c9_pass e he
  · exact certRowsW_17_11_4_c10_pass e he
  · exact certRowsW_17_11_4_c11_pass e he
  · exact certRowsW_17_11_4_c12_pass e he
  · exact certRowsW_17_45_16_c0_pass e he
  · exact certRowsW_17_45_16_c1_pass e he
  · exact certRowsW_17_45_16_c2_pass e he
  · exact certRowsW_17_45_16_c3_pass e he
  · exact certRowsW_17_45_16_c4_pass e he
  · exact certRowsW_17_45_16_c5_pass e he
  · exact certRowsW_17_45_16_c6_pass e he
  · exact certRowsW_17_45_16_c7_pass e he
  · exact certRowsW_17_45_16_c8_pass e he

def certTableW_17_g9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((45 : ℚ) / 16, certRowsW_17_45_16_c9),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c10),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c11),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c1),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c2),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c3),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c4),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c5),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c6),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c7),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c8),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c9),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c10),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c11),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c12),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c0),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c1),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c2),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c3),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c4),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c5),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c6),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c7),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c8),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c9),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c10),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c11),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c12),
  ((3 : ℚ), certRowsW_17_3_1_c0),
  ((3 : ℚ), certRowsW_17_3_1_c1),
  ((3 : ℚ), certRowsW_17_3_1_c2)
]

theorem certTableW_17_g9_pass :
    ∀ p ∈ certTableW_17_g9, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_45_16_c9_pass e he
  · exact certRowsW_17_45_16_c10_pass e he
  · exact certRowsW_17_45_16_c11_pass e he
  · exact certRowsW_17_23_8_c0_pass e he
  · exact certRowsW_17_23_8_c1_pass e he
  · exact certRowsW_17_23_8_c2_pass e he
  · exact certRowsW_17_23_8_c3_pass e he
  · exact certRowsW_17_23_8_c4_pass e he
  · exact certRowsW_17_23_8_c5_pass e he
  · exact certRowsW_17_23_8_c6_pass e he
  · exact certRowsW_17_23_8_c7_pass e he
  · exact certRowsW_17_23_8_c8_pass e he
  · exact certRowsW_17_23_8_c9_pass e he
  · exact certRowsW_17_23_8_c10_pass e he
  · exact certRowsW_17_23_8_c11_pass e he
  · exact certRowsW_17_23_8_c12_pass e he
  · exact certRowsW_17_47_16_c0_pass e he
  · exact certRowsW_17_47_16_c1_pass e he
  · exact certRowsW_17_47_16_c2_pass e he
  · exact certRowsW_17_47_16_c3_pass e he
  · exact certRowsW_17_47_16_c4_pass e he
  · exact certRowsW_17_47_16_c5_pass e he
  · exact certRowsW_17_47_16_c6_pass e he
  · exact certRowsW_17_47_16_c7_pass e he
  · exact certRowsW_17_47_16_c8_pass e he
  · exact certRowsW_17_47_16_c9_pass e he
  · exact certRowsW_17_47_16_c10_pass e he
  · exact certRowsW_17_47_16_c11_pass e he
  · exact certRowsW_17_47_16_c12_pass e he
  · exact certRowsW_17_3_1_c0_pass e he
  · exact certRowsW_17_3_1_c1_pass e he
  · exact certRowsW_17_3_1_c2_pass e he

def certTableW_17_g10 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((3 : ℚ), certRowsW_17_3_1_c3),
  ((3 : ℚ), certRowsW_17_3_1_c4),
  ((3 : ℚ), certRowsW_17_3_1_c5),
  ((3 : ℚ), certRowsW_17_3_1_c6),
  ((3 : ℚ), certRowsW_17_3_1_c7),
  ((3 : ℚ), certRowsW_17_3_1_c8),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c0),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c1),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c2),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c3),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c4),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c5),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c6),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c7),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c8),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c9),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c10),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c11),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c12),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c13),
  ((49 : ℚ) / 16, certRowsW_17_49_16_c14),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c0),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c1),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c2),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c3),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c4),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c5),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c6),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c7),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c8),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c9),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c10)
]

theorem certTableW_17_g10_pass :
    ∀ p ∈ certTableW_17_g10, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_3_1_c3_pass e he
  · exact certRowsW_17_3_1_c4_pass e he
  · exact certRowsW_17_3_1_c5_pass e he
  · exact certRowsW_17_3_1_c6_pass e he
  · exact certRowsW_17_3_1_c7_pass e he
  · exact certRowsW_17_3_1_c8_pass e he
  · exact certRowsW_17_49_16_c0_pass e he
  · exact certRowsW_17_49_16_c1_pass e he
  · exact certRowsW_17_49_16_c2_pass e he
  · exact certRowsW_17_49_16_c3_pass e he
  · exact certRowsW_17_49_16_c4_pass e he
  · exact certRowsW_17_49_16_c5_pass e he
  · exact certRowsW_17_49_16_c6_pass e he
  · exact certRowsW_17_49_16_c7_pass e he
  · exact certRowsW_17_49_16_c8_pass e he
  · exact certRowsW_17_49_16_c9_pass e he
  · exact certRowsW_17_49_16_c10_pass e he
  · exact certRowsW_17_49_16_c11_pass e he
  · exact certRowsW_17_49_16_c12_pass e he
  · exact certRowsW_17_49_16_c13_pass e he
  · exact certRowsW_17_49_16_c14_pass e he
  · exact certRowsW_17_25_8_c0_pass e he
  · exact certRowsW_17_25_8_c1_pass e he
  · exact certRowsW_17_25_8_c2_pass e he
  · exact certRowsW_17_25_8_c3_pass e he
  · exact certRowsW_17_25_8_c4_pass e he
  · exact certRowsW_17_25_8_c5_pass e he
  · exact certRowsW_17_25_8_c6_pass e he
  · exact certRowsW_17_25_8_c7_pass e he
  · exact certRowsW_17_25_8_c8_pass e he
  · exact certRowsW_17_25_8_c9_pass e he
  · exact certRowsW_17_25_8_c10_pass e he

def certTableW_17_g11 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((25 : ℚ) / 8, certRowsW_17_25_8_c11),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c12),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c13),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c1),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c2),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c3),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c4),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c5),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c6),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c7),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c8),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c9),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c10),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c0),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c1),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c2),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c3),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c4),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c5),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c6),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c7),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c8),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c9),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c10),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c0),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c1),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c2),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c3),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c4),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c5),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c6)
]

theorem certTableW_17_g11_pass :
    ∀ p ∈ certTableW_17_g11, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_25_8_c11_pass e he
  · exact certRowsW_17_25_8_c12_pass e he
  · exact certRowsW_17_25_8_c13_pass e he
  · exact certRowsW_17_13_4_c0_pass e he
  · exact certRowsW_17_13_4_c1_pass e he
  · exact certRowsW_17_13_4_c2_pass e he
  · exact certRowsW_17_13_4_c3_pass e he
  · exact certRowsW_17_13_4_c4_pass e he
  · exact certRowsW_17_13_4_c5_pass e he
  · exact certRowsW_17_13_4_c6_pass e he
  · exact certRowsW_17_13_4_c7_pass e he
  · exact certRowsW_17_13_4_c8_pass e he
  · exact certRowsW_17_13_4_c9_pass e he
  · exact certRowsW_17_13_4_c10_pass e he
  · exact certRowsW_17_53_16_c0_pass e he
  · exact certRowsW_17_53_16_c1_pass e he
  · exact certRowsW_17_53_16_c2_pass e he
  · exact certRowsW_17_53_16_c3_pass e he
  · exact certRowsW_17_53_16_c4_pass e he
  · exact certRowsW_17_53_16_c5_pass e he
  · exact certRowsW_17_53_16_c6_pass e he
  · exact certRowsW_17_53_16_c7_pass e he
  · exact certRowsW_17_53_16_c8_pass e he
  · exact certRowsW_17_53_16_c9_pass e he
  · exact certRowsW_17_53_16_c10_pass e he
  · exact certRowsW_17_27_8_c0_pass e he
  · exact certRowsW_17_27_8_c1_pass e he
  · exact certRowsW_17_27_8_c2_pass e he
  · exact certRowsW_17_27_8_c3_pass e he
  · exact certRowsW_17_27_8_c4_pass e he
  · exact certRowsW_17_27_8_c5_pass e he
  · exact certRowsW_17_27_8_c6_pass e he

def certTableW_17_g12 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((27 : ℚ) / 8, certRowsW_17_27_8_c7),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c8),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c9),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c10),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c0),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c1),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c2),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c3),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c4),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c5),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c6),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c7),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c8),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c9),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c10),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c11),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c0),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c1),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c2),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c3),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c4),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c5),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c6),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c7),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c8),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c9),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c10),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c11),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c12),
  ((57 : ℚ) / 16, certRowsW_17_57_16_c13),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c0),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c1)
]

theorem certTableW_17_g12_pass :
    ∀ p ∈ certTableW_17_g12, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_27_8_c7_pass e he
  · exact certRowsW_17_27_8_c8_pass e he
  · exact certRowsW_17_27_8_c9_pass e he
  · exact certRowsW_17_27_8_c10_pass e he
  · exact certRowsW_17_55_16_c0_pass e he
  · exact certRowsW_17_55_16_c1_pass e he
  · exact certRowsW_17_55_16_c2_pass e he
  · exact certRowsW_17_55_16_c3_pass e he
  · exact certRowsW_17_55_16_c4_pass e he
  · exact certRowsW_17_55_16_c5_pass e he
  · exact certRowsW_17_55_16_c6_pass e he
  · exact certRowsW_17_55_16_c7_pass e he
  · exact certRowsW_17_55_16_c8_pass e he
  · exact certRowsW_17_55_16_c9_pass e he
  · exact certRowsW_17_55_16_c10_pass e he
  · exact certRowsW_17_55_16_c11_pass e he
  · exact certRowsW_17_57_16_c0_pass e he
  · exact certRowsW_17_57_16_c1_pass e he
  · exact certRowsW_17_57_16_c2_pass e he
  · exact certRowsW_17_57_16_c3_pass e he
  · exact certRowsW_17_57_16_c4_pass e he
  · exact certRowsW_17_57_16_c5_pass e he
  · exact certRowsW_17_57_16_c6_pass e he
  · exact certRowsW_17_57_16_c7_pass e he
  · exact certRowsW_17_57_16_c8_pass e he
  · exact certRowsW_17_57_16_c9_pass e he
  · exact certRowsW_17_57_16_c10_pass e he
  · exact certRowsW_17_57_16_c11_pass e he
  · exact certRowsW_17_57_16_c12_pass e he
  · exact certRowsW_17_57_16_c13_pass e he
  · exact certRowsW_17_63_16_c0_pass e he
  · exact certRowsW_17_63_16_c1_pass e he

def certTableW_17_g13 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((63 : ℚ) / 16, certRowsW_17_63_16_c2),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c3),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c4),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c5),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c6),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c7),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c8),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c9),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c10),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c11),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c0),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c1),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c2),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c3),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c4),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c5),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c6),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c7),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c8),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c9),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c10),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c11),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c12),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c0),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c1),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c2),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c3),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c4),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c5),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c6),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c7),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c8)
]

theorem certTableW_17_g13_pass :
    ∀ p ∈ certTableW_17_g13, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_63_16_c2_pass e he
  · exact certRowsW_17_63_16_c3_pass e he
  · exact certRowsW_17_63_16_c4_pass e he
  · exact certRowsW_17_63_16_c5_pass e he
  · exact certRowsW_17_63_16_c6_pass e he
  · exact certRowsW_17_63_16_c7_pass e he
  · exact certRowsW_17_63_16_c8_pass e he
  · exact certRowsW_17_63_16_c9_pass e he
  · exact certRowsW_17_63_16_c10_pass e he
  · exact certRowsW_17_63_16_c11_pass e he
  · exact certRowsW_17_65_16_c0_pass e he
  · exact certRowsW_17_65_16_c1_pass e he
  · exact certRowsW_17_65_16_c2_pass e he
  · exact certRowsW_17_65_16_c3_pass e he
  · exact certRowsW_17_65_16_c4_pass e he
  · exact certRowsW_17_65_16_c5_pass e he
  · exact certRowsW_17_65_16_c6_pass e he
  · exact certRowsW_17_65_16_c7_pass e he
  · exact certRowsW_17_65_16_c8_pass e he
  · exact certRowsW_17_65_16_c9_pass e he
  · exact certRowsW_17_65_16_c10_pass e he
  · exact certRowsW_17_65_16_c11_pass e he
  · exact certRowsW_17_65_16_c12_pass e he
  · exact certRowsW_17_81_16_c0_pass e he
  · exact certRowsW_17_81_16_c1_pass e he
  · exact certRowsW_17_81_16_c2_pass e he
  · exact certRowsW_17_81_16_c3_pass e he
  · exact certRowsW_17_81_16_c4_pass e he
  · exact certRowsW_17_81_16_c5_pass e he
  · exact certRowsW_17_81_16_c6_pass e he
  · exact certRowsW_17_81_16_c7_pass e he
  · exact certRowsW_17_81_16_c8_pass e he

def certTableW_17_g14 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((81 : ℚ) / 16, certRowsW_17_81_16_c9),
  ((81 : ℚ) / 16, certRowsW_17_81_16_c10),
  ((6 : ℚ), certRowsW_17_6_1_c0),
  ((6 : ℚ), certRowsW_17_6_1_c1),
  ((6 : ℚ), certRowsW_17_6_1_c2),
  ((6 : ℚ), certRowsW_17_6_1_c3),
  ((6 : ℚ), certRowsW_17_6_1_c4),
  ((6 : ℚ), certRowsW_17_6_1_c5),
  ((6 : ℚ), certRowsW_17_6_1_c6),
  ((6 : ℚ), certRowsW_17_6_1_c7),
  ((6 : ℚ), certRowsW_17_6_1_c8),
  ((9 : ℚ), certRowsW_17_9_1_c0),
  ((9 : ℚ), certRowsW_17_9_1_c1),
  ((9 : ℚ), certRowsW_17_9_1_c2),
  ((9 : ℚ), certRowsW_17_9_1_c3),
  ((9 : ℚ), certRowsW_17_9_1_c4),
  ((9 : ℚ), certRowsW_17_9_1_c5),
  ((9 : ℚ), certRowsW_17_9_1_c6),
  ((9 : ℚ), certRowsW_17_9_1_c7),
  ((9 : ℚ), certRowsW_17_9_1_c8),
  ((9 : ℚ), certRowsW_17_9_1_c9),
  ((9 : ℚ), certRowsW_17_9_1_c10),
  ((9 : ℚ), certRowsW_17_9_1_c11),
  ((9 : ℚ), certRowsW_17_9_1_c12),
  ((9 : ℚ), certRowsW_17_9_1_c13),
  ((9 : ℚ), certRowsW_17_9_1_c14),
  ((9 : ℚ), certRowsW_17_9_1_c15),
  ((9 : ℚ), certRowsW_17_9_1_c16),
  ((9 : ℚ), certRowsW_17_9_1_c17)
]

theorem certTableW_17_g14_pass :
    ∀ p ∈ certTableW_17_g14, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_81_16_c9_pass e he
  · exact certRowsW_17_81_16_c10_pass e he
  · exact certRowsW_17_6_1_c0_pass e he
  · exact certRowsW_17_6_1_c1_pass e he
  · exact certRowsW_17_6_1_c2_pass e he
  · exact certRowsW_17_6_1_c3_pass e he
  · exact certRowsW_17_6_1_c4_pass e he
  · exact certRowsW_17_6_1_c5_pass e he
  · exact certRowsW_17_6_1_c6_pass e he
  · exact certRowsW_17_6_1_c7_pass e he
  · exact certRowsW_17_6_1_c8_pass e he
  · exact certRowsW_17_9_1_c0_pass e he
  · exact certRowsW_17_9_1_c1_pass e he
  · exact certRowsW_17_9_1_c2_pass e he
  · exact certRowsW_17_9_1_c3_pass e he
  · exact certRowsW_17_9_1_c4_pass e he
  · exact certRowsW_17_9_1_c5_pass e he
  · exact certRowsW_17_9_1_c6_pass e he
  · exact certRowsW_17_9_1_c7_pass e he
  · exact certRowsW_17_9_1_c8_pass e he
  · exact certRowsW_17_9_1_c9_pass e he
  · exact certRowsW_17_9_1_c10_pass e he
  · exact certRowsW_17_9_1_c11_pass e he
  · exact certRowsW_17_9_1_c12_pass e he
  · exact certRowsW_17_9_1_c13_pass e he
  · exact certRowsW_17_9_1_c14_pass e he
  · exact certRowsW_17_9_1_c15_pass e he
  · exact certRowsW_17_9_1_c16_pass e he
  · exact certRowsW_17_9_1_c17_pass e he

def certTableW_17 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) :=
  certTableW_17_g0 ++ (certTableW_17_g1 ++ (certTableW_17_g2 ++ (certTableW_17_g3 ++ (certTableW_17_g4 ++ (certTableW_17_g5 ++ (certTableW_17_g6 ++ (certTableW_17_g7 ++ (certTableW_17_g8 ++ (certTableW_17_g9 ++ (certTableW_17_g10 ++ (certTableW_17_g11 ++ (certTableW_17_g12 ++ (certTableW_17_g13 ++ (certTableW_17_g14))))))))))))))

theorem certTableW_17_pass :
    ∀ p ∈ certTableW_17, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  unfold certTableW_17 at hp
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g0_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g1_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g2_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g3_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g4_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g5_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g6_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g7_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g8_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g9_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g10_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g11_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g12_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g13_pass p hp_g e he
  exact certTableW_17_g14_pass p hp e he

/-! ## Per-Slice Tables (`n = 17`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 25/16`, `M = 512`. -/
def tableRppW_17_25_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 560), (17, 3, 1, 560),
   (17, 3, 2, 393), (17, 4, 0, 577), (17, 4, 1, 577), (17, 4, 2, 577), (17, 4, 3, 432),
   (17, 5, 0, 573), (17, 5, 1, 573), (17, 5, 2, 573), (17, 5, 3, 573), (17, 5, 4, 449),
   (17, 6, 0, 555), (17, 6, 1, 555), (17, 6, 2, 555), (17, 6, 3, 555), (17, 6, 4, 555),
   (17, 6, 5, 445), (17, 7, 0, 523), (17, 7, 1, 523), (17, 7, 2, 523), (17, 7, 3, 523),
   (17, 7, 4, 523), (17, 7, 5, 523), (17, 7, 6, 427), (17, 8, 0, 482), (17, 8, 1, 482),
   (17, 8, 2, 482), (17, 8, 3, 482), (17, 8, 4, 482), (17, 8, 5, 482), (17, 8, 6, 482),
   (17, 8, 7, 395), (17, 9, 0, 433), (17, 9, 1, 433), (17, 9, 2, 433), (17, 9, 3, 433),
   (17, 9, 4, 433), (17, 9, 5, 433), (17, 9, 6, 433), (17, 9, 7, 433), (17, 9, 8, 354),
   (17, 10, 0, 378), (17, 10, 1, 378), (17, 10, 2, 378), (17, 10, 3, 378), (17, 10, 4, 378),
   (17, 10, 5, 378), (17, 10, 6, 378), (17, 10, 7, 378), (17, 10, 8, 378), (17, 10, 9, 305),
   (17, 11, 0, 318), (17, 11, 1, 318), (17, 11, 2, 318), (17, 11, 3, 318), (17, 11, 4, 318),
   (17, 11, 5, 318), (17, 11, 6, 318), (17, 11, 7, 318), (17, 11, 8, 318), (17, 11, 9, 318),
   (17, 11, 10, 250), (17, 12, 0, 254), (17, 12, 1, 254), (17, 12, 2, 254), (17, 12, 3, 254),
   (17, 12, 4, 254), (17, 12, 5, 254), (17, 12, 6, 254), (17, 12, 7, 254), (17, 12, 8, 254),
   (17, 12, 9, 254), (17, 12, 10, 254), (17, 12, 11, 190), (17, 13, 0, 190), (17, 13, 1, 190),
   (17, 13, 2, 190), (17, 13, 3, 190), (17, 13, 4, 190), (17, 13, 5, 190), (17, 13, 6, 190),
   (17, 13, 7, 190), (17, 13, 8, 190), (17, 13, 9, 190), (17, 13, 10, 190), (17, 13, 11, 190),
   (17, 13, 12, 126), (17, 14, 0, 126), (17, 14, 1, 126), (17, 14, 2, 126), (17, 14, 3, 126),
   (17, 14, 4, 126), (17, 14, 5, 126), (17, 14, 6, 126), (17, 14, 7, 126), (17, 14, 8, 126),
   (17, 14, 9, 126), (17, 14, 10, 126), (17, 14, 11, 126), (17, 14, 12, 104), (17, 14, 13, 62),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 37), (17, 15, 12, 32), (17, 15, 13, 21)]

theorem tableRppW_17_25_16_pass :
    ∀ e ∈ tableRppW_17_25_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 13/8`, `M = 512`. -/
def tableRppW_17_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 558), (17, 3, 1, 558),
   (17, 3, 2, 393), (17, 4, 0, 575), (17, 4, 1, 575), (17, 4, 2, 575), (17, 4, 3, 430),
   (17, 5, 0, 572), (17, 5, 1, 572), (17, 5, 2, 572), (17, 5, 3, 572), (17, 5, 4, 447),
   (17, 6, 0, 553), (17, 6, 1, 553), (17, 6, 2, 553), (17, 6, 3, 553), (17, 6, 4, 553),
   (17, 6, 5, 444), (17, 7, 0, 522), (17, 7, 1, 522), (17, 7, 2, 522), (17, 7, 3, 522),
   (17, 7, 4, 522), (17, 7, 5, 522), (17, 7, 6, 425), (17, 8, 0, 481), (17, 8, 1, 481),
   (17, 8, 2, 481), (17, 8, 3, 481), (17, 8, 4, 481), (17, 8, 5, 481), (17, 8, 6, 481),
   (17, 8, 7, 394), (17, 9, 0, 432), (17, 9, 1, 432), (17, 9, 2, 432), (17, 9, 3, 432),
   (17, 9, 4, 432), (17, 9, 5, 432), (17, 9, 6, 432), (17, 9, 7, 432), (17, 9, 8, 353),
   (17, 10, 0, 376), (17, 10, 1, 376), (17, 10, 2, 376), (17, 10, 3, 376), (17, 10, 4, 376),
   (17, 10, 5, 376), (17, 10, 6, 376), (17, 10, 7, 376), (17, 10, 8, 376), (17, 10, 9, 304),
   (17, 11, 0, 316), (17, 11, 1, 316), (17, 11, 2, 316), (17, 11, 3, 316), (17, 11, 4, 316),
   (17, 11, 5, 316), (17, 11, 6, 316), (17, 11, 7, 316), (17, 11, 8, 316), (17, 11, 9, 316),
   (17, 11, 10, 248), (17, 12, 0, 253), (17, 12, 1, 253), (17, 12, 2, 253), (17, 12, 3, 253),
   (17, 12, 4, 253), (17, 12, 5, 253), (17, 12, 6, 253), (17, 12, 7, 253), (17, 12, 8, 253),
   (17, 12, 9, 253), (17, 12, 10, 253), (17, 12, 11, 188), (17, 13, 0, 189), (17, 13, 1, 189),
   (17, 13, 2, 189), (17, 13, 3, 189), (17, 13, 4, 189), (17, 13, 5, 189), (17, 13, 6, 189),
   (17, 13, 7, 189), (17, 13, 8, 189), (17, 13, 9, 189), (17, 13, 10, 189), (17, 13, 11, 189),
   (17, 13, 12, 125), (17, 14, 0, 125), (17, 14, 1, 125), (17, 14, 2, 125), (17, 14, 3, 125),
   (17, 14, 4, 125), (17, 14, 5, 125), (17, 14, 6, 125), (17, 14, 7, 125), (17, 14, 8, 125),
   (17, 14, 9, 125), (17, 14, 10, 125), (17, 14, 11, 125), (17, 14, 12, 103), (17, 14, 13, 61),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 37), (17, 15, 12, 31), (17, 15, 13, 20)]

theorem tableRppW_17_13_8_pass :
    ∀ e ∈ tableRppW_17_13_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 27/16`, `M = 512`. -/
def tableRppW_17_27_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 557), (17, 3, 1, 557),
   (17, 3, 2, 393), (17, 4, 0, 574), (17, 4, 1, 574), (17, 4, 2, 574), (17, 4, 3, 429),
   (17, 5, 0, 570), (17, 5, 1, 570), (17, 5, 2, 570), (17, 5, 3, 570), (17, 5, 4, 446),
   (17, 6, 0, 552), (17, 6, 1, 552), (17, 6, 2, 552), (17, 6, 3, 552), (17, 6, 4, 552),
   (17, 6, 5, 442), (17, 7, 0, 520), (17, 7, 1, 520), (17, 7, 2, 520), (17, 7, 3, 520),
   (17, 7, 4, 520), (17, 7, 5, 520), (17, 7, 6, 424), (17, 8, 0, 479), (17, 8, 1, 479),
   (17, 8, 2, 479), (17, 8, 3, 479), (17, 8, 4, 479), (17, 8, 5, 479), (17, 8, 6, 479),
   (17, 8, 7, 392), (17, 9, 0, 430), (17, 9, 1, 430), (17, 9, 2, 430), (17, 9, 3, 430),
   (17, 9, 4, 430), (17, 9, 5, 430), (17, 9, 6, 430), (17, 9, 7, 430), (17, 9, 8, 351),
   (17, 10, 0, 375), (17, 10, 1, 375), (17, 10, 2, 375), (17, 10, 3, 375), (17, 10, 4, 375),
   (17, 10, 5, 375), (17, 10, 6, 375), (17, 10, 7, 375), (17, 10, 8, 375), (17, 10, 9, 302),
   (17, 11, 0, 315), (17, 11, 1, 315), (17, 11, 2, 315), (17, 11, 3, 315), (17, 11, 4, 315),
   (17, 11, 5, 315), (17, 11, 6, 315), (17, 11, 7, 315), (17, 11, 8, 315), (17, 11, 9, 315),
   (17, 11, 10, 247), (17, 12, 0, 252), (17, 12, 1, 252), (17, 12, 2, 252), (17, 12, 3, 252),
   (17, 12, 4, 252), (17, 12, 5, 252), (17, 12, 6, 252), (17, 12, 7, 252), (17, 12, 8, 252),
   (17, 12, 9, 252), (17, 12, 10, 252), (17, 12, 11, 187), (17, 13, 0, 187), (17, 13, 1, 187),
   (17, 13, 2, 187), (17, 13, 3, 187), (17, 13, 4, 187), (17, 13, 5, 187), (17, 13, 6, 187),
   (17, 13, 7, 187), (17, 13, 8, 187), (17, 13, 9, 187), (17, 13, 10, 187), (17, 13, 11, 187),
   (17, 13, 12, 124), (17, 14, 0, 124), (17, 14, 1, 124), (17, 14, 2, 124), (17, 14, 3, 124),
   (17, 14, 4, 124), (17, 14, 5, 124), (17, 14, 6, 124), (17, 14, 7, 124), (17, 14, 8, 124),
   (17, 14, 9, 124), (17, 14, 10, 124), (17, 14, 11, 124), (17, 14, 12, 102), (17, 14, 13, 59),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 37), (17, 15, 12, 30), (17, 15, 13, 19)]

theorem tableRppW_17_27_16_pass :
    ∀ e ∈ tableRppW_17_27_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 7/4`, `M = 512`. -/
def tableRppW_17_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 556), (17, 3, 1, 556),
   (17, 3, 2, 393), (17, 4, 0, 572), (17, 4, 1, 572), (17, 4, 2, 572), (17, 4, 3, 428),
   (17, 5, 0, 569), (17, 5, 1, 569), (17, 5, 2, 569), (17, 5, 3, 569), (17, 5, 4, 444),
   (17, 6, 0, 550), (17, 6, 1, 550), (17, 6, 2, 550), (17, 6, 3, 550), (17, 6, 4, 550),
   (17, 6, 5, 441), (17, 7, 0, 519), (17, 7, 1, 519), (17, 7, 2, 519), (17, 7, 3, 519),
   (17, 7, 4, 519), (17, 7, 5, 519), (17, 7, 6, 422), (17, 8, 0, 478), (17, 8, 1, 478),
   (17, 8, 2, 478), (17, 8, 3, 478), (17, 8, 4, 478), (17, 8, 5, 478), (17, 8, 6, 478),
   (17, 8, 7, 391), (17, 9, 0, 429), (17, 9, 1, 429), (17, 9, 2, 429), (17, 9, 3, 429),
   (17, 9, 4, 429), (17, 9, 5, 429), (17, 9, 6, 429), (17, 9, 7, 429), (17, 9, 8, 350),
   (17, 10, 0, 373), (17, 10, 1, 373), (17, 10, 2, 373), (17, 10, 3, 373), (17, 10, 4, 373),
   (17, 10, 5, 373), (17, 10, 6, 373), (17, 10, 7, 373), (17, 10, 8, 373), (17, 10, 9, 301),
   (17, 11, 0, 314), (17, 11, 1, 314), (17, 11, 2, 314), (17, 11, 3, 314), (17, 11, 4, 314),
   (17, 11, 5, 314), (17, 11, 6, 314), (17, 11, 7, 314), (17, 11, 8, 314), (17, 11, 9, 314),
   (17, 11, 10, 245), (17, 12, 0, 251), (17, 12, 1, 251), (17, 12, 2, 251), (17, 12, 3, 251),
   (17, 12, 4, 251), (17, 12, 5, 251), (17, 12, 6, 251), (17, 12, 7, 251), (17, 12, 8, 251),
   (17, 12, 9, 251), (17, 12, 10, 251), (17, 12, 11, 186), (17, 13, 0, 186), (17, 13, 1, 186),
   (17, 13, 2, 186), (17, 13, 3, 186), (17, 13, 4, 186), (17, 13, 5, 186), (17, 13, 6, 186),
   (17, 13, 7, 186), (17, 13, 8, 186), (17, 13, 9, 186), (17, 13, 10, 186), (17, 13, 11, 186),
   (17, 13, 12, 123), (17, 14, 0, 123), (17, 14, 1, 123), (17, 14, 2, 123), (17, 14, 3, 123),
   (17, 14, 4, 123), (17, 14, 5, 123), (17, 14, 6, 123), (17, 14, 7, 123), (17, 14, 8, 123),
   (17, 14, 9, 123), (17, 14, 10, 123), (17, 14, 11, 123), (17, 14, 12, 101), (17, 14, 13, 58),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 36), (17, 15, 12, 29), (17, 15, 13, 18)]

theorem tableRppW_17_7_4_pass :
    ∀ e ∈ tableRppW_17_7_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 29/16`, `M = 512`. -/
def tableRppW_17_29_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 554), (17, 3, 1, 554),
   (17, 3, 2, 393), (17, 4, 0, 571), (17, 4, 1, 571), (17, 4, 2, 571), (17, 4, 3, 426),
   (17, 5, 0, 568), (17, 5, 1, 568), (17, 5, 2, 568), (17, 5, 3, 568), (17, 5, 4, 443),
   (17, 6, 0, 549), (17, 6, 1, 549), (17, 6, 2, 549), (17, 6, 3, 549), (17, 6, 4, 549),
   (17, 6, 5, 440), (17, 7, 0, 517), (17, 7, 1, 517), (17, 7, 2, 517), (17, 7, 3, 517),
   (17, 7, 4, 517), (17, 7, 5, 517), (17, 7, 6, 421), (17, 8, 0, 476), (17, 8, 1, 476),
   (17, 8, 2, 476), (17, 8, 3, 476), (17, 8, 4, 476), (17, 8, 5, 476), (17, 8, 6, 476),
   (17, 8, 7, 389), (17, 9, 0, 427), (17, 9, 1, 427), (17, 9, 2, 427), (17, 9, 3, 427),
   (17, 9, 4, 427), (17, 9, 5, 427), (17, 9, 6, 427), (17, 9, 7, 427), (17, 9, 8, 348),
   (17, 10, 0, 372), (17, 10, 1, 372), (17, 10, 2, 372), (17, 10, 3, 372), (17, 10, 4, 372),
   (17, 10, 5, 372), (17, 10, 6, 372), (17, 10, 7, 372), (17, 10, 8, 372), (17, 10, 9, 299),
   (17, 11, 0, 312), (17, 11, 1, 312), (17, 11, 2, 312), (17, 11, 3, 312), (17, 11, 4, 312),
   (17, 11, 5, 312), (17, 11, 6, 312), (17, 11, 7, 312), (17, 11, 8, 312), (17, 11, 9, 312),
   (17, 11, 10, 244), (17, 12, 0, 249), (17, 12, 1, 249), (17, 12, 2, 249), (17, 12, 3, 249),
   (17, 12, 4, 249), (17, 12, 5, 249), (17, 12, 6, 249), (17, 12, 7, 249), (17, 12, 8, 249),
   (17, 12, 9, 249), (17, 12, 10, 249), (17, 12, 11, 184), (17, 13, 0, 185), (17, 13, 1, 185),
   (17, 13, 2, 185), (17, 13, 3, 185), (17, 13, 4, 185), (17, 13, 5, 185), (17, 13, 6, 185),
   (17, 13, 7, 185), (17, 13, 8, 185), (17, 13, 9, 185), (17, 13, 10, 185), (17, 13, 11, 185),
   (17, 13, 12, 121), (17, 14, 0, 122), (17, 14, 1, 122), (17, 14, 2, 122), (17, 14, 3, 122),
   (17, 14, 4, 122), (17, 14, 5, 122), (17, 14, 6, 122), (17, 14, 7, 122), (17, 14, 8, 122),
   (17, 14, 9, 122), (17, 14, 10, 122), (17, 14, 11, 122), (17, 14, 12, 100), (17, 14, 13, 57),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 36), (17, 15, 12, 29), (17, 15, 13, 17)]

theorem tableRppW_17_29_16_pass :
    ∀ e ∈ tableRppW_17_29_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 15/8`, `M = 512`. -/
def tableRppW_17_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 553), (17, 3, 1, 553),
   (17, 3, 2, 393), (17, 4, 0, 569), (17, 4, 1, 569), (17, 4, 2, 569), (17, 4, 3, 425),
   (17, 5, 0, 566), (17, 5, 1, 566), (17, 5, 2, 566), (17, 5, 3, 566), (17, 5, 4, 441),
   (17, 6, 0, 547), (17, 6, 1, 547), (17, 6, 2, 547), (17, 6, 3, 547), (17, 6, 4, 547),
   (17, 6, 5, 438), (17, 7, 0, 516), (17, 7, 1, 516), (17, 7, 2, 516), (17, 7, 3, 516),
   (17, 7, 4, 516), (17, 7, 5, 516), (17, 7, 6, 419), (17, 8, 0, 475), (17, 8, 1, 475),
   (17, 8, 2, 475), (17, 8, 3, 475), (17, 8, 4, 475), (17, 8, 5, 475), (17, 8, 6, 475),
   (17, 8, 7, 388), (17, 9, 0, 426), (17, 9, 1, 426), (17, 9, 2, 426), (17, 9, 3, 426),
   (17, 9, 4, 426), (17, 9, 5, 426), (17, 9, 6, 426), (17, 9, 7, 426), (17, 9, 8, 347),
   (17, 10, 0, 371), (17, 10, 1, 371), (17, 10, 2, 371), (17, 10, 3, 371), (17, 10, 4, 371),
   (17, 10, 5, 371), (17, 10, 6, 371), (17, 10, 7, 371), (17, 10, 8, 371), (17, 10, 9, 298),
   (17, 11, 0, 311), (17, 11, 1, 311), (17, 11, 2, 311), (17, 11, 3, 311), (17, 11, 4, 311),
   (17, 11, 5, 311), (17, 11, 6, 311), (17, 11, 7, 311), (17, 11, 8, 311), (17, 11, 9, 311),
   (17, 11, 10, 243), (17, 12, 0, 248), (17, 12, 1, 248), (17, 12, 2, 248), (17, 12, 3, 248),
   (17, 12, 4, 248), (17, 12, 5, 248), (17, 12, 6, 248), (17, 12, 7, 248), (17, 12, 8, 248),
   (17, 12, 9, 248), (17, 12, 10, 248), (17, 12, 11, 183), (17, 13, 0, 184), (17, 13, 1, 184),
   (17, 13, 2, 184), (17, 13, 3, 184), (17, 13, 4, 184), (17, 13, 5, 184), (17, 13, 6, 184),
   (17, 13, 7, 184), (17, 13, 8, 184), (17, 13, 9, 184), (17, 13, 10, 184), (17, 13, 11, 184),
   (17, 13, 12, 120), (17, 14, 0, 121), (17, 14, 1, 121), (17, 14, 2, 121), (17, 14, 3, 121),
   (17, 14, 4, 121), (17, 14, 5, 121), (17, 14, 6, 121), (17, 14, 7, 121), (17, 14, 8, 121),
   (17, 14, 9, 121), (17, 14, 10, 121), (17, 14, 11, 121), (17, 14, 12, 99), (17, 14, 13, 56),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 35), (17, 15, 12, 28), (17, 15, 13, 16)]

theorem tableRppW_17_15_8_pass :
    ∀ e ∈ tableRppW_17_15_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 31/16`, `M = 512`. -/
def tableRppW_17_31_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 552), (17, 3, 1, 552),
   (17, 3, 2, 393), (17, 4, 0, 568), (17, 4, 1, 568), (17, 4, 2, 568), (17, 4, 3, 424),
   (17, 5, 0, 565), (17, 5, 1, 565), (17, 5, 2, 565), (17, 5, 3, 565), (17, 5, 4, 440),
   (17, 6, 0, 546), (17, 6, 1, 546), (17, 6, 2, 546), (17, 6, 3, 546), (17, 6, 4, 546),
   (17, 6, 5, 437), (17, 7, 0, 515), (17, 7, 1, 515), (17, 7, 2, 515), (17, 7, 3, 515),
   (17, 7, 4, 515), (17, 7, 5, 515), (17, 7, 6, 418), (17, 8, 0, 473), (17, 8, 1, 473),
   (17, 8, 2, 473), (17, 8, 3, 473), (17, 8, 4, 473), (17, 8, 5, 473), (17, 8, 6, 473),
   (17, 8, 7, 387), (17, 9, 0, 424), (17, 9, 1, 424), (17, 9, 2, 424), (17, 9, 3, 424),
   (17, 9, 4, 424), (17, 9, 5, 424), (17, 9, 6, 424), (17, 9, 7, 424), (17, 9, 8, 345),
   (17, 10, 0, 369), (17, 10, 1, 369), (17, 10, 2, 369), (17, 10, 3, 369), (17, 10, 4, 369),
   (17, 10, 5, 369), (17, 10, 6, 369), (17, 10, 7, 369), (17, 10, 8, 369), (17, 10, 9, 296),
   (17, 11, 0, 310), (17, 11, 1, 310), (17, 11, 2, 310), (17, 11, 3, 310), (17, 11, 4, 310),
   (17, 11, 5, 310), (17, 11, 6, 310), (17, 11, 7, 310), (17, 11, 8, 310), (17, 11, 9, 310),
   (17, 11, 10, 241), (17, 12, 0, 247), (17, 12, 1, 247), (17, 12, 2, 247), (17, 12, 3, 247),
   (17, 12, 4, 247), (17, 12, 5, 247), (17, 12, 6, 247), (17, 12, 7, 247), (17, 12, 8, 247),
   (17, 12, 9, 247), (17, 12, 10, 247), (17, 12, 11, 182), (17, 13, 0, 183), (17, 13, 1, 183),
   (17, 13, 2, 183), (17, 13, 3, 183), (17, 13, 4, 183), (17, 13, 5, 183), (17, 13, 6, 183),
   (17, 13, 7, 183), (17, 13, 8, 183), (17, 13, 9, 183), (17, 13, 10, 183), (17, 13, 11, 183),
   (17, 13, 12, 119), (17, 14, 0, 121), (17, 14, 1, 121), (17, 14, 2, 121), (17, 14, 3, 121),
   (17, 14, 4, 121), (17, 14, 5, 121), (17, 14, 6, 121), (17, 14, 7, 121), (17, 14, 8, 121),
   (17, 14, 9, 121), (17, 14, 10, 121), (17, 14, 11, 121), (17, 14, 12, 98), (17, 14, 13, 55),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 34), (17, 15, 12, 27), (17, 15, 13, 15)]

theorem tableRppW_17_31_16_pass :
    ∀ e ∈ tableRppW_17_31_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 2/1`, `M = 512`. -/
def tableRppW_17_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 551), (17, 3, 1, 551),
   (17, 3, 2, 393), (17, 4, 0, 567), (17, 4, 1, 567), (17, 4, 2, 567), (17, 4, 3, 423),
   (17, 5, 0, 563), (17, 5, 1, 563), (17, 5, 2, 563), (17, 5, 3, 563), (17, 5, 4, 439),
   (17, 6, 0, 544), (17, 6, 1, 544), (17, 6, 2, 544), (17, 6, 3, 544), (17, 6, 4, 544),
   (17, 6, 5, 435), (17, 7, 0, 513), (17, 7, 1, 513), (17, 7, 2, 513), (17, 7, 3, 513),
   (17, 7, 4, 513), (17, 7, 5, 513), (17, 7, 6, 416), (17, 8, 0, 472), (17, 8, 1, 472),
   (17, 8, 2, 472), (17, 8, 3, 472), (17, 8, 4, 472), (17, 8, 5, 472), (17, 8, 6, 472),
   (17, 8, 7, 385), (17, 9, 0, 423), (17, 9, 1, 423), (17, 9, 2, 423), (17, 9, 3, 423),
   (17, 9, 4, 423), (17, 9, 5, 423), (17, 9, 6, 423), (17, 9, 7, 423), (17, 9, 8, 344),
   (17, 10, 0, 368), (17, 10, 1, 368), (17, 10, 2, 368), (17, 10, 3, 368), (17, 10, 4, 368),
   (17, 10, 5, 368), (17, 10, 6, 368), (17, 10, 7, 368), (17, 10, 8, 368), (17, 10, 9, 295),
   (17, 11, 0, 309), (17, 11, 1, 309), (17, 11, 2, 309), (17, 11, 3, 309), (17, 11, 4, 309),
   (17, 11, 5, 309), (17, 11, 6, 309), (17, 11, 7, 309), (17, 11, 8, 309), (17, 11, 9, 309),
   (17, 11, 10, 240), (17, 12, 0, 246), (17, 12, 1, 246), (17, 12, 2, 246), (17, 12, 3, 246),
   (17, 12, 4, 246), (17, 12, 5, 246), (17, 12, 6, 246), (17, 12, 7, 246), (17, 12, 8, 246),
   (17, 12, 9, 246), (17, 12, 10, 246), (17, 12, 11, 181), (17, 13, 0, 182), (17, 13, 1, 182),
   (17, 13, 2, 182), (17, 13, 3, 182), (17, 13, 4, 182), (17, 13, 5, 182), (17, 13, 6, 182),
   (17, 13, 7, 182), (17, 13, 8, 182), (17, 13, 9, 182), (17, 13, 10, 182), (17, 13, 11, 182),
   (17, 13, 12, 118), (17, 14, 0, 120), (17, 14, 1, 120), (17, 14, 2, 120), (17, 14, 3, 120),
   (17, 14, 4, 120), (17, 14, 5, 120), (17, 14, 6, 120), (17, 14, 7, 120), (17, 14, 8, 120),
   (17, 14, 9, 120), (17, 14, 10, 120), (17, 14, 11, 120), (17, 14, 12, 98), (17, 14, 13, 54),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 34), (17, 15, 12, 26), (17, 15, 13, 15)]

theorem tableRppW_17_2_1_pass :
    ∀ e ∈ tableRppW_17_2_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 33/16`, `M = 512`. -/
def tableRppW_17_33_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 550), (17, 3, 1, 550),
   (17, 3, 2, 393), (17, 4, 0, 566), (17, 4, 1, 566), (17, 4, 2, 566), (17, 4, 3, 422),
   (17, 5, 0, 562), (17, 5, 1, 562), (17, 5, 2, 562), (17, 5, 3, 562), (17, 5, 4, 438),
   (17, 6, 0, 543), (17, 6, 1, 543), (17, 6, 2, 543), (17, 6, 3, 543), (17, 6, 4, 543),
   (17, 6, 5, 434), (17, 7, 0, 512), (17, 7, 1, 512), (17, 7, 2, 512), (17, 7, 3, 512),
   (17, 7, 4, 512), (17, 7, 5, 512), (17, 7, 6, 415), (17, 8, 0, 471), (17, 8, 1, 471),
   (17, 8, 2, 471), (17, 8, 3, 471), (17, 8, 4, 471), (17, 8, 5, 471), (17, 8, 6, 471),
   (17, 8, 7, 384), (17, 9, 0, 422), (17, 9, 1, 422), (17, 9, 2, 422), (17, 9, 3, 422),
   (17, 9, 4, 422), (17, 9, 5, 422), (17, 9, 6, 422), (17, 9, 7, 422), (17, 9, 8, 343),
   (17, 10, 0, 367), (17, 10, 1, 367), (17, 10, 2, 367), (17, 10, 3, 367), (17, 10, 4, 367),
   (17, 10, 5, 367), (17, 10, 6, 367), (17, 10, 7, 367), (17, 10, 8, 367), (17, 10, 9, 294),
   (17, 11, 0, 307), (17, 11, 1, 307), (17, 11, 2, 307), (17, 11, 3, 307), (17, 11, 4, 307),
   (17, 11, 5, 307), (17, 11, 6, 307), (17, 11, 7, 307), (17, 11, 8, 307), (17, 11, 9, 307),
   (17, 11, 10, 239), (17, 12, 0, 245), (17, 12, 1, 245), (17, 12, 2, 245), (17, 12, 3, 245),
   (17, 12, 4, 245), (17, 12, 5, 245), (17, 12, 6, 245), (17, 12, 7, 245), (17, 12, 8, 245),
   (17, 12, 9, 245), (17, 12, 10, 245), (17, 12, 11, 179), (17, 13, 0, 181), (17, 13, 1, 181),
   (17, 13, 2, 181), (17, 13, 3, 181), (17, 13, 4, 181), (17, 13, 5, 181), (17, 13, 6, 181),
   (17, 13, 7, 181), (17, 13, 8, 181), (17, 13, 9, 181), (17, 13, 10, 181), (17, 13, 11, 181),
   (17, 13, 12, 117), (17, 14, 0, 119), (17, 14, 1, 119), (17, 14, 2, 119), (17, 14, 3, 119),
   (17, 14, 4, 119), (17, 14, 5, 119), (17, 14, 6, 119), (17, 14, 7, 119), (17, 14, 8, 119),
   (17, 14, 9, 119), (17, 14, 10, 119), (17, 14, 11, 119), (17, 14, 12, 97), (17, 14, 13, 53),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 33), (17, 15, 12, 26), (17, 15, 13, 14)]

theorem tableRppW_17_33_16_pass :
    ∀ e ∈ tableRppW_17_33_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 17/8`, `M = 512`. -/
def tableRppW_17_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 549), (17, 3, 1, 549),
   (17, 3, 2, 393), (17, 4, 0, 564), (17, 4, 1, 564), (17, 4, 2, 564), (17, 4, 3, 421),
   (17, 5, 0, 561), (17, 5, 1, 561), (17, 5, 2, 561), (17, 5, 3, 561), (17, 5, 4, 436),
   (17, 6, 0, 542), (17, 6, 1, 542), (17, 6, 2, 542), (17, 6, 3, 542), (17, 6, 4, 542),
   (17, 6, 5, 433), (17, 7, 0, 511), (17, 7, 1, 511), (17, 7, 2, 511), (17, 7, 3, 511),
   (17, 7, 4, 511), (17, 7, 5, 511), (17, 7, 6, 414), (17, 8, 0, 469), (17, 8, 1, 469),
   (17, 8, 2, 469), (17, 8, 3, 469), (17, 8, 4, 469), (17, 8, 5, 469), (17, 8, 6, 469),
   (17, 8, 7, 383), (17, 9, 0, 421), (17, 9, 1, 421), (17, 9, 2, 421), (17, 9, 3, 421),
   (17, 9, 4, 421), (17, 9, 5, 421), (17, 9, 6, 421), (17, 9, 7, 421), (17, 9, 8, 341),
   (17, 10, 0, 366), (17, 10, 1, 366), (17, 10, 2, 366), (17, 10, 3, 366), (17, 10, 4, 366),
   (17, 10, 5, 366), (17, 10, 6, 366), (17, 10, 7, 366), (17, 10, 8, 366), (17, 10, 9, 293),
   (17, 11, 0, 306), (17, 11, 1, 306), (17, 11, 2, 306), (17, 11, 3, 306), (17, 11, 4, 306),
   (17, 11, 5, 306), (17, 11, 6, 306), (17, 11, 7, 306), (17, 11, 8, 306), (17, 11, 9, 306),
   (17, 11, 10, 238), (17, 12, 0, 244), (17, 12, 1, 244), (17, 12, 2, 244), (17, 12, 3, 244),
   (17, 12, 4, 244), (17, 12, 5, 244), (17, 12, 6, 244), (17, 12, 7, 244), (17, 12, 8, 244),
   (17, 12, 9, 244), (17, 12, 10, 244), (17, 12, 11, 178), (17, 13, 0, 180), (17, 13, 1, 180),
   (17, 13, 2, 180), (17, 13, 3, 180), (17, 13, 4, 180), (17, 13, 5, 180), (17, 13, 6, 180),
   (17, 13, 7, 180), (17, 13, 8, 180), (17, 13, 9, 180), (17, 13, 10, 180), (17, 13, 11, 180),
   (17, 13, 12, 116), (17, 14, 0, 118), (17, 14, 1, 118), (17, 14, 2, 118), (17, 14, 3, 118),
   (17, 14, 4, 118), (17, 14, 5, 118), (17, 14, 6, 118), (17, 14, 7, 118), (17, 14, 8, 118),
   (17, 14, 9, 118), (17, 14, 10, 118), (17, 14, 11, 118), (17, 14, 12, 96), (17, 14, 13, 52),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 32), (17, 15, 12, 25), (17, 15, 13, 13)]

theorem tableRppW_17_17_8_pass :
    ∀ e ∈ tableRppW_17_17_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 35/16`, `M = 512`. -/
def tableRppW_17_35_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 548), (17, 3, 1, 548),
   (17, 3, 2, 393), (17, 4, 0, 563), (17, 4, 1, 563), (17, 4, 2, 563), (17, 4, 3, 420),
   (17, 5, 0, 559), (17, 5, 1, 559), (17, 5, 2, 559), (17, 5, 3, 559), (17, 5, 4, 435),
   (17, 6, 0, 540), (17, 6, 1, 540), (17, 6, 2, 540), (17, 6, 3, 540), (17, 6, 4, 540),
   (17, 6, 5, 431), (17, 7, 0, 509), (17, 7, 1, 509), (17, 7, 2, 509), (17, 7, 3, 509),
   (17, 7, 4, 509), (17, 7, 5, 509), (17, 7, 6, 412), (17, 8, 0, 468), (17, 8, 1, 468),
   (17, 8, 2, 468), (17, 8, 3, 468), (17, 8, 4, 468), (17, 8, 5, 468), (17, 8, 6, 468),
   (17, 8, 7, 381), (17, 9, 0, 419), (17, 9, 1, 419), (17, 9, 2, 419), (17, 9, 3, 419),
   (17, 9, 4, 419), (17, 9, 5, 419), (17, 9, 6, 419), (17, 9, 7, 419), (17, 9, 8, 340),
   (17, 10, 0, 365), (17, 10, 1, 365), (17, 10, 2, 365), (17, 10, 3, 365), (17, 10, 4, 365),
   (17, 10, 5, 365), (17, 10, 6, 365), (17, 10, 7, 365), (17, 10, 8, 365), (17, 10, 9, 291),
   (17, 11, 0, 305), (17, 11, 1, 305), (17, 11, 2, 305), (17, 11, 3, 305), (17, 11, 4, 305),
   (17, 11, 5, 305), (17, 11, 6, 305), (17, 11, 7, 305), (17, 11, 8, 305), (17, 11, 9, 305),
   (17, 11, 10, 237), (17, 12, 0, 243), (17, 12, 1, 243), (17, 12, 2, 243), (17, 12, 3, 243),
   (17, 12, 4, 243), (17, 12, 5, 243), (17, 12, 6, 243), (17, 12, 7, 243), (17, 12, 8, 243),
   (17, 12, 9, 243), (17, 12, 10, 243), (17, 12, 11, 177), (17, 13, 0, 180), (17, 13, 1, 180),
   (17, 13, 2, 180), (17, 13, 3, 180), (17, 13, 4, 180), (17, 13, 5, 180), (17, 13, 6, 180),
   (17, 13, 7, 180), (17, 13, 8, 180), (17, 13, 9, 180), (17, 13, 10, 180), (17, 13, 11, 180),
   (17, 13, 12, 115), (17, 14, 0, 118), (17, 14, 1, 118), (17, 14, 2, 118), (17, 14, 3, 118),
   (17, 14, 4, 118), (17, 14, 5, 118), (17, 14, 6, 118), (17, 14, 7, 118), (17, 14, 8, 118),
   (17, 14, 9, 118), (17, 14, 10, 118), (17, 14, 11, 118), (17, 14, 12, 95), (17, 14, 13, 52),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 37), (17, 15, 11, 32), (17, 15, 12, 24), (17, 15, 13, 13)]

theorem tableRppW_17_35_16_pass :
    ∀ e ∈ tableRppW_17_35_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 9/4`, `M = 512`. -/
def tableRppW_17_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 547), (17, 3, 1, 547),
   (17, 3, 2, 393), (17, 4, 0, 562), (17, 4, 1, 562), (17, 4, 2, 562), (17, 4, 3, 419),
   (17, 5, 0, 558), (17, 5, 1, 558), (17, 5, 2, 558), (17, 5, 3, 558), (17, 5, 4, 434),
   (17, 6, 0, 539), (17, 6, 1, 539), (17, 6, 2, 539), (17, 6, 3, 539), (17, 6, 4, 539),
   (17, 6, 5, 430), (17, 7, 0, 508), (17, 7, 1, 508), (17, 7, 2, 508), (17, 7, 3, 508),
   (17, 7, 4, 508), (17, 7, 5, 508), (17, 7, 6, 411), (17, 8, 0, 467), (17, 8, 1, 467),
   (17, 8, 2, 467), (17, 8, 3, 467), (17, 8, 4, 467), (17, 8, 5, 467), (17, 8, 6, 467),
   (17, 8, 7, 380), (17, 9, 0, 418), (17, 9, 1, 418), (17, 9, 2, 418), (17, 9, 3, 418),
   (17, 9, 4, 418), (17, 9, 5, 418), (17, 9, 6, 418), (17, 9, 7, 418), (17, 9, 8, 339),
   (17, 10, 0, 363), (17, 10, 1, 363), (17, 10, 2, 363), (17, 10, 3, 363), (17, 10, 4, 363),
   (17, 10, 5, 363), (17, 10, 6, 363), (17, 10, 7, 363), (17, 10, 8, 363), (17, 10, 9, 290),
   (17, 11, 0, 304), (17, 11, 1, 304), (17, 11, 2, 304), (17, 11, 3, 304), (17, 11, 4, 304),
   (17, 11, 5, 304), (17, 11, 6, 304), (17, 11, 7, 304), (17, 11, 8, 304), (17, 11, 9, 304),
   (17, 11, 10, 235), (17, 12, 0, 242), (17, 12, 1, 242), (17, 12, 2, 242), (17, 12, 3, 242),
   (17, 12, 4, 242), (17, 12, 5, 242), (17, 12, 6, 242), (17, 12, 7, 242), (17, 12, 8, 242),
   (17, 12, 9, 242), (17, 12, 10, 242), (17, 12, 11, 176), (17, 13, 0, 179), (17, 13, 1, 179),
   (17, 13, 2, 179), (17, 13, 3, 179), (17, 13, 4, 179), (17, 13, 5, 179), (17, 13, 6, 179),
   (17, 13, 7, 179), (17, 13, 8, 179), (17, 13, 9, 179), (17, 13, 10, 179), (17, 13, 11, 179),
   (17, 13, 12, 114), (17, 14, 0, 117), (17, 14, 1, 117), (17, 14, 2, 117), (17, 14, 3, 117),
   (17, 14, 4, 117), (17, 14, 5, 117), (17, 14, 6, 117), (17, 14, 7, 117), (17, 14, 8, 117),
   (17, 14, 9, 117), (17, 14, 10, 117), (17, 14, 11, 117), (17, 14, 12, 94), (17, 14, 13, 51),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 36), (17, 15, 11, 31), (17, 15, 12, 24), (17, 15, 13, 12)]

theorem tableRppW_17_9_4_pass :
    ∀ e ∈ tableRppW_17_9_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 37/16`, `M = 512`. -/
def tableRppW_17_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 547), (17, 3, 1, 547),
   (17, 3, 2, 393), (17, 4, 0, 561), (17, 4, 1, 561), (17, 4, 2, 561), (17, 4, 3, 419),
   (17, 5, 0, 557), (17, 5, 1, 557), (17, 5, 2, 557), (17, 5, 3, 557), (17, 5, 4, 433),
   (17, 6, 0, 538), (17, 6, 1, 538), (17, 6, 2, 538), (17, 6, 3, 538), (17, 6, 4, 538),
   (17, 6, 5, 429), (17, 7, 0, 507), (17, 7, 1, 507), (17, 7, 2, 507), (17, 7, 3, 507),
   (17, 7, 4, 507), (17, 7, 5, 507), (17, 7, 6, 410), (17, 8, 0, 466), (17, 8, 1, 466),
   (17, 8, 2, 466), (17, 8, 3, 466), (17, 8, 4, 466), (17, 8, 5, 466), (17, 8, 6, 466),
   (17, 8, 7, 379), (17, 9, 0, 417), (17, 9, 1, 417), (17, 9, 2, 417), (17, 9, 3, 417),
   (17, 9, 4, 417), (17, 9, 5, 417), (17, 9, 6, 417), (17, 9, 7, 417), (17, 9, 8, 338),
   (17, 10, 0, 362), (17, 10, 1, 362), (17, 10, 2, 362), (17, 10, 3, 362), (17, 10, 4, 362),
   (17, 10, 5, 362), (17, 10, 6, 362), (17, 10, 7, 362), (17, 10, 8, 362), (17, 10, 9, 289),
   (17, 11, 0, 303), (17, 11, 1, 303), (17, 11, 2, 303), (17, 11, 3, 303), (17, 11, 4, 303),
   (17, 11, 5, 303), (17, 11, 6, 303), (17, 11, 7, 303), (17, 11, 8, 303), (17, 11, 9, 303),
   (17, 11, 10, 234), (17, 12, 0, 241), (17, 12, 1, 241), (17, 12, 2, 241), (17, 12, 3, 241),
   (17, 12, 4, 241), (17, 12, 5, 241), (17, 12, 6, 241), (17, 12, 7, 241), (17, 12, 8, 241),
   (17, 12, 9, 241), (17, 12, 10, 241), (17, 12, 11, 175), (17, 13, 0, 178), (17, 13, 1, 178),
   (17, 13, 2, 178), (17, 13, 3, 178), (17, 13, 4, 178), (17, 13, 5, 178), (17, 13, 6, 178),
   (17, 13, 7, 178), (17, 13, 8, 178), (17, 13, 9, 178), (17, 13, 10, 178), (17, 13, 11, 178),
   (17, 13, 12, 113), (17, 14, 0, 116), (17, 14, 1, 116), (17, 14, 2, 116), (17, 14, 3, 116),
   (17, 14, 4, 116), (17, 14, 5, 116), (17, 14, 6, 116), (17, 14, 7, 116), (17, 14, 8, 116),
   (17, 14, 9, 116), (17, 14, 10, 116), (17, 14, 11, 116), (17, 14, 12, 94), (17, 14, 13, 50),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 35), (17, 15, 11, 31), (17, 15, 12, 23), (17, 15, 13, 11)]

theorem tableRppW_17_37_16_pass :
    ∀ e ∈ tableRppW_17_37_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 19/8`, `M = 512`. -/
def tableRppW_17_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 546), (17, 3, 1, 546),
   (17, 3, 2, 393), (17, 4, 0, 559), (17, 4, 1, 559), (17, 4, 2, 559), (17, 4, 3, 418),
   (17, 5, 0, 556), (17, 5, 1, 556), (17, 5, 2, 556), (17, 5, 3, 556), (17, 5, 4, 431),
   (17, 6, 0, 537), (17, 6, 1, 537), (17, 6, 2, 537), (17, 6, 3, 537), (17, 6, 4, 537),
   (17, 6, 5, 428), (17, 7, 0, 506), (17, 7, 1, 506), (17, 7, 2, 506), (17, 7, 3, 506),
   (17, 7, 4, 506), (17, 7, 5, 506), (17, 7, 6, 409), (17, 8, 0, 465), (17, 8, 1, 465),
   (17, 8, 2, 465), (17, 8, 3, 465), (17, 8, 4, 465), (17, 8, 5, 465), (17, 8, 6, 465),
   (17, 8, 7, 378), (17, 9, 0, 416), (17, 9, 1, 416), (17, 9, 2, 416), (17, 9, 3, 416),
   (17, 9, 4, 416), (17, 9, 5, 416), (17, 9, 6, 416), (17, 9, 7, 416), (17, 9, 8, 337),
   (17, 10, 0, 361), (17, 10, 1, 361), (17, 10, 2, 361), (17, 10, 3, 361), (17, 10, 4, 361),
   (17, 10, 5, 361), (17, 10, 6, 361), (17, 10, 7, 361), (17, 10, 8, 361), (17, 10, 9, 288),
   (17, 11, 0, 302), (17, 11, 1, 302), (17, 11, 2, 302), (17, 11, 3, 302), (17, 11, 4, 302),
   (17, 11, 5, 302), (17, 11, 6, 302), (17, 11, 7, 302), (17, 11, 8, 302), (17, 11, 9, 302),
   (17, 11, 10, 233), (17, 12, 0, 240), (17, 12, 1, 240), (17, 12, 2, 240), (17, 12, 3, 240),
   (17, 12, 4, 240), (17, 12, 5, 240), (17, 12, 6, 240), (17, 12, 7, 240), (17, 12, 8, 240),
   (17, 12, 9, 240), (17, 12, 10, 240), (17, 12, 11, 174), (17, 13, 0, 177), (17, 13, 1, 177),
   (17, 13, 2, 177), (17, 13, 3, 177), (17, 13, 4, 177), (17, 13, 5, 177), (17, 13, 6, 177),
   (17, 13, 7, 177), (17, 13, 8, 177), (17, 13, 9, 177), (17, 13, 10, 177), (17, 13, 11, 177),
   (17, 13, 12, 112), (17, 14, 0, 116), (17, 14, 1, 116), (17, 14, 2, 116), (17, 14, 3, 116),
   (17, 14, 4, 116), (17, 14, 5, 116), (17, 14, 6, 116), (17, 14, 7, 116), (17, 14, 8, 116),
   (17, 14, 9, 116), (17, 14, 10, 116), (17, 14, 11, 116), (17, 14, 12, 93), (17, 14, 13, 49),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 35), (17, 15, 11, 30), (17, 15, 12, 23), (17, 15, 13, 11)]

theorem tableRppW_17_19_8_pass :
    ∀ e ∈ tableRppW_17_19_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 39/16`, `M = 512`. -/
def tableRppW_17_39_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 546), (17, 3, 1, 546),
   (17, 3, 2, 393), (17, 4, 0, 558), (17, 4, 1, 558), (17, 4, 2, 558), (17, 4, 3, 418),
   (17, 5, 0, 555), (17, 5, 1, 555), (17, 5, 2, 555), (17, 5, 3, 555), (17, 5, 4, 430),
   (17, 6, 0, 536), (17, 6, 1, 536), (17, 6, 2, 536), (17, 6, 3, 536), (17, 6, 4, 536),
   (17, 6, 5, 427), (17, 7, 0, 504), (17, 7, 1, 504), (17, 7, 2, 504), (17, 7, 3, 504),
   (17, 7, 4, 504), (17, 7, 5, 504), (17, 7, 6, 408), (17, 8, 0, 463), (17, 8, 1, 463),
   (17, 8, 2, 463), (17, 8, 3, 463), (17, 8, 4, 463), (17, 8, 5, 463), (17, 8, 6, 463),
   (17, 8, 7, 376), (17, 9, 0, 415), (17, 9, 1, 415), (17, 9, 2, 415), (17, 9, 3, 415),
   (17, 9, 4, 415), (17, 9, 5, 415), (17, 9, 6, 415), (17, 9, 7, 415), (17, 9, 8, 335),
   (17, 10, 0, 360), (17, 10, 1, 360), (17, 10, 2, 360), (17, 10, 3, 360), (17, 10, 4, 360),
   (17, 10, 5, 360), (17, 10, 6, 360), (17, 10, 7, 360), (17, 10, 8, 360), (17, 10, 9, 287),
   (17, 11, 0, 301), (17, 11, 1, 301), (17, 11, 2, 301), (17, 11, 3, 301), (17, 11, 4, 301),
   (17, 11, 5, 301), (17, 11, 6, 301), (17, 11, 7, 301), (17, 11, 8, 301), (17, 11, 9, 301),
   (17, 11, 10, 232), (17, 12, 0, 239), (17, 12, 1, 239), (17, 12, 2, 239), (17, 12, 3, 239),
   (17, 12, 4, 239), (17, 12, 5, 239), (17, 12, 6, 239), (17, 12, 7, 239), (17, 12, 8, 239),
   (17, 12, 9, 239), (17, 12, 10, 239), (17, 12, 11, 173), (17, 13, 0, 176), (17, 13, 1, 176),
   (17, 13, 2, 176), (17, 13, 3, 176), (17, 13, 4, 176), (17, 13, 5, 176), (17, 13, 6, 176),
   (17, 13, 7, 176), (17, 13, 8, 176), (17, 13, 9, 176), (17, 13, 10, 176), (17, 13, 11, 176),
   (17, 13, 12, 111), (17, 14, 0, 115), (17, 14, 1, 115), (17, 14, 2, 115), (17, 14, 3, 115),
   (17, 14, 4, 115), (17, 14, 5, 115), (17, 14, 6, 115), (17, 14, 7, 115), (17, 14, 8, 115),
   (17, 14, 9, 115), (17, 14, 10, 115), (17, 14, 11, 115), (17, 14, 12, 92), (17, 14, 13, 48),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 34), (17, 15, 11, 29), (17, 15, 12, 22), (17, 15, 13, 10)]

theorem tableRppW_17_39_16_pass :
    ∀ e ∈ tableRppW_17_39_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 5/2`, `M = 512`. -/
def tableRppW_17_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 546), (17, 3, 1, 546),
   (17, 3, 2, 393), (17, 4, 0, 557), (17, 4, 1, 557), (17, 4, 2, 557), (17, 4, 3, 418),
   (17, 5, 0, 553), (17, 5, 1, 553), (17, 5, 2, 553), (17, 5, 3, 553), (17, 5, 4, 429),
   (17, 6, 0, 534), (17, 6, 1, 534), (17, 6, 2, 534), (17, 6, 3, 534), (17, 6, 4, 534),
   (17, 6, 5, 425), (17, 7, 0, 503), (17, 7, 1, 503), (17, 7, 2, 503), (17, 7, 3, 503),
   (17, 7, 4, 503), (17, 7, 5, 503), (17, 7, 6, 406), (17, 8, 0, 462), (17, 8, 1, 462),
   (17, 8, 2, 462), (17, 8, 3, 462), (17, 8, 4, 462), (17, 8, 5, 462), (17, 8, 6, 462),
   (17, 8, 7, 375), (17, 9, 0, 414), (17, 9, 1, 414), (17, 9, 2, 414), (17, 9, 3, 414),
   (17, 9, 4, 414), (17, 9, 5, 414), (17, 9, 6, 414), (17, 9, 7, 414), (17, 9, 8, 334),
   (17, 10, 0, 359), (17, 10, 1, 359), (17, 10, 2, 359), (17, 10, 3, 359), (17, 10, 4, 359),
   (17, 10, 5, 359), (17, 10, 6, 359), (17, 10, 7, 359), (17, 10, 8, 359), (17, 10, 9, 286),
   (17, 11, 0, 300), (17, 11, 1, 300), (17, 11, 2, 300), (17, 11, 3, 300), (17, 11, 4, 300),
   (17, 11, 5, 300), (17, 11, 6, 300), (17, 11, 7, 300), (17, 11, 8, 300), (17, 11, 9, 300),
   (17, 11, 10, 231), (17, 12, 0, 238), (17, 12, 1, 238), (17, 12, 2, 238), (17, 12, 3, 238),
   (17, 12, 4, 238), (17, 12, 5, 238), (17, 12, 6, 238), (17, 12, 7, 238), (17, 12, 8, 238),
   (17, 12, 9, 238), (17, 12, 10, 238), (17, 12, 11, 172), (17, 13, 0, 176), (17, 13, 1, 176),
   (17, 13, 2, 176), (17, 13, 3, 176), (17, 13, 4, 176), (17, 13, 5, 176), (17, 13, 6, 176),
   (17, 13, 7, 176), (17, 13, 8, 176), (17, 13, 9, 176), (17, 13, 10, 176), (17, 13, 11, 176),
   (17, 13, 12, 110), (17, 14, 0, 114), (17, 14, 1, 114), (17, 14, 2, 114), (17, 14, 3, 114),
   (17, 14, 4, 114), (17, 14, 5, 114), (17, 14, 6, 114), (17, 14, 7, 114), (17, 14, 8, 114),
   (17, 14, 9, 114), (17, 14, 10, 114), (17, 14, 11, 114), (17, 14, 12, 92), (17, 14, 13, 48),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 34), (17, 15, 11, 29), (17, 15, 12, 22), (17, 15, 13, 10)]

theorem tableRppW_17_5_2_pass :
    ∀ e ∈ tableRppW_17_5_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 41/16`, `M = 512`. -/
def tableRppW_17_41_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 556), (17, 4, 1, 556), (17, 4, 2, 556), (17, 4, 3, 417),
   (17, 5, 0, 552), (17, 5, 1, 552), (17, 5, 2, 552), (17, 5, 3, 552), (17, 5, 4, 428),
   (17, 6, 0, 533), (17, 6, 1, 533), (17, 6, 2, 533), (17, 6, 3, 533), (17, 6, 4, 533),
   (17, 6, 5, 424), (17, 7, 0, 502), (17, 7, 1, 502), (17, 7, 2, 502), (17, 7, 3, 502),
   (17, 7, 4, 502), (17, 7, 5, 502), (17, 7, 6, 405), (17, 8, 0, 461), (17, 8, 1, 461),
   (17, 8, 2, 461), (17, 8, 3, 461), (17, 8, 4, 461), (17, 8, 5, 461), (17, 8, 6, 461),
   (17, 8, 7, 374), (17, 9, 0, 413), (17, 9, 1, 413), (17, 9, 2, 413), (17, 9, 3, 413),
   (17, 9, 4, 413), (17, 9, 5, 413), (17, 9, 6, 413), (17, 9, 7, 413), (17, 9, 8, 333),
   (17, 10, 0, 358), (17, 10, 1, 358), (17, 10, 2, 358), (17, 10, 3, 358), (17, 10, 4, 358),
   (17, 10, 5, 358), (17, 10, 6, 358), (17, 10, 7, 358), (17, 10, 8, 358), (17, 10, 9, 285),
   (17, 11, 0, 299), (17, 11, 1, 299), (17, 11, 2, 299), (17, 11, 3, 299), (17, 11, 4, 299),
   (17, 11, 5, 299), (17, 11, 6, 299), (17, 11, 7, 299), (17, 11, 8, 299), (17, 11, 9, 299),
   (17, 11, 10, 230), (17, 12, 0, 238), (17, 12, 1, 238), (17, 12, 2, 238), (17, 12, 3, 238),
   (17, 12, 4, 238), (17, 12, 5, 238), (17, 12, 6, 238), (17, 12, 7, 238), (17, 12, 8, 238),
   (17, 12, 9, 238), (17, 12, 10, 238), (17, 12, 11, 171), (17, 13, 0, 175), (17, 13, 1, 175),
   (17, 13, 2, 175), (17, 13, 3, 175), (17, 13, 4, 175), (17, 13, 5, 175), (17, 13, 6, 175),
   (17, 13, 7, 175), (17, 13, 8, 175), (17, 13, 9, 175), (17, 13, 10, 175), (17, 13, 11, 175),
   (17, 13, 12, 110), (17, 14, 0, 114), (17, 14, 1, 114), (17, 14, 2, 114), (17, 14, 3, 114),
   (17, 14, 4, 114), (17, 14, 5, 114), (17, 14, 6, 114), (17, 14, 7, 114), (17, 14, 8, 114),
   (17, 14, 9, 114), (17, 14, 10, 114), (17, 14, 11, 114), (17, 14, 12, 91), (17, 14, 13, 47),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 33), (17, 15, 11, 28), (17, 15, 12, 21), (17, 15, 13, 9)]

theorem tableRppW_17_41_16_pass :
    ∀ e ∈ tableRppW_17_41_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((41 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 21/8`, `M = 512`. -/
def tableRppW_17_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 555), (17, 4, 1, 555), (17, 4, 2, 555), (17, 4, 3, 417),
   (17, 5, 0, 551), (17, 5, 1, 551), (17, 5, 2, 551), (17, 5, 3, 551), (17, 5, 4, 427),
   (17, 6, 0, 532), (17, 6, 1, 532), (17, 6, 2, 532), (17, 6, 3, 532), (17, 6, 4, 532),
   (17, 6, 5, 423), (17, 7, 0, 501), (17, 7, 1, 501), (17, 7, 2, 501), (17, 7, 3, 501),
   (17, 7, 4, 501), (17, 7, 5, 501), (17, 7, 6, 404), (17, 8, 0, 460), (17, 8, 1, 460),
   (17, 8, 2, 460), (17, 8, 3, 460), (17, 8, 4, 460), (17, 8, 5, 460), (17, 8, 6, 460),
   (17, 8, 7, 373), (17, 9, 0, 412), (17, 9, 1, 412), (17, 9, 2, 412), (17, 9, 3, 412),
   (17, 9, 4, 412), (17, 9, 5, 412), (17, 9, 6, 412), (17, 9, 7, 412), (17, 9, 8, 332),
   (17, 10, 0, 357), (17, 10, 1, 357), (17, 10, 2, 357), (17, 10, 3, 357), (17, 10, 4, 357),
   (17, 10, 5, 357), (17, 10, 6, 357), (17, 10, 7, 357), (17, 10, 8, 357), (17, 10, 9, 284),
   (17, 11, 0, 298), (17, 11, 1, 298), (17, 11, 2, 298), (17, 11, 3, 298), (17, 11, 4, 298),
   (17, 11, 5, 298), (17, 11, 6, 298), (17, 11, 7, 298), (17, 11, 8, 298), (17, 11, 9, 298),
   (17, 11, 10, 229), (17, 12, 0, 237), (17, 12, 1, 237), (17, 12, 2, 237), (17, 12, 3, 237),
   (17, 12, 4, 237), (17, 12, 5, 237), (17, 12, 6, 237), (17, 12, 7, 237), (17, 12, 8, 237),
   (17, 12, 9, 237), (17, 12, 10, 237), (17, 12, 11, 170), (17, 13, 0, 174), (17, 13, 1, 174),
   (17, 13, 2, 174), (17, 13, 3, 174), (17, 13, 4, 174), (17, 13, 5, 174), (17, 13, 6, 174),
   (17, 13, 7, 174), (17, 13, 8, 174), (17, 13, 9, 174), (17, 13, 10, 174), (17, 13, 11, 174),
   (17, 13, 12, 109), (17, 14, 0, 113), (17, 14, 1, 113), (17, 14, 2, 113), (17, 14, 3, 113),
   (17, 14, 4, 113), (17, 14, 5, 113), (17, 14, 6, 113), (17, 14, 7, 113), (17, 14, 8, 113),
   (17, 14, 9, 113), (17, 14, 10, 113), (17, 14, 11, 113), (17, 14, 12, 90), (17, 14, 13, 46),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 37),
   (17, 15, 10, 33), (17, 15, 11, 28), (17, 15, 12, 21), (17, 15, 13, 9)]

theorem tableRppW_17_21_8_pass :
    ∀ e ∈ tableRppW_17_21_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 43/16`, `M = 512`. -/
def tableRppW_17_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 554), (17, 4, 1, 554), (17, 4, 2, 554), (17, 4, 3, 417),
   (17, 5, 0, 550), (17, 5, 1, 550), (17, 5, 2, 550), (17, 5, 3, 550), (17, 5, 4, 426),
   (17, 6, 0, 531), (17, 6, 1, 531), (17, 6, 2, 531), (17, 6, 3, 531), (17, 6, 4, 531),
   (17, 6, 5, 422), (17, 7, 0, 500), (17, 7, 1, 500), (17, 7, 2, 500), (17, 7, 3, 500),
   (17, 7, 4, 500), (17, 7, 5, 500), (17, 7, 6, 403), (17, 8, 0, 459), (17, 8, 1, 459),
   (17, 8, 2, 459), (17, 8, 3, 459), (17, 8, 4, 459), (17, 8, 5, 459), (17, 8, 6, 459),
   (17, 8, 7, 372), (17, 9, 0, 411), (17, 9, 1, 411), (17, 9, 2, 411), (17, 9, 3, 411),
   (17, 9, 4, 411), (17, 9, 5, 411), (17, 9, 6, 411), (17, 9, 7, 411), (17, 9, 8, 331),
   (17, 10, 0, 356), (17, 10, 1, 356), (17, 10, 2, 356), (17, 10, 3, 356), (17, 10, 4, 356),
   (17, 10, 5, 356), (17, 10, 6, 356), (17, 10, 7, 356), (17, 10, 8, 356), (17, 10, 9, 283),
   (17, 11, 0, 298), (17, 11, 1, 298), (17, 11, 2, 298), (17, 11, 3, 298), (17, 11, 4, 298),
   (17, 11, 5, 298), (17, 11, 6, 298), (17, 11, 7, 298), (17, 11, 8, 298), (17, 11, 9, 298),
   (17, 11, 10, 228), (17, 12, 0, 236), (17, 12, 1, 236), (17, 12, 2, 236), (17, 12, 3, 236),
   (17, 12, 4, 236), (17, 12, 5, 236), (17, 12, 6, 236), (17, 12, 7, 236), (17, 12, 8, 236),
   (17, 12, 9, 236), (17, 12, 10, 236), (17, 12, 11, 170), (17, 13, 0, 174), (17, 13, 1, 174),
   (17, 13, 2, 174), (17, 13, 3, 174), (17, 13, 4, 174), (17, 13, 5, 174), (17, 13, 6, 174),
   (17, 13, 7, 174), (17, 13, 8, 174), (17, 13, 9, 174), (17, 13, 10, 174), (17, 13, 11, 174),
   (17, 13, 12, 108), (17, 14, 0, 113), (17, 14, 1, 113), (17, 14, 2, 113), (17, 14, 3, 113),
   (17, 14, 4, 113), (17, 14, 5, 113), (17, 14, 6, 113), (17, 14, 7, 113), (17, 14, 8, 113),
   (17, 14, 9, 113), (17, 14, 10, 113), (17, 14, 11, 113), (17, 14, 12, 90), (17, 14, 13, 46),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 36),
   (17, 15, 10, 33), (17, 15, 11, 28), (17, 15, 12, 20), (17, 15, 13, 8)]

theorem tableRppW_17_43_16_pass :
    ∀ e ∈ tableRppW_17_43_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 11/4`, `M = 512`. -/
def tableRppW_17_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 553), (17, 4, 1, 553), (17, 4, 2, 553), (17, 4, 3, 417),
   (17, 5, 0, 549), (17, 5, 1, 549), (17, 5, 2, 549), (17, 5, 3, 549), (17, 5, 4, 425),
   (17, 6, 0, 530), (17, 6, 1, 530), (17, 6, 2, 530), (17, 6, 3, 530), (17, 6, 4, 530),
   (17, 6, 5, 421), (17, 7, 0, 499), (17, 7, 1, 499), (17, 7, 2, 499), (17, 7, 3, 499),
   (17, 7, 4, 499), (17, 7, 5, 499), (17, 7, 6, 402), (17, 8, 0, 458), (17, 8, 1, 458),
   (17, 8, 2, 458), (17, 8, 3, 458), (17, 8, 4, 458), (17, 8, 5, 458), (17, 8, 6, 458),
   (17, 8, 7, 371), (17, 9, 0, 410), (17, 9, 1, 410), (17, 9, 2, 410), (17, 9, 3, 410),
   (17, 9, 4, 410), (17, 9, 5, 410), (17, 9, 6, 410), (17, 9, 7, 410), (17, 9, 8, 330),
   (17, 10, 0, 355), (17, 10, 1, 355), (17, 10, 2, 355), (17, 10, 3, 355), (17, 10, 4, 355),
   (17, 10, 5, 355), (17, 10, 6, 355), (17, 10, 7, 355), (17, 10, 8, 355), (17, 10, 9, 282),
   (17, 11, 0, 297), (17, 11, 1, 297), (17, 11, 2, 297), (17, 11, 3, 297), (17, 11, 4, 297),
   (17, 11, 5, 297), (17, 11, 6, 297), (17, 11, 7, 297), (17, 11, 8, 297), (17, 11, 9, 297),
   (17, 11, 10, 227), (17, 12, 0, 235), (17, 12, 1, 235), (17, 12, 2, 235), (17, 12, 3, 235),
   (17, 12, 4, 235), (17, 12, 5, 235), (17, 12, 6, 235), (17, 12, 7, 235), (17, 12, 8, 235),
   (17, 12, 9, 235), (17, 12, 10, 235), (17, 12, 11, 169), (17, 13, 0, 173), (17, 13, 1, 173),
   (17, 13, 2, 173), (17, 13, 3, 173), (17, 13, 4, 173), (17, 13, 5, 173), (17, 13, 6, 173),
   (17, 13, 7, 173), (17, 13, 8, 173), (17, 13, 9, 173), (17, 13, 10, 173), (17, 13, 11, 173),
   (17, 13, 12, 107), (17, 14, 0, 112), (17, 14, 1, 112), (17, 14, 2, 112), (17, 14, 3, 112),
   (17, 14, 4, 112), (17, 14, 5, 112), (17, 14, 6, 112), (17, 14, 7, 112), (17, 14, 8, 112),
   (17, 14, 9, 112), (17, 14, 10, 112), (17, 14, 11, 112), (17, 14, 12, 89), (17, 14, 13, 45),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 36),
   (17, 15, 10, 32), (17, 15, 11, 27), (17, 15, 12, 20), (17, 15, 13, 8)]

theorem tableRppW_17_11_4_pass :
    ∀ e ∈ tableRppW_17_11_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 45/16`, `M = 512`. -/
def tableRppW_17_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 552), (17, 4, 1, 552), (17, 4, 2, 552), (17, 4, 3, 417),
   (17, 5, 0, 548), (17, 5, 1, 548), (17, 5, 2, 548), (17, 5, 3, 548), (17, 5, 4, 424),
   (17, 6, 0, 529), (17, 6, 1, 529), (17, 6, 2, 529), (17, 6, 3, 529), (17, 6, 4, 529),
   (17, 6, 5, 420), (17, 7, 0, 498), (17, 7, 1, 498), (17, 7, 2, 498), (17, 7, 3, 498),
   (17, 7, 4, 498), (17, 7, 5, 498), (17, 7, 6, 401), (17, 8, 0, 457), (17, 8, 1, 457),
   (17, 8, 2, 457), (17, 8, 3, 457), (17, 8, 4, 457), (17, 8, 5, 457), (17, 8, 6, 457),
   (17, 8, 7, 370), (17, 9, 0, 409), (17, 9, 1, 409), (17, 9, 2, 409), (17, 9, 3, 409),
   (17, 9, 4, 409), (17, 9, 5, 409), (17, 9, 6, 409), (17, 9, 7, 409), (17, 9, 8, 329),
   (17, 10, 0, 354), (17, 10, 1, 354), (17, 10, 2, 354), (17, 10, 3, 354), (17, 10, 4, 354),
   (17, 10, 5, 354), (17, 10, 6, 354), (17, 10, 7, 354), (17, 10, 8, 354), (17, 10, 9, 281),
   (17, 11, 0, 296), (17, 11, 1, 296), (17, 11, 2, 296), (17, 11, 3, 296), (17, 11, 4, 296),
   (17, 11, 5, 296), (17, 11, 6, 296), (17, 11, 7, 296), (17, 11, 8, 296), (17, 11, 9, 296),
   (17, 11, 10, 226), (17, 12, 0, 234), (17, 12, 1, 234), (17, 12, 2, 234), (17, 12, 3, 234),
   (17, 12, 4, 234), (17, 12, 5, 234), (17, 12, 6, 234), (17, 12, 7, 234), (17, 12, 8, 234),
   (17, 12, 9, 234), (17, 12, 10, 234), (17, 12, 11, 168), (17, 13, 0, 172), (17, 13, 1, 172),
   (17, 13, 2, 172), (17, 13, 3, 172), (17, 13, 4, 172), (17, 13, 5, 172), (17, 13, 6, 172),
   (17, 13, 7, 172), (17, 13, 8, 172), (17, 13, 9, 172), (17, 13, 10, 172), (17, 13, 11, 172),
   (17, 13, 12, 106), (17, 14, 0, 112), (17, 14, 1, 112), (17, 14, 2, 112), (17, 14, 3, 112),
   (17, 14, 4, 112), (17, 14, 5, 112), (17, 14, 6, 112), (17, 14, 7, 112), (17, 14, 8, 112),
   (17, 14, 9, 112), (17, 14, 10, 112), (17, 14, 11, 112), (17, 14, 12, 89), (17, 14, 13, 44),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 35),
   (17, 15, 10, 32), (17, 15, 11, 27), (17, 15, 12, 19), (17, 15, 13, 7)]

theorem tableRppW_17_45_16_pass :
    ∀ e ∈ tableRppW_17_45_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 23/8`, `M = 512`. -/
def tableRppW_17_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 551), (17, 4, 1, 551), (17, 4, 2, 551), (17, 4, 3, 417),
   (17, 5, 0, 547), (17, 5, 1, 547), (17, 5, 2, 547), (17, 5, 3, 547), (17, 5, 4, 423),
   (17, 6, 0, 528), (17, 6, 1, 528), (17, 6, 2, 528), (17, 6, 3, 528), (17, 6, 4, 528),
   (17, 6, 5, 419), (17, 7, 0, 497), (17, 7, 1, 497), (17, 7, 2, 497), (17, 7, 3, 497),
   (17, 7, 4, 497), (17, 7, 5, 497), (17, 7, 6, 400), (17, 8, 0, 456), (17, 8, 1, 456),
   (17, 8, 2, 456), (17, 8, 3, 456), (17, 8, 4, 456), (17, 8, 5, 456), (17, 8, 6, 456),
   (17, 8, 7, 369), (17, 9, 0, 408), (17, 9, 1, 408), (17, 9, 2, 408), (17, 9, 3, 408),
   (17, 9, 4, 408), (17, 9, 5, 408), (17, 9, 6, 408), (17, 9, 7, 408), (17, 9, 8, 328),
   (17, 10, 0, 354), (17, 10, 1, 354), (17, 10, 2, 354), (17, 10, 3, 354), (17, 10, 4, 354),
   (17, 10, 5, 354), (17, 10, 6, 354), (17, 10, 7, 354), (17, 10, 8, 354), (17, 10, 9, 280),
   (17, 11, 0, 295), (17, 11, 1, 295), (17, 11, 2, 295), (17, 11, 3, 295), (17, 11, 4, 295),
   (17, 11, 5, 295), (17, 11, 6, 295), (17, 11, 7, 295), (17, 11, 8, 295), (17, 11, 9, 295),
   (17, 11, 10, 226), (17, 12, 0, 234), (17, 12, 1, 234), (17, 12, 2, 234), (17, 12, 3, 234),
   (17, 12, 4, 234), (17, 12, 5, 234), (17, 12, 6, 234), (17, 12, 7, 234), (17, 12, 8, 234),
   (17, 12, 9, 234), (17, 12, 10, 234), (17, 12, 11, 167), (17, 13, 0, 172), (17, 13, 1, 172),
   (17, 13, 2, 172), (17, 13, 3, 172), (17, 13, 4, 172), (17, 13, 5, 172), (17, 13, 6, 172),
   (17, 13, 7, 172), (17, 13, 8, 172), (17, 13, 9, 172), (17, 13, 10, 172), (17, 13, 11, 172),
   (17, 13, 12, 106), (17, 14, 0, 111), (17, 14, 1, 111), (17, 14, 2, 111), (17, 14, 3, 111),
   (17, 14, 4, 111), (17, 14, 5, 111), (17, 14, 6, 111), (17, 14, 7, 111), (17, 14, 8, 111),
   (17, 14, 9, 111), (17, 14, 10, 111), (17, 14, 11, 111), (17, 14, 12, 88), (17, 14, 13, 44),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 35),
   (17, 15, 10, 31), (17, 15, 11, 26), (17, 15, 12, 19), (17, 15, 13, 7)]

theorem tableRppW_17_23_8_pass :
    ∀ e ∈ tableRppW_17_23_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 47/16`, `M = 512`. -/
def tableRppW_17_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 550), (17, 4, 1, 550), (17, 4, 2, 550), (17, 4, 3, 417),
   (17, 5, 0, 546), (17, 5, 1, 546), (17, 5, 2, 546), (17, 5, 3, 546), (17, 5, 4, 422),
   (17, 6, 0, 527), (17, 6, 1, 527), (17, 6, 2, 527), (17, 6, 3, 527), (17, 6, 4, 527),
   (17, 6, 5, 418), (17, 7, 0, 496), (17, 7, 1, 496), (17, 7, 2, 496), (17, 7, 3, 496),
   (17, 7, 4, 496), (17, 7, 5, 496), (17, 7, 6, 399), (17, 8, 0, 455), (17, 8, 1, 455),
   (17, 8, 2, 455), (17, 8, 3, 455), (17, 8, 4, 455), (17, 8, 5, 455), (17, 8, 6, 455),
   (17, 8, 7, 368), (17, 9, 0, 407), (17, 9, 1, 407), (17, 9, 2, 407), (17, 9, 3, 407),
   (17, 9, 4, 407), (17, 9, 5, 407), (17, 9, 6, 407), (17, 9, 7, 407), (17, 9, 8, 327),
   (17, 10, 0, 353), (17, 10, 1, 353), (17, 10, 2, 353), (17, 10, 3, 353), (17, 10, 4, 353),
   (17, 10, 5, 353), (17, 10, 6, 353), (17, 10, 7, 353), (17, 10, 8, 353), (17, 10, 9, 279),
   (17, 11, 0, 294), (17, 11, 1, 294), (17, 11, 2, 294), (17, 11, 3, 294), (17, 11, 4, 294),
   (17, 11, 5, 294), (17, 11, 6, 294), (17, 11, 7, 294), (17, 11, 8, 294), (17, 11, 9, 294),
   (17, 11, 10, 225), (17, 12, 0, 233), (17, 12, 1, 233), (17, 12, 2, 233), (17, 12, 3, 233),
   (17, 12, 4, 233), (17, 12, 5, 233), (17, 12, 6, 233), (17, 12, 7, 233), (17, 12, 8, 233),
   (17, 12, 9, 233), (17, 12, 10, 233), (17, 12, 11, 166), (17, 13, 0, 171), (17, 13, 1, 171),
   (17, 13, 2, 171), (17, 13, 3, 171), (17, 13, 4, 171), (17, 13, 5, 171), (17, 13, 6, 171),
   (17, 13, 7, 171), (17, 13, 8, 171), (17, 13, 9, 171), (17, 13, 10, 171), (17, 13, 11, 171),
   (17, 13, 12, 105), (17, 14, 0, 111), (17, 14, 1, 111), (17, 14, 2, 111), (17, 14, 3, 111),
   (17, 14, 4, 111), (17, 14, 5, 111), (17, 14, 6, 111), (17, 14, 7, 111), (17, 14, 8, 111),
   (17, 14, 9, 111), (17, 14, 10, 111), (17, 14, 11, 111), (17, 14, 12, 88), (17, 14, 13, 43),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 35),
   (17, 15, 10, 31), (17, 15, 11, 26), (17, 15, 12, 19), (17, 15, 13, 6)]

theorem tableRppW_17_47_16_pass :
    ∀ e ∈ tableRppW_17_47_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 3/1`, `M = 512`. -/
def tableRppW_17_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 550), (17, 4, 1, 550), (17, 4, 2, 550), (17, 4, 3, 417),
   (17, 5, 0, 545), (17, 5, 1, 545), (17, 5, 2, 545), (17, 5, 3, 545), (17, 5, 4, 422),
   (17, 6, 0, 526), (17, 6, 1, 526), (17, 6, 2, 526), (17, 6, 3, 526), (17, 6, 4, 526),
   (17, 6, 5, 417), (17, 7, 0, 495), (17, 7, 1, 495), (17, 7, 2, 495), (17, 7, 3, 495),
   (17, 7, 4, 495), (17, 7, 5, 495), (17, 7, 6, 398), (17, 8, 0, 454), (17, 8, 1, 454),
   (17, 8, 2, 454), (17, 8, 3, 454), (17, 8, 4, 454), (17, 8, 5, 454), (17, 8, 6, 454),
   (17, 8, 7, 367), (17, 9, 0, 406), (17, 9, 1, 406), (17, 9, 2, 406), (17, 9, 3, 406),
   (17, 9, 4, 406), (17, 9, 5, 406), (17, 9, 6, 406), (17, 9, 7, 406), (17, 9, 8, 326),
   (17, 10, 0, 352), (17, 10, 1, 352), (17, 10, 2, 352), (17, 10, 3, 352), (17, 10, 4, 352),
   (17, 10, 5, 352), (17, 10, 6, 352), (17, 10, 7, 352), (17, 10, 8, 352), (17, 10, 9, 278),
   (17, 11, 0, 293), (17, 11, 1, 293), (17, 11, 2, 293), (17, 11, 3, 293), (17, 11, 4, 293),
   (17, 11, 5, 293), (17, 11, 6, 293), (17, 11, 7, 293), (17, 11, 8, 293), (17, 11, 9, 293),
   (17, 11, 10, 224), (17, 12, 0, 232), (17, 12, 1, 232), (17, 12, 2, 232), (17, 12, 3, 232),
   (17, 12, 4, 232), (17, 12, 5, 232), (17, 12, 6, 232), (17, 12, 7, 232), (17, 12, 8, 232),
   (17, 12, 9, 232), (17, 12, 10, 232), (17, 12, 11, 165), (17, 13, 0, 170), (17, 13, 1, 170),
   (17, 13, 2, 170), (17, 13, 3, 170), (17, 13, 4, 170), (17, 13, 5, 170), (17, 13, 6, 170),
   (17, 13, 7, 170), (17, 13, 8, 170), (17, 13, 9, 170), (17, 13, 10, 170), (17, 13, 11, 170),
   (17, 13, 12, 104), (17, 14, 0, 110), (17, 14, 1, 110), (17, 14, 2, 110), (17, 14, 3, 110),
   (17, 14, 4, 110), (17, 14, 5, 110), (17, 14, 6, 110), (17, 14, 7, 110), (17, 14, 8, 110),
   (17, 14, 9, 110), (17, 14, 10, 110), (17, 14, 11, 110), (17, 14, 12, 87), (17, 14, 13, 42),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 34),
   (17, 15, 10, 31), (17, 15, 11, 26), (17, 15, 12, 18), (17, 15, 13, 6)]

theorem tableRppW_17_3_1_pass :
    ∀ e ∈ tableRppW_17_3_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 49/16`, `M = 512`. -/
def tableRppW_17_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 545), (17, 3, 1, 545),
   (17, 3, 2, 393), (17, 4, 0, 549), (17, 4, 1, 549), (17, 4, 2, 549), (17, 4, 3, 417),
   (17, 5, 0, 544), (17, 5, 1, 544), (17, 5, 2, 544), (17, 5, 3, 544), (17, 5, 4, 421),
   (17, 6, 0, 525), (17, 6, 1, 525), (17, 6, 2, 525), (17, 6, 3, 525), (17, 6, 4, 525),
   (17, 6, 5, 416), (17, 7, 0, 494), (17, 7, 1, 494), (17, 7, 2, 494), (17, 7, 3, 494),
   (17, 7, 4, 494), (17, 7, 5, 494), (17, 7, 6, 397), (17, 8, 0, 453), (17, 8, 1, 453),
   (17, 8, 2, 453), (17, 8, 3, 453), (17, 8, 4, 453), (17, 8, 5, 453), (17, 8, 6, 453),
   (17, 8, 7, 366), (17, 9, 0, 405), (17, 9, 1, 405), (17, 9, 2, 405), (17, 9, 3, 405),
   (17, 9, 4, 405), (17, 9, 5, 405), (17, 9, 6, 405), (17, 9, 7, 405), (17, 9, 8, 325),
   (17, 10, 0, 351), (17, 10, 1, 351), (17, 10, 2, 351), (17, 10, 3, 351), (17, 10, 4, 351),
   (17, 10, 5, 351), (17, 10, 6, 351), (17, 10, 7, 351), (17, 10, 8, 351), (17, 10, 9, 277),
   (17, 11, 0, 293), (17, 11, 1, 293), (17, 11, 2, 293), (17, 11, 3, 293), (17, 11, 4, 293),
   (17, 11, 5, 293), (17, 11, 6, 293), (17, 11, 7, 293), (17, 11, 8, 293), (17, 11, 9, 293),
   (17, 11, 10, 223), (17, 12, 0, 232), (17, 12, 1, 232), (17, 12, 2, 232), (17, 12, 3, 232),
   (17, 12, 4, 232), (17, 12, 5, 232), (17, 12, 6, 232), (17, 12, 7, 232), (17, 12, 8, 232),
   (17, 12, 9, 232), (17, 12, 10, 232), (17, 12, 11, 165), (17, 13, 0, 170), (17, 13, 1, 170),
   (17, 13, 2, 170), (17, 13, 3, 170), (17, 13, 4, 170), (17, 13, 5, 170), (17, 13, 6, 170),
   (17, 13, 7, 170), (17, 13, 8, 170), (17, 13, 9, 170), (17, 13, 10, 170), (17, 13, 11, 170),
   (17, 13, 12, 104), (17, 14, 0, 110), (17, 14, 1, 110), (17, 14, 2, 110), (17, 14, 3, 110),
   (17, 14, 4, 110), (17, 14, 5, 110), (17, 14, 6, 110), (17, 14, 7, 110), (17, 14, 8, 110),
   (17, 14, 9, 110), (17, 14, 10, 110), (17, 14, 11, 110), (17, 14, 12, 87), (17, 14, 13, 42),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 37), (17, 15, 9, 34),
   (17, 15, 10, 30), (17, 15, 11, 25), (17, 15, 12, 18), (17, 15, 13, 6)]

theorem tableRppW_17_49_16_pass :
    ∀ e ∈ tableRppW_17_49_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 25/8`, `M = 512`. -/
def tableRppW_17_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 549), (17, 4, 1, 549), (17, 4, 2, 549), (17, 4, 3, 416),
   (17, 5, 0, 543), (17, 5, 1, 543), (17, 5, 2, 543), (17, 5, 3, 543), (17, 5, 4, 421),
   (17, 6, 0, 524), (17, 6, 1, 524), (17, 6, 2, 524), (17, 6, 3, 524), (17, 6, 4, 524),
   (17, 6, 5, 415), (17, 7, 0, 493), (17, 7, 1, 493), (17, 7, 2, 493), (17, 7, 3, 493),
   (17, 7, 4, 493), (17, 7, 5, 493), (17, 7, 6, 396), (17, 8, 0, 452), (17, 8, 1, 452),
   (17, 8, 2, 452), (17, 8, 3, 452), (17, 8, 4, 452), (17, 8, 5, 452), (17, 8, 6, 452),
   (17, 8, 7, 365), (17, 9, 0, 404), (17, 9, 1, 404), (17, 9, 2, 404), (17, 9, 3, 404),
   (17, 9, 4, 404), (17, 9, 5, 404), (17, 9, 6, 404), (17, 9, 7, 404), (17, 9, 8, 324),
   (17, 10, 0, 350), (17, 10, 1, 350), (17, 10, 2, 350), (17, 10, 3, 350), (17, 10, 4, 350),
   (17, 10, 5, 350), (17, 10, 6, 350), (17, 10, 7, 350), (17, 10, 8, 350), (17, 10, 9, 276),
   (17, 11, 0, 292), (17, 11, 1, 292), (17, 11, 2, 292), (17, 11, 3, 292), (17, 11, 4, 292),
   (17, 11, 5, 292), (17, 11, 6, 292), (17, 11, 7, 292), (17, 11, 8, 292), (17, 11, 9, 292),
   (17, 11, 10, 222), (17, 12, 0, 231), (17, 12, 1, 231), (17, 12, 2, 231), (17, 12, 3, 231),
   (17, 12, 4, 231), (17, 12, 5, 231), (17, 12, 6, 231), (17, 12, 7, 231), (17, 12, 8, 231),
   (17, 12, 9, 231), (17, 12, 10, 231), (17, 12, 11, 164), (17, 13, 0, 169), (17, 13, 1, 169),
   (17, 13, 2, 169), (17, 13, 3, 169), (17, 13, 4, 169), (17, 13, 5, 169), (17, 13, 6, 169),
   (17, 13, 7, 169), (17, 13, 8, 169), (17, 13, 9, 169), (17, 13, 10, 169), (17, 13, 11, 169),
   (17, 13, 12, 103), (17, 14, 0, 109), (17, 14, 1, 109), (17, 14, 2, 109), (17, 14, 3, 109),
   (17, 14, 4, 109), (17, 14, 5, 109), (17, 14, 6, 109), (17, 14, 7, 109), (17, 14, 8, 109),
   (17, 14, 9, 109), (17, 14, 10, 109), (17, 14, 11, 109), (17, 14, 12, 86), (17, 14, 13, 41),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 36), (17, 15, 9, 33),
   (17, 15, 10, 30), (17, 15, 11, 25), (17, 15, 12, 17), (17, 15, 13, 5)]

theorem tableRppW_17_25_8_pass :
    ∀ e ∈ tableRppW_17_25_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 13/4`, `M = 512`. -/
def tableRppW_17_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 548), (17, 4, 1, 548), (17, 4, 2, 548), (17, 4, 3, 416),
   (17, 5, 0, 541), (17, 5, 1, 541), (17, 5, 2, 541), (17, 5, 3, 541), (17, 5, 4, 420),
   (17, 6, 0, 522), (17, 6, 1, 522), (17, 6, 2, 522), (17, 6, 3, 522), (17, 6, 4, 522),
   (17, 6, 5, 413), (17, 7, 0, 491), (17, 7, 1, 491), (17, 7, 2, 491), (17, 7, 3, 491),
   (17, 7, 4, 491), (17, 7, 5, 491), (17, 7, 6, 394), (17, 8, 0, 451), (17, 8, 1, 451),
   (17, 8, 2, 451), (17, 8, 3, 451), (17, 8, 4, 451), (17, 8, 5, 451), (17, 8, 6, 451),
   (17, 8, 7, 363), (17, 9, 0, 402), (17, 9, 1, 402), (17, 9, 2, 402), (17, 9, 3, 402),
   (17, 9, 4, 402), (17, 9, 5, 402), (17, 9, 6, 402), (17, 9, 7, 402), (17, 9, 8, 323),
   (17, 10, 0, 349), (17, 10, 1, 349), (17, 10, 2, 349), (17, 10, 3, 349), (17, 10, 4, 349),
   (17, 10, 5, 349), (17, 10, 6, 349), (17, 10, 7, 349), (17, 10, 8, 349), (17, 10, 9, 274),
   (17, 11, 0, 291), (17, 11, 1, 291), (17, 11, 2, 291), (17, 11, 3, 291), (17, 11, 4, 291),
   (17, 11, 5, 291), (17, 11, 6, 291), (17, 11, 7, 291), (17, 11, 8, 291), (17, 11, 9, 291),
   (17, 11, 10, 221), (17, 12, 0, 230), (17, 12, 1, 230), (17, 12, 2, 230), (17, 12, 3, 230),
   (17, 12, 4, 230), (17, 12, 5, 230), (17, 12, 6, 230), (17, 12, 7, 230), (17, 12, 8, 230),
   (17, 12, 9, 230), (17, 12, 10, 230), (17, 12, 11, 163), (17, 13, 0, 168), (17, 13, 1, 168),
   (17, 13, 2, 168), (17, 13, 3, 168), (17, 13, 4, 168), (17, 13, 5, 168), (17, 13, 6, 168),
   (17, 13, 7, 168), (17, 13, 8, 168), (17, 13, 9, 168), (17, 13, 10, 168), (17, 13, 11, 168),
   (17, 13, 12, 102), (17, 14, 0, 108), (17, 14, 1, 108), (17, 14, 2, 108), (17, 14, 3, 108),
   (17, 14, 4, 108), (17, 14, 5, 108), (17, 14, 6, 108), (17, 14, 7, 108), (17, 14, 8, 108),
   (17, 14, 9, 108), (17, 14, 10, 108), (17, 14, 11, 108), (17, 14, 12, 85), (17, 14, 13, 40),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 36), (17, 15, 9, 33),
   (17, 15, 10, 29), (17, 15, 11, 24), (17, 15, 12, 17), (17, 15, 13, 4)]

theorem tableRppW_17_13_4_pass :
    ∀ e ∈ tableRppW_17_13_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 53/16`, `M = 512`. -/
def tableRppW_17_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 547), (17, 4, 1, 547), (17, 4, 2, 547), (17, 4, 3, 416),
   (17, 5, 0, 540), (17, 5, 1, 540), (17, 5, 2, 540), (17, 5, 3, 540), (17, 5, 4, 419),
   (17, 6, 0, 521), (17, 6, 1, 521), (17, 6, 2, 521), (17, 6, 3, 521), (17, 6, 4, 521),
   (17, 6, 5, 412), (17, 7, 0, 490), (17, 7, 1, 490), (17, 7, 2, 490), (17, 7, 3, 490),
   (17, 7, 4, 490), (17, 7, 5, 490), (17, 7, 6, 393), (17, 8, 0, 450), (17, 8, 1, 450),
   (17, 8, 2, 450), (17, 8, 3, 450), (17, 8, 4, 450), (17, 8, 5, 450), (17, 8, 6, 450),
   (17, 8, 7, 362), (17, 9, 0, 402), (17, 9, 1, 402), (17, 9, 2, 402), (17, 9, 3, 402),
   (17, 9, 4, 402), (17, 9, 5, 402), (17, 9, 6, 402), (17, 9, 7, 402), (17, 9, 8, 322),
   (17, 10, 0, 348), (17, 10, 1, 348), (17, 10, 2, 348), (17, 10, 3, 348), (17, 10, 4, 348),
   (17, 10, 5, 348), (17, 10, 6, 348), (17, 10, 7, 348), (17, 10, 8, 348), (17, 10, 9, 274),
   (17, 11, 0, 290), (17, 11, 1, 290), (17, 11, 2, 290), (17, 11, 3, 290), (17, 11, 4, 290),
   (17, 11, 5, 290), (17, 11, 6, 290), (17, 11, 7, 290), (17, 11, 8, 290), (17, 11, 9, 290),
   (17, 11, 10, 220), (17, 12, 0, 229), (17, 12, 1, 229), (17, 12, 2, 229), (17, 12, 3, 229),
   (17, 12, 4, 229), (17, 12, 5, 229), (17, 12, 6, 229), (17, 12, 7, 229), (17, 12, 8, 229),
   (17, 12, 9, 229), (17, 12, 10, 229), (17, 12, 11, 162), (17, 13, 0, 168), (17, 13, 1, 168),
   (17, 13, 2, 168), (17, 13, 3, 168), (17, 13, 4, 168), (17, 13, 5, 168), (17, 13, 6, 168),
   (17, 13, 7, 168), (17, 13, 8, 168), (17, 13, 9, 168), (17, 13, 10, 168), (17, 13, 11, 168),
   (17, 13, 12, 101), (17, 14, 0, 108), (17, 14, 1, 108), (17, 14, 2, 108), (17, 14, 3, 108),
   (17, 14, 4, 108), (17, 14, 5, 108), (17, 14, 6, 108), (17, 14, 7, 108), (17, 14, 8, 108),
   (17, 14, 9, 108), (17, 14, 10, 108), (17, 14, 11, 108), (17, 14, 12, 85), (17, 14, 13, 40),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 35), (17, 15, 9, 33),
   (17, 15, 10, 29), (17, 15, 11, 24), (17, 15, 12, 16), (17, 15, 13, 4)]

theorem tableRppW_17_53_16_pass :
    ∀ e ∈ tableRppW_17_53_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 27/8`, `M = 512`. -/
def tableRppW_17_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 547), (17, 4, 1, 547), (17, 4, 2, 547), (17, 4, 3, 416),
   (17, 5, 0, 539), (17, 5, 1, 539), (17, 5, 2, 539), (17, 5, 3, 539), (17, 5, 4, 419),
   (17, 6, 0, 520), (17, 6, 1, 520), (17, 6, 2, 520), (17, 6, 3, 520), (17, 6, 4, 520),
   (17, 6, 5, 411), (17, 7, 0, 489), (17, 7, 1, 489), (17, 7, 2, 489), (17, 7, 3, 489),
   (17, 7, 4, 489), (17, 7, 5, 489), (17, 7, 6, 392), (17, 8, 0, 449), (17, 8, 1, 449),
   (17, 8, 2, 449), (17, 8, 3, 449), (17, 8, 4, 449), (17, 8, 5, 449), (17, 8, 6, 449),
   (17, 8, 7, 361), (17, 9, 0, 401), (17, 9, 1, 401), (17, 9, 2, 401), (17, 9, 3, 401),
   (17, 9, 4, 401), (17, 9, 5, 401), (17, 9, 6, 401), (17, 9, 7, 401), (17, 9, 8, 321),
   (17, 10, 0, 347), (17, 10, 1, 347), (17, 10, 2, 347), (17, 10, 3, 347), (17, 10, 4, 347),
   (17, 10, 5, 347), (17, 10, 6, 347), (17, 10, 7, 347), (17, 10, 8, 347), (17, 10, 9, 273),
   (17, 11, 0, 289), (17, 11, 1, 289), (17, 11, 2, 289), (17, 11, 3, 289), (17, 11, 4, 289),
   (17, 11, 5, 289), (17, 11, 6, 289), (17, 11, 7, 289), (17, 11, 8, 289), (17, 11, 9, 289),
   (17, 11, 10, 219), (17, 12, 0, 229), (17, 12, 1, 229), (17, 12, 2, 229), (17, 12, 3, 229),
   (17, 12, 4, 229), (17, 12, 5, 229), (17, 12, 6, 229), (17, 12, 7, 229), (17, 12, 8, 229),
   (17, 12, 9, 229), (17, 12, 10, 229), (17, 12, 11, 161), (17, 13, 0, 167), (17, 13, 1, 167),
   (17, 13, 2, 167), (17, 13, 3, 167), (17, 13, 4, 167), (17, 13, 5, 167), (17, 13, 6, 167),
   (17, 13, 7, 167), (17, 13, 8, 167), (17, 13, 9, 167), (17, 13, 10, 167), (17, 13, 11, 167),
   (17, 13, 12, 101), (17, 14, 0, 108), (17, 14, 1, 108), (17, 14, 2, 108), (17, 14, 3, 108),
   (17, 14, 4, 108), (17, 14, 5, 108), (17, 14, 6, 108), (17, 14, 7, 108), (17, 14, 8, 108),
   (17, 14, 9, 108), (17, 14, 10, 108), (17, 14, 11, 108), (17, 14, 12, 84), (17, 14, 13, 39),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 35), (17, 15, 9, 32),
   (17, 15, 10, 29), (17, 15, 11, 24), (17, 15, 12, 16), (17, 15, 13, 4)]

theorem tableRppW_17_27_8_pass :
    ∀ e ∈ tableRppW_17_27_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 55/16`, `M = 512`. -/
def tableRppW_17_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 547), (17, 4, 1, 547), (17, 4, 2, 547), (17, 4, 3, 416),
   (17, 5, 0, 538), (17, 5, 1, 538), (17, 5, 2, 538), (17, 5, 3, 538), (17, 5, 4, 419),
   (17, 6, 0, 519), (17, 6, 1, 519), (17, 6, 2, 519), (17, 6, 3, 519), (17, 6, 4, 519),
   (17, 6, 5, 410), (17, 7, 0, 488), (17, 7, 1, 488), (17, 7, 2, 488), (17, 7, 3, 488),
   (17, 7, 4, 488), (17, 7, 5, 488), (17, 7, 6, 391), (17, 8, 0, 448), (17, 8, 1, 448),
   (17, 8, 2, 448), (17, 8, 3, 448), (17, 8, 4, 448), (17, 8, 5, 448), (17, 8, 6, 448),
   (17, 8, 7, 360), (17, 9, 0, 400), (17, 9, 1, 400), (17, 9, 2, 400), (17, 9, 3, 400),
   (17, 9, 4, 400), (17, 9, 5, 400), (17, 9, 6, 400), (17, 9, 7, 400), (17, 9, 8, 320),
   (17, 10, 0, 346), (17, 10, 1, 346), (17, 10, 2, 346), (17, 10, 3, 346), (17, 10, 4, 346),
   (17, 10, 5, 346), (17, 10, 6, 346), (17, 10, 7, 346), (17, 10, 8, 346), (17, 10, 9, 272),
   (17, 11, 0, 288), (17, 11, 1, 288), (17, 11, 2, 288), (17, 11, 3, 288), (17, 11, 4, 288),
   (17, 11, 5, 288), (17, 11, 6, 288), (17, 11, 7, 288), (17, 11, 8, 288), (17, 11, 9, 288),
   (17, 11, 10, 218), (17, 12, 0, 228), (17, 12, 1, 228), (17, 12, 2, 228), (17, 12, 3, 228),
   (17, 12, 4, 228), (17, 12, 5, 228), (17, 12, 6, 228), (17, 12, 7, 228), (17, 12, 8, 228),
   (17, 12, 9, 228), (17, 12, 10, 228), (17, 12, 11, 160), (17, 13, 0, 167), (17, 13, 1, 167),
   (17, 13, 2, 167), (17, 13, 3, 167), (17, 13, 4, 167), (17, 13, 5, 167), (17, 13, 6, 167),
   (17, 13, 7, 167), (17, 13, 8, 167), (17, 13, 9, 167), (17, 13, 10, 167), (17, 13, 11, 167),
   (17, 13, 12, 100), (17, 14, 0, 107), (17, 14, 1, 107), (17, 14, 2, 107), (17, 14, 3, 107),
   (17, 14, 4, 107), (17, 14, 5, 107), (17, 14, 6, 107), (17, 14, 7, 107), (17, 14, 8, 107),
   (17, 14, 9, 107), (17, 14, 10, 107), (17, 14, 11, 107), (17, 14, 12, 84), (17, 14, 13, 39),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 37), (17, 15, 8, 35), (17, 15, 9, 32),
   (17, 15, 10, 28), (17, 15, 11, 23), (17, 15, 12, 16), (17, 15, 13, 3)]

theorem tableRppW_17_55_16_pass :
    ∀ e ∈ tableRppW_17_55_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 57/16`, `M = 512`. -/
def tableRppW_17_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 547), (17, 4, 1, 547), (17, 4, 2, 547), (17, 4, 3, 416),
   (17, 5, 0, 537), (17, 5, 1, 537), (17, 5, 2, 537), (17, 5, 3, 537), (17, 5, 4, 419),
   (17, 6, 0, 518), (17, 6, 1, 518), (17, 6, 2, 518), (17, 6, 3, 518), (17, 6, 4, 518),
   (17, 6, 5, 409), (17, 7, 0, 487), (17, 7, 1, 487), (17, 7, 2, 487), (17, 7, 3, 487),
   (17, 7, 4, 487), (17, 7, 5, 487), (17, 7, 6, 390), (17, 8, 0, 446), (17, 8, 1, 446),
   (17, 8, 2, 446), (17, 8, 3, 446), (17, 8, 4, 446), (17, 8, 5, 446), (17, 8, 6, 446),
   (17, 8, 7, 359), (17, 9, 0, 399), (17, 9, 1, 399), (17, 9, 2, 399), (17, 9, 3, 399),
   (17, 9, 4, 399), (17, 9, 5, 399), (17, 9, 6, 399), (17, 9, 7, 399), (17, 9, 8, 318),
   (17, 10, 0, 345), (17, 10, 1, 345), (17, 10, 2, 345), (17, 10, 3, 345), (17, 10, 4, 345),
   (17, 10, 5, 345), (17, 10, 6, 345), (17, 10, 7, 345), (17, 10, 8, 345), (17, 10, 9, 271),
   (17, 11, 0, 287), (17, 11, 1, 287), (17, 11, 2, 287), (17, 11, 3, 287), (17, 11, 4, 287),
   (17, 11, 5, 287), (17, 11, 6, 287), (17, 11, 7, 287), (17, 11, 8, 287), (17, 11, 9, 287),
   (17, 11, 10, 217), (17, 12, 0, 227), (17, 12, 1, 227), (17, 12, 2, 227), (17, 12, 3, 227),
   (17, 12, 4, 227), (17, 12, 5, 227), (17, 12, 6, 227), (17, 12, 7, 227), (17, 12, 8, 227),
   (17, 12, 9, 227), (17, 12, 10, 227), (17, 12, 11, 159), (17, 13, 0, 166), (17, 13, 1, 166),
   (17, 13, 2, 166), (17, 13, 3, 166), (17, 13, 4, 166), (17, 13, 5, 166), (17, 13, 6, 166),
   (17, 13, 7, 166), (17, 13, 8, 166), (17, 13, 9, 166), (17, 13, 10, 166), (17, 13, 11, 166),
   (17, 13, 12, 99), (17, 14, 0, 107), (17, 14, 1, 107), (17, 14, 2, 107), (17, 14, 3, 107),
   (17, 14, 4, 107), (17, 14, 5, 107), (17, 14, 6, 107), (17, 14, 7, 107), (17, 14, 8, 107),
   (17, 14, 9, 107), (17, 14, 10, 107), (17, 14, 11, 107), (17, 14, 12, 83), (17, 14, 13, 38),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 36), (17, 15, 8, 34), (17, 15, 9, 31),
   (17, 15, 10, 28), (17, 15, 11, 23), (17, 15, 12, 15), (17, 15, 13, 3)]

theorem tableRppW_17_57_16_pass :
    ∀ e ∈ tableRppW_17_57_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 63/16`, `M = 512`. -/
def tableRppW_17_63_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 546), (17, 4, 1, 546), (17, 4, 2, 546), (17, 4, 3, 416),
   (17, 5, 0, 533), (17, 5, 1, 533), (17, 5, 2, 533), (17, 5, 3, 533), (17, 5, 4, 418),
   (17, 6, 0, 513), (17, 6, 1, 513), (17, 6, 2, 513), (17, 6, 3, 513), (17, 6, 4, 513),
   (17, 6, 5, 405), (17, 7, 0, 482), (17, 7, 1, 482), (17, 7, 2, 482), (17, 7, 3, 482),
   (17, 7, 4, 482), (17, 7, 5, 482), (17, 7, 6, 385), (17, 8, 0, 442), (17, 8, 1, 442),
   (17, 8, 2, 442), (17, 8, 3, 442), (17, 8, 4, 442), (17, 8, 5, 442), (17, 8, 6, 442),
   (17, 8, 7, 354), (17, 9, 0, 394), (17, 9, 1, 394), (17, 9, 2, 394), (17, 9, 3, 394),
   (17, 9, 4, 394), (17, 9, 5, 394), (17, 9, 6, 394), (17, 9, 7, 394), (17, 9, 8, 314),
   (17, 10, 0, 341), (17, 10, 1, 341), (17, 10, 2, 341), (17, 10, 3, 341), (17, 10, 4, 341),
   (17, 10, 5, 341), (17, 10, 6, 341), (17, 10, 7, 341), (17, 10, 8, 341), (17, 10, 9, 266),
   (17, 11, 0, 284), (17, 11, 1, 284), (17, 11, 2, 284), (17, 11, 3, 284), (17, 11, 4, 284),
   (17, 11, 5, 284), (17, 11, 6, 284), (17, 11, 7, 284), (17, 11, 8, 284), (17, 11, 9, 284),
   (17, 11, 10, 213), (17, 12, 0, 224), (17, 12, 1, 224), (17, 12, 2, 224), (17, 12, 3, 224),
   (17, 12, 4, 224), (17, 12, 5, 224), (17, 12, 6, 224), (17, 12, 7, 224), (17, 12, 8, 224),
   (17, 12, 9, 224), (17, 12, 10, 224), (17, 12, 11, 156), (17, 13, 0, 163), (17, 13, 1, 163),
   (17, 13, 2, 163), (17, 13, 3, 163), (17, 13, 4, 163), (17, 13, 5, 163), (17, 13, 6, 163),
   (17, 13, 7, 163), (17, 13, 8, 163), (17, 13, 9, 163), (17, 13, 10, 163), (17, 13, 11, 163),
   (17, 13, 12, 96), (17, 14, 0, 105), (17, 14, 1, 105), (17, 14, 2, 105), (17, 14, 3, 105),
   (17, 14, 4, 105), (17, 14, 5, 105), (17, 14, 6, 105), (17, 14, 7, 105), (17, 14, 8, 105),
   (17, 14, 9, 105), (17, 14, 10, 105), (17, 14, 11, 105), (17, 14, 12, 81), (17, 14, 13, 35),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 37), (17, 15, 7, 35), (17, 15, 8, 33), (17, 15, 9, 30),
   (17, 15, 10, 26), (17, 15, 11, 21), (17, 15, 12, 13), (17, 15, 13, 1)]

theorem tableRppW_17_63_16_pass :
    ∀ e ∈ tableRppW_17_63_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 65/16`, `M = 512`. -/
def tableRppW_17_65_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 546), (17, 4, 1, 546), (17, 4, 2, 546), (17, 4, 3, 416),
   (17, 5, 0, 533), (17, 5, 1, 533), (17, 5, 2, 533), (17, 5, 3, 533), (17, 5, 4, 418),
   (17, 6, 0, 511), (17, 6, 1, 511), (17, 6, 2, 511), (17, 6, 3, 511), (17, 6, 4, 511),
   (17, 6, 5, 405), (17, 7, 0, 481), (17, 7, 1, 481), (17, 7, 2, 481), (17, 7, 3, 481),
   (17, 7, 4, 481), (17, 7, 5, 481), (17, 7, 6, 383), (17, 8, 0, 440), (17, 8, 1, 440),
   (17, 8, 2, 440), (17, 8, 3, 440), (17, 8, 4, 440), (17, 8, 5, 440), (17, 8, 6, 440),
   (17, 8, 7, 353), (17, 9, 0, 393), (17, 9, 1, 393), (17, 9, 2, 393), (17, 9, 3, 393),
   (17, 9, 4, 393), (17, 9, 5, 393), (17, 9, 6, 393), (17, 9, 7, 393), (17, 9, 8, 312),
   (17, 10, 0, 340), (17, 10, 1, 340), (17, 10, 2, 340), (17, 10, 3, 340), (17, 10, 4, 340),
   (17, 10, 5, 340), (17, 10, 6, 340), (17, 10, 7, 340), (17, 10, 8, 340), (17, 10, 9, 265),
   (17, 11, 0, 283), (17, 11, 1, 283), (17, 11, 2, 283), (17, 11, 3, 283), (17, 11, 4, 283),
   (17, 11, 5, 283), (17, 11, 6, 283), (17, 11, 7, 283), (17, 11, 8, 283), (17, 11, 9, 283),
   (17, 11, 10, 212), (17, 12, 0, 223), (17, 12, 1, 223), (17, 12, 2, 223), (17, 12, 3, 223),
   (17, 12, 4, 223), (17, 12, 5, 223), (17, 12, 6, 223), (17, 12, 7, 223), (17, 12, 8, 223),
   (17, 12, 9, 223), (17, 12, 10, 223), (17, 12, 11, 155), (17, 13, 0, 162), (17, 13, 1, 162),
   (17, 13, 2, 162), (17, 13, 3, 162), (17, 13, 4, 162), (17, 13, 5, 162), (17, 13, 6, 162),
   (17, 13, 7, 162), (17, 13, 8, 162), (17, 13, 9, 162), (17, 13, 10, 162), (17, 13, 11, 162),
   (17, 13, 12, 95), (17, 14, 0, 104), (17, 14, 1, 104), (17, 14, 2, 104), (17, 14, 3, 104),
   (17, 14, 4, 104), (17, 14, 5, 104), (17, 14, 6, 104), (17, 14, 7, 104), (17, 14, 8, 104),
   (17, 14, 9, 104), (17, 14, 10, 104), (17, 14, 11, 104), (17, 14, 12, 80), (17, 14, 13, 34),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 37),
   (17, 15, 5, 37), (17, 15, 6, 36), (17, 15, 7, 34), (17, 15, 8, 32), (17, 15, 9, 29),
   (17, 15, 10, 26), (17, 15, 11, 21), (17, 15, 12, 13), (17, 15, 13, 0)]

theorem tableRppW_17_65_16_pass :
    ∀ e ∈ tableRppW_17_65_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 81/16`, `M = 512`. -/
def tableRppW_17_81_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 546), (17, 4, 1, 546), (17, 4, 2, 546), (17, 4, 3, 416),
   (17, 5, 0, 532), (17, 5, 1, 532), (17, 5, 2, 532), (17, 5, 3, 532), (17, 5, 4, 418),
   (17, 6, 0, 505), (17, 6, 1, 505), (17, 6, 2, 505), (17, 6, 3, 505), (17, 6, 4, 505),
   (17, 6, 5, 404), (17, 7, 0, 470), (17, 7, 1, 470), (17, 7, 2, 470), (17, 7, 3, 470),
   (17, 7, 4, 470), (17, 7, 5, 470), (17, 7, 6, 377), (17, 8, 0, 431), (17, 8, 1, 431),
   (17, 8, 2, 431), (17, 8, 3, 431), (17, 8, 4, 431), (17, 8, 5, 431), (17, 8, 6, 431),
   (17, 8, 7, 342), (17, 9, 0, 384), (17, 9, 1, 384), (17, 9, 2, 384), (17, 9, 3, 384),
   (17, 9, 4, 384), (17, 9, 5, 384), (17, 9, 6, 384), (17, 9, 7, 384), (17, 9, 8, 303),
   (17, 10, 0, 332), (17, 10, 1, 332), (17, 10, 2, 332), (17, 10, 3, 332), (17, 10, 4, 332),
   (17, 10, 5, 332), (17, 10, 6, 332), (17, 10, 7, 332), (17, 10, 8, 332), (17, 10, 9, 256),
   (17, 11, 0, 275), (17, 11, 1, 275), (17, 11, 2, 275), (17, 11, 3, 275), (17, 11, 4, 275),
   (17, 11, 5, 275), (17, 11, 6, 275), (17, 11, 7, 275), (17, 11, 8, 275), (17, 11, 9, 275),
   (17, 11, 10, 204), (17, 12, 0, 216), (17, 12, 1, 216), (17, 12, 2, 216), (17, 12, 3, 216),
   (17, 12, 4, 216), (17, 12, 5, 216), (17, 12, 6, 216), (17, 12, 7, 216), (17, 12, 8, 216),
   (17, 12, 9, 216), (17, 12, 10, 216), (17, 12, 11, 147), (17, 13, 0, 157), (17, 13, 1, 157),
   (17, 13, 2, 157), (17, 13, 3, 157), (17, 13, 4, 157), (17, 13, 5, 157), (17, 13, 6, 157),
   (17, 13, 7, 157), (17, 13, 8, 157), (17, 13, 9, 157), (17, 13, 10, 157), (17, 13, 11, 157),
   (17, 13, 12, 88), (17, 14, 0, 100), (17, 14, 1, 100), (17, 14, 2, 100), (17, 14, 3, 100),
   (17, 14, 4, 100), (17, 14, 5, 100), (17, 14, 6, 100), (17, 14, 7, 100), (17, 14, 8, 100),
   (17, 14, 9, 100), (17, 14, 10, 100), (17, 14, 11, 100), (17, 14, 12, 76), (17, 14, 13, 29),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 37), (17, 15, 3, 37), (17, 15, 4, 36),
   (17, 15, 5, 35), (17, 15, 6, 33), (17, 15, 7, 32), (17, 15, 8, 29), (17, 15, 9, 26),
   (17, 15, 10, 23), (17, 15, 11, 17), (17, 15, 12, 10)]

theorem tableRppW_17_81_16_pass :
    ∀ e ∈ tableRppW_17_81_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((81 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 6/1`, `M = 512`. -/
def tableRppW_17_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 546), (17, 4, 1, 546), (17, 4, 2, 546), (17, 4, 3, 416),
   (17, 5, 0, 532), (17, 5, 1, 532), (17, 5, 2, 532), (17, 5, 3, 532), (17, 5, 4, 418),
   (17, 6, 0, 505), (17, 6, 1, 505), (17, 6, 2, 505), (17, 6, 3, 505), (17, 6, 4, 505),
   (17, 6, 5, 404), (17, 7, 0, 469), (17, 7, 1, 469), (17, 7, 2, 469), (17, 7, 3, 469),
   (17, 7, 4, 469), (17, 7, 5, 469), (17, 7, 6, 377), (17, 8, 0, 425), (17, 8, 1, 425),
   (17, 8, 2, 425), (17, 8, 3, 425), (17, 8, 4, 425), (17, 8, 5, 425), (17, 8, 6, 425),
   (17, 8, 7, 341), (17, 9, 0, 377), (17, 9, 1, 377), (17, 9, 2, 377), (17, 9, 3, 377),
   (17, 9, 4, 377), (17, 9, 5, 377), (17, 9, 6, 377), (17, 9, 7, 377), (17, 9, 8, 297),
   (17, 10, 0, 325), (17, 10, 1, 325), (17, 10, 2, 325), (17, 10, 3, 325), (17, 10, 4, 325),
   (17, 10, 5, 325), (17, 10, 6, 325), (17, 10, 7, 325), (17, 10, 8, 325), (17, 10, 9, 249),
   (17, 11, 0, 270), (17, 11, 1, 270), (17, 11, 2, 270), (17, 11, 3, 270), (17, 11, 4, 270),
   (17, 11, 5, 270), (17, 11, 6, 270), (17, 11, 7, 270), (17, 11, 8, 270), (17, 11, 9, 270),
   (17, 11, 10, 197), (17, 12, 0, 212), (17, 12, 1, 212), (17, 12, 2, 212), (17, 12, 3, 212),
   (17, 12, 4, 212), (17, 12, 5, 212), (17, 12, 6, 212), (17, 12, 7, 212), (17, 12, 8, 212),
   (17, 12, 9, 212), (17, 12, 10, 212), (17, 12, 11, 142), (17, 13, 0, 153), (17, 13, 1, 153),
   (17, 13, 2, 153), (17, 13, 3, 153), (17, 13, 4, 153), (17, 13, 5, 153), (17, 13, 6, 153),
   (17, 13, 7, 153), (17, 13, 8, 153), (17, 13, 9, 153), (17, 13, 10, 153), (17, 13, 11, 153),
   (17, 13, 12, 84), (17, 14, 0, 97), (17, 14, 1, 97), (17, 14, 2, 97), (17, 14, 3, 97),
   (17, 14, 4, 97), (17, 14, 5, 97), (17, 14, 6, 97), (17, 14, 7, 97), (17, 14, 8, 97),
   (17, 14, 9, 97), (17, 14, 10, 97), (17, 14, 11, 97), (17, 14, 12, 73), (17, 14, 13, 25),
   (17, 15, 0, 36), (17, 15, 1, 37), (17, 15, 2, 36), (17, 15, 3, 35), (17, 15, 4, 34),
   (17, 15, 5, 33), (17, 15, 6, 31), (17, 15, 7, 30), (17, 15, 8, 27), (17, 15, 9, 24),
   (17, 15, 10, 21), (17, 15, 11, 15), (17, 15, 12, 7)]

theorem tableRppW_17_6_1_pass :
    ∀ e ∈ tableRppW_17_6_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 17`, `W_hi = 9/1`, `M = 512`. -/
def tableRppW_17_9_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 209), (17, 2, 0, 521), (17, 2, 1, 330), (17, 3, 0, 544), (17, 3, 1, 544),
   (17, 3, 2, 393), (17, 4, 0, 546), (17, 4, 1, 546), (17, 4, 2, 546), (17, 4, 3, 416),
   (17, 5, 0, 532), (17, 5, 1, 532), (17, 5, 2, 532), (17, 5, 3, 532), (17, 5, 4, 418),
   (17, 6, 0, 505), (17, 6, 1, 505), (17, 6, 2, 505), (17, 6, 3, 505), (17, 6, 4, 505),
   (17, 6, 5, 404), (17, 7, 0, 469), (17, 7, 1, 469), (17, 7, 2, 469), (17, 7, 3, 469),
   (17, 7, 4, 469), (17, 7, 5, 469), (17, 7, 6, 377), (17, 8, 0, 425), (17, 8, 1, 425),
   (17, 8, 2, 425), (17, 8, 3, 425), (17, 8, 4, 425), (17, 8, 5, 425), (17, 8, 6, 425),
   (17, 8, 7, 341), (17, 9, 0, 376), (17, 9, 1, 376), (17, 9, 2, 376), (17, 9, 3, 376),
   (17, 9, 4, 376), (17, 9, 5, 376), (17, 9, 6, 376), (17, 9, 7, 376), (17, 9, 8, 297),
   (17, 10, 0, 322), (17, 10, 1, 322), (17, 10, 2, 322), (17, 10, 3, 322), (17, 10, 4, 322),
   (17, 10, 5, 322), (17, 10, 6, 322), (17, 10, 7, 322), (17, 10, 8, 322), (17, 10, 9, 248),
   (17, 11, 0, 265), (17, 11, 1, 265), (17, 11, 2, 265), (17, 11, 3, 265), (17, 11, 4, 265),
   (17, 11, 5, 265), (17, 11, 6, 265), (17, 11, 7, 265), (17, 11, 8, 265), (17, 11, 9, 265),
   (17, 11, 10, 194), (17, 12, 0, 206), (17, 12, 1, 206), (17, 12, 2, 206), (17, 12, 3, 206),
   (17, 12, 4, 206), (17, 12, 5, 206), (17, 12, 6, 206), (17, 12, 7, 206), (17, 12, 8, 206),
   (17, 12, 9, 206), (17, 12, 10, 206), (17, 12, 11, 137), (17, 13, 0, 148), (17, 13, 1, 148),
   (17, 13, 2, 148), (17, 13, 3, 148), (17, 13, 4, 148), (17, 13, 5, 148), (17, 13, 6, 148),
   (17, 13, 7, 148), (17, 13, 8, 148), (17, 13, 9, 148), (17, 13, 10, 148), (17, 13, 11, 148),
   (17, 13, 12, 78), (17, 14, 0, 93), (17, 14, 1, 93), (17, 14, 2, 93), (17, 14, 3, 93),
   (17, 14, 4, 93), (17, 14, 5, 93), (17, 14, 6, 93), (17, 14, 7, 93), (17, 14, 8, 93),
   (17, 14, 9, 93), (17, 14, 10, 93), (17, 14, 11, 93), (17, 14, 12, 69), (17, 14, 13, 20),
   (17, 15, 0, 36), (17, 15, 1, 35), (17, 15, 2, 34), (17, 15, 3, 33), (17, 15, 4, 32),
   (17, 15, 5, 31), (17, 15, 6, 29), (17, 15, 7, 27), (17, 15, 8, 25), (17, 15, 9, 22),
   (17, 15, 10, 18), (17, 15, 11, 12), (17, 15, 12, 4)]

theorem tableRppW_17_9_1_pass :
    ∀ e ∈ tableRppW_17_9_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 17..17`, `M = 512`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (17, (25 : ℚ) / 16, tableRppW_17_25_16),
  (17, (13 : ℚ) / 8, tableRppW_17_13_8),
  (17, (27 : ℚ) / 16, tableRppW_17_27_16),
  (17, (7 : ℚ) / 4, tableRppW_17_7_4),
  (17, (29 : ℚ) / 16, tableRppW_17_29_16),
  (17, (15 : ℚ) / 8, tableRppW_17_15_8),
  (17, (31 : ℚ) / 16, tableRppW_17_31_16),
  (17, (2 : ℚ), tableRppW_17_2_1),
  (17, (33 : ℚ) / 16, tableRppW_17_33_16),
  (17, (17 : ℚ) / 8, tableRppW_17_17_8),
  (17, (35 : ℚ) / 16, tableRppW_17_35_16),
  (17, (9 : ℚ) / 4, tableRppW_17_9_4),
  (17, (37 : ℚ) / 16, tableRppW_17_37_16),
  (17, (19 : ℚ) / 8, tableRppW_17_19_8),
  (17, (39 : ℚ) / 16, tableRppW_17_39_16),
  (17, (5 : ℚ) / 2, tableRppW_17_5_2),
  (17, (41 : ℚ) / 16, tableRppW_17_41_16),
  (17, (21 : ℚ) / 8, tableRppW_17_21_8),
  (17, (43 : ℚ) / 16, tableRppW_17_43_16),
  (17, (11 : ℚ) / 4, tableRppW_17_11_4),
  (17, (45 : ℚ) / 16, tableRppW_17_45_16),
  (17, (23 : ℚ) / 8, tableRppW_17_23_8),
  (17, (47 : ℚ) / 16, tableRppW_17_47_16),
  (17, (3 : ℚ), tableRppW_17_3_1),
  (17, (49 : ℚ) / 16, tableRppW_17_49_16),
  (17, (25 : ℚ) / 8, tableRppW_17_25_8),
  (17, (13 : ℚ) / 4, tableRppW_17_13_4),
  (17, (53 : ℚ) / 16, tableRppW_17_53_16),
  (17, (27 : ℚ) / 8, tableRppW_17_27_8),
  (17, (55 : ℚ) / 16, tableRppW_17_55_16),
  (17, (57 : ℚ) / 16, tableRppW_17_57_16),
  (17, (63 : ℚ) / 16, tableRppW_17_63_16),
  (17, (65 : ℚ) / 16, tableRppW_17_65_16),
  (17, (81 : ℚ) / 16, tableRppW_17_81_16),
  (17, (6 : ℚ), tableRppW_17_6_1),
  (17, (9 : ℚ), tableRppW_17_9_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 128 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_17_25_16_pass e he
  · exact tableRppW_17_13_8_pass e he
  · exact tableRppW_17_27_16_pass e he
  · exact tableRppW_17_7_4_pass e he
  · exact tableRppW_17_29_16_pass e he
  · exact tableRppW_17_15_8_pass e he
  · exact tableRppW_17_31_16_pass e he
  · exact tableRppW_17_2_1_pass e he
  · exact tableRppW_17_33_16_pass e he
  · exact tableRppW_17_17_8_pass e he
  · exact tableRppW_17_35_16_pass e he
  · exact tableRppW_17_9_4_pass e he
  · exact tableRppW_17_37_16_pass e he
  · exact tableRppW_17_19_8_pass e he
  · exact tableRppW_17_39_16_pass e he
  · exact tableRppW_17_5_2_pass e he
  · exact tableRppW_17_41_16_pass e he
  · exact tableRppW_17_21_8_pass e he
  · exact tableRppW_17_43_16_pass e he
  · exact tableRppW_17_11_4_pass e he
  · exact tableRppW_17_45_16_pass e he
  · exact tableRppW_17_23_8_pass e he
  · exact tableRppW_17_47_16_pass e he
  · exact tableRppW_17_3_1_pass e he
  · exact tableRppW_17_49_16_pass e he
  · exact tableRppW_17_25_8_pass e he
  · exact tableRppW_17_13_4_pass e he
  · exact tableRppW_17_53_16_pass e he
  · exact tableRppW_17_27_8_pass e he
  · exact tableRppW_17_55_16_pass e he
  · exact tableRppW_17_57_16_pass e he
  · exact tableRppW_17_63_16_pass e he
  · exact tableRppW_17_65_16_pass e he
  · exact tableRppW_17_81_16_pass e he
  · exact tableRppW_17_6_1_pass e he
  · exact tableRppW_17_9_1_pass e he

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

end LonelyRunner.BudgetTablesW17
