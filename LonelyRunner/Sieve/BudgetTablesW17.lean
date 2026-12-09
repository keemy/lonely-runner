module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 17..17`, `Q = 256`, `ρmin = 2`, `M = 2048`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 256 2 n j s a 2048 W_hi` shifts across `n = 17..17` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQD` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW17

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 17`) -/

def certRowsW_17_25_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1044)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c0_pass :
    ∀ e ∈ certRowsW_17_25_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1121), (17, 3, 1, 1121), (17, 3, 2, 788)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c1_pass :
    ∀ e ∈ certRowsW_17_25_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1155), (17, 4, 1, 1155), (17, 4, 2, 1155), (17, 4, 3, 865)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c2_pass :
    ∀ e ∈ certRowsW_17_25_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1148), (17, 5, 1, 1148), (17, 5, 2, 1148), (17, 5, 3, 1148), (17, 5, 4, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c3_pass :
    ∀ e ∈ certRowsW_17_25_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1111), (17, 6, 1, 1111), (17, 6, 2, 1111), (17, 6, 3, 1111), (17, 6, 4, 1111),
   (17, 6, 5, 892)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c4_pass :
    ∀ e ∈ certRowsW_17_25_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1048), (17, 7, 1, 1048), (17, 7, 2, 1048), (17, 7, 3, 1048), (17, 7, 4, 1048),
   (17, 7, 5, 1048), (17, 7, 6, 855)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c5_pass :
    ∀ e ∈ certRowsW_17_25_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 966), (17, 8, 1, 966), (17, 8, 2, 966), (17, 8, 3, 966), (17, 8, 4, 966),
   (17, 8, 5, 966), (17, 8, 6, 966), (17, 8, 7, 792)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c6_pass :
    ∀ e ∈ certRowsW_17_25_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 867), (17, 9, 1, 867), (17, 9, 2, 867), (17, 9, 3, 867), (17, 9, 4, 867),
   (17, 9, 5, 867), (17, 9, 6, 867), (17, 9, 7, 867), (17, 9, 8, 710)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c7_pass :
    ∀ e ∈ certRowsW_17_25_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 757), (17, 10, 1, 757), (17, 10, 2, 757), (17, 10, 3, 757), (17, 10, 4, 757),
   (17, 10, 5, 757), (17, 10, 6, 757), (17, 10, 7, 757), (17, 10, 8, 757), (17, 10, 9, 611)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c8_pass :
    ∀ e ∈ certRowsW_17_25_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 636), (17, 11, 1, 636), (17, 11, 2, 636), (17, 11, 3, 636), (17, 11, 4, 636),
   (17, 11, 5, 636), (17, 11, 6, 636), (17, 11, 7, 636), (17, 11, 8, 636), (17, 11, 9, 636),
   (17, 11, 10, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c9_pass :
    ∀ e ∈ certRowsW_17_25_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 510), (17, 12, 1, 510), (17, 12, 2, 510), (17, 12, 3, 510), (17, 12, 4, 510),
   (17, 12, 5, 510), (17, 12, 6, 510), (17, 12, 7, 510), (17, 12, 8, 510), (17, 12, 9, 510),
   (17, 12, 10, 510), (17, 12, 11, 380)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c10_pass :
    ∀ e ∈ certRowsW_17_25_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 381), (17, 13, 1, 381), (17, 13, 2, 381), (17, 13, 3, 381), (17, 13, 4, 381),
   (17, 13, 5, 381), (17, 13, 6, 381), (17, 13, 7, 381), (17, 13, 8, 381), (17, 13, 9, 381),
   (17, 13, 10, 381), (17, 13, 11, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c11_pass :
    ∀ e ∈ certRowsW_17_25_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 254)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c12_pass :
    ∀ e ∈ certRowsW_17_25_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 253), (17, 14, 1, 253), (17, 14, 2, 253), (17, 14, 3, 253), (17, 14, 4, 253),
   (17, 14, 5, 253), (17, 14, 6, 253), (17, 14, 7, 253), (17, 14, 8, 253), (17, 14, 9, 253),
   (17, 14, 10, 253), (17, 14, 11, 253)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c13_pass :
    ∀ e ∈ certRowsW_17_25_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c13 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 210), (17, 14, 13, 125)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c14_pass :
    ∀ e ∈ certRowsW_17_25_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c14 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 65), (17, 15, 13, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_16_c15_pass :
    ∀ e ∈ certRowsW_17_25_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_16_c15 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_17_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1118), (17, 3, 1, 1118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c0_pass :
    ∀ e ∈ certRowsW_17_13_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1152), (17, 4, 1, 1152), (17, 4, 2, 1152), (17, 4, 3, 862)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c1_pass :
    ∀ e ∈ certRowsW_17_13_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1145), (17, 5, 1, 1145), (17, 5, 2, 1145), (17, 5, 3, 1145), (17, 5, 4, 896)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c2_pass :
    ∀ e ∈ certRowsW_17_13_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1108), (17, 6, 1, 1108), (17, 6, 2, 1108), (17, 6, 3, 1108), (17, 6, 4, 1108),
   (17, 6, 5, 889)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c3_pass :
    ∀ e ∈ certRowsW_17_13_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1045), (17, 7, 1, 1045), (17, 7, 2, 1045), (17, 7, 3, 1045), (17, 7, 4, 1045),
   (17, 7, 5, 1045), (17, 7, 6, 852)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c4_pass :
    ∀ e ∈ certRowsW_17_13_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 962), (17, 8, 1, 962), (17, 8, 2, 962), (17, 8, 3, 962), (17, 8, 4, 962),
   (17, 8, 5, 962), (17, 8, 6, 962), (17, 8, 7, 789)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c5_pass :
    ∀ e ∈ certRowsW_17_13_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 864), (17, 9, 1, 864), (17, 9, 2, 864), (17, 9, 3, 864), (17, 9, 4, 864),
   (17, 9, 5, 864), (17, 9, 6, 864), (17, 9, 7, 864), (17, 9, 8, 706)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c6_pass :
    ∀ e ∈ certRowsW_17_13_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 754), (17, 10, 1, 754), (17, 10, 2, 754), (17, 10, 3, 754), (17, 10, 4, 754),
   (17, 10, 5, 754), (17, 10, 6, 754), (17, 10, 7, 754), (17, 10, 8, 754), (17, 10, 9, 608)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c7_pass :
    ∀ e ∈ certRowsW_17_13_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 634), (17, 11, 1, 634), (17, 11, 2, 634), (17, 11, 3, 634), (17, 11, 4, 634),
   (17, 11, 5, 634), (17, 11, 6, 634), (17, 11, 7, 634), (17, 11, 8, 634), (17, 11, 9, 634),
   (17, 11, 10, 498)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c8_pass :
    ∀ e ∈ certRowsW_17_13_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 507), (17, 12, 1, 507), (17, 12, 2, 507), (17, 12, 3, 507), (17, 12, 4, 507),
   (17, 12, 5, 507), (17, 12, 6, 507), (17, 12, 7, 507), (17, 12, 8, 507), (17, 12, 9, 507),
   (17, 12, 10, 507), (17, 12, 11, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c9_pass :
    ∀ e ∈ certRowsW_17_13_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 378), (17, 13, 1, 378), (17, 13, 2, 378), (17, 13, 3, 378), (17, 13, 4, 378),
   (17, 13, 5, 378), (17, 13, 6, 378), (17, 13, 7, 378), (17, 13, 8, 378), (17, 13, 9, 378),
   (17, 13, 10, 378), (17, 13, 11, 378)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c10_pass :
    ∀ e ∈ certRowsW_17_13_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 251)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c11_pass :
    ∀ e ∈ certRowsW_17_13_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 251), (17, 14, 1, 251), (17, 14, 2, 251), (17, 14, 3, 251), (17, 14, 4, 251),
   (17, 14, 5, 251), (17, 14, 6, 251), (17, 14, 7, 251), (17, 14, 8, 251), (17, 14, 9, 251),
   (17, 14, 10, 251), (17, 14, 11, 251)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c12_pass :
    ∀ e ∈ certRowsW_17_13_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 208), (17, 14, 13, 122)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c13_pass :
    ∀ e ∈ certRowsW_17_13_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c13 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_13_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 63), (17, 15, 13, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_8_c14_pass :
    ∀ e ∈ certRowsW_17_13_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_8_c14 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1115), (17, 3, 1, 1115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c0_pass :
    ∀ e ∈ certRowsW_17_27_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1149), (17, 4, 1, 1149), (17, 4, 2, 1149), (17, 4, 3, 859)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c1_pass :
    ∀ e ∈ certRowsW_17_27_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1142), (17, 5, 1, 1142), (17, 5, 2, 1142), (17, 5, 3, 1142), (17, 5, 4, 893)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c2_pass :
    ∀ e ∈ certRowsW_17_27_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1105), (17, 6, 1, 1105), (17, 6, 2, 1105), (17, 6, 3, 1105), (17, 6, 4, 1105),
   (17, 6, 5, 886)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c3_pass :
    ∀ e ∈ certRowsW_17_27_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1042), (17, 7, 1, 1042), (17, 7, 2, 1042), (17, 7, 3, 1042), (17, 7, 4, 1042),
   (17, 7, 5, 1042), (17, 7, 6, 849)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c4_pass :
    ∀ e ∈ certRowsW_17_27_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 959), (17, 8, 1, 959), (17, 8, 2, 959), (17, 8, 3, 959), (17, 8, 4, 959),
   (17, 8, 5, 959), (17, 8, 6, 959), (17, 8, 7, 786)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c5_pass :
    ∀ e ∈ certRowsW_17_27_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 861), (17, 9, 1, 861), (17, 9, 2, 861), (17, 9, 3, 861), (17, 9, 4, 861),
   (17, 9, 5, 861), (17, 9, 6, 861), (17, 9, 7, 861), (17, 9, 8, 703)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c6_pass :
    ∀ e ∈ certRowsW_17_27_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 751), (17, 10, 1, 751), (17, 10, 2, 751), (17, 10, 3, 751), (17, 10, 4, 751),
   (17, 10, 5, 751), (17, 10, 6, 751), (17, 10, 7, 751), (17, 10, 8, 751), (17, 10, 9, 605)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c7_pass :
    ∀ e ∈ certRowsW_17_27_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 631), (17, 11, 1, 631), (17, 11, 2, 631), (17, 11, 3, 631), (17, 11, 4, 631),
   (17, 11, 5, 631), (17, 11, 6, 631), (17, 11, 7, 631), (17, 11, 8, 631), (17, 11, 9, 631),
   (17, 11, 10, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c8_pass :
    ∀ e ∈ certRowsW_17_27_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 505), (17, 12, 1, 505), (17, 12, 2, 505), (17, 12, 3, 505), (17, 12, 4, 505),
   (17, 12, 5, 505), (17, 12, 6, 505), (17, 12, 7, 505), (17, 12, 8, 505), (17, 12, 9, 505),
   (17, 12, 10, 505), (17, 12, 11, 375)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c9_pass :
    ∀ e ∈ certRowsW_17_27_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 376), (17, 13, 1, 376), (17, 13, 2, 376), (17, 13, 3, 376), (17, 13, 4, 376),
   (17, 13, 5, 376), (17, 13, 6, 376), (17, 13, 7, 376), (17, 13, 8, 376), (17, 13, 9, 376),
   (17, 13, 10, 376), (17, 13, 11, 376)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c10_pass :
    ∀ e ∈ certRowsW_17_27_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c11_pass :
    ∀ e ∈ certRowsW_17_27_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 249), (17, 14, 1, 249), (17, 14, 2, 249), (17, 14, 3, 249), (17, 14, 4, 249),
   (17, 14, 5, 249), (17, 14, 6, 249), (17, 14, 7, 249), (17, 14, 8, 249), (17, 14, 9, 249),
   (17, 14, 10, 249), (17, 14, 11, 249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c12_pass :
    ∀ e ∈ certRowsW_17_27_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 205), (17, 14, 13, 120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c13_pass :
    ∀ e ∈ certRowsW_17_27_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 75), (17, 15, 12, 61), (17, 15, 13, 38)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_16_c14_pass :
    ∀ e ∈ certRowsW_17_27_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_16_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_17_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1113), (17, 3, 1, 1113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c0_pass :
    ∀ e ∈ certRowsW_17_7_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1146), (17, 4, 1, 1146), (17, 4, 2, 1146), (17, 4, 3, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c1_pass :
    ∀ e ∈ certRowsW_17_7_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1139), (17, 5, 1, 1139), (17, 5, 2, 1139), (17, 5, 3, 1139), (17, 5, 4, 890)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c2_pass :
    ∀ e ∈ certRowsW_17_7_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1102), (17, 6, 1, 1102), (17, 6, 2, 1102), (17, 6, 3, 1102), (17, 6, 4, 1102),
   (17, 6, 5, 883)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c3_pass :
    ∀ e ∈ certRowsW_17_7_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1039), (17, 7, 1, 1039), (17, 7, 2, 1039), (17, 7, 3, 1039), (17, 7, 4, 1039),
   (17, 7, 5, 1039), (17, 7, 6, 846)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c4_pass :
    ∀ e ∈ certRowsW_17_7_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 956), (17, 8, 1, 956), (17, 8, 2, 956), (17, 8, 3, 956), (17, 8, 4, 956),
   (17, 8, 5, 956), (17, 8, 6, 956), (17, 8, 7, 783)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c5_pass :
    ∀ e ∈ certRowsW_17_7_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 858), (17, 9, 1, 858), (17, 9, 2, 858), (17, 9, 3, 858), (17, 9, 4, 858),
   (17, 9, 5, 858), (17, 9, 6, 858), (17, 9, 7, 858), (17, 9, 8, 700)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c6_pass :
    ∀ e ∈ certRowsW_17_7_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 748), (17, 10, 1, 748), (17, 10, 2, 748), (17, 10, 3, 748), (17, 10, 4, 748),
   (17, 10, 5, 748), (17, 10, 6, 748), (17, 10, 7, 748), (17, 10, 8, 748), (17, 10, 9, 602)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c7_pass :
    ∀ e ∈ certRowsW_17_7_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 628), (17, 11, 1, 628), (17, 11, 2, 628), (17, 11, 3, 628), (17, 11, 4, 628),
   (17, 11, 5, 628), (17, 11, 6, 628), (17, 11, 7, 628), (17, 11, 8, 628), (17, 11, 9, 628),
   (17, 11, 10, 492)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c8_pass :
    ∀ e ∈ certRowsW_17_7_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 502), (17, 12, 1, 502), (17, 12, 2, 502), (17, 12, 3, 502), (17, 12, 4, 502),
   (17, 12, 5, 502), (17, 12, 6, 502), (17, 12, 7, 502), (17, 12, 8, 502), (17, 12, 9, 502),
   (17, 12, 10, 502), (17, 12, 11, 372)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c9_pass :
    ∀ e ∈ certRowsW_17_7_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 374), (17, 13, 1, 374), (17, 13, 2, 374), (17, 13, 3, 374), (17, 13, 4, 374),
   (17, 13, 5, 374), (17, 13, 6, 374), (17, 13, 7, 374), (17, 13, 8, 374), (17, 13, 9, 374),
   (17, 13, 10, 374), (17, 13, 11, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c10_pass :
    ∀ e ∈ certRowsW_17_7_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c11_pass :
    ∀ e ∈ certRowsW_17_7_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 247), (17, 14, 1, 247), (17, 14, 2, 247), (17, 14, 3, 247), (17, 14, 4, 247),
   (17, 14, 5, 247), (17, 14, 6, 247), (17, 14, 7, 247), (17, 14, 8, 247), (17, 14, 9, 247),
   (17, 14, 10, 247), (17, 14, 11, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c12_pass :
    ∀ e ∈ certRowsW_17_7_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 203), (17, 14, 13, 118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c13_pass :
    ∀ e ∈ certRowsW_17_7_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 74), (17, 15, 12, 59), (17, 15, 13, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_4_c14_pass :
    ∀ e ∈ certRowsW_17_7_4_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_4_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_17_29_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1110), (17, 3, 1, 1110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c0_pass :
    ∀ e ∈ certRowsW_17_29_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1143), (17, 4, 1, 1143), (17, 4, 2, 1143), (17, 4, 3, 854)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c1_pass :
    ∀ e ∈ certRowsW_17_29_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1136), (17, 5, 1, 1136), (17, 5, 2, 1136), (17, 5, 3, 1136), (17, 5, 4, 887)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c2_pass :
    ∀ e ∈ certRowsW_17_29_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1099), (17, 6, 1, 1099), (17, 6, 2, 1099), (17, 6, 3, 1099), (17, 6, 4, 1099),
   (17, 6, 5, 880)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c3_pass :
    ∀ e ∈ certRowsW_17_29_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1036), (17, 7, 1, 1036), (17, 7, 2, 1036), (17, 7, 3, 1036), (17, 7, 4, 1036),
   (17, 7, 5, 1036), (17, 7, 6, 843)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c4_pass :
    ∀ e ∈ certRowsW_17_29_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 954), (17, 8, 1, 954), (17, 8, 2, 954), (17, 8, 3, 954), (17, 8, 4, 954),
   (17, 8, 5, 954), (17, 8, 6, 954), (17, 8, 7, 780)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c5_pass :
    ∀ e ∈ certRowsW_17_29_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 855), (17, 9, 1, 855), (17, 9, 2, 855), (17, 9, 3, 855), (17, 9, 4, 855),
   (17, 9, 5, 855), (17, 9, 6, 855), (17, 9, 7, 855), (17, 9, 8, 698)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c6_pass :
    ∀ e ∈ certRowsW_17_29_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 745), (17, 10, 1, 745), (17, 10, 2, 745), (17, 10, 3, 745), (17, 10, 4, 745),
   (17, 10, 5, 745), (17, 10, 6, 745), (17, 10, 7, 745), (17, 10, 8, 745), (17, 10, 9, 599)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c7_pass :
    ∀ e ∈ certRowsW_17_29_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 625), (17, 11, 1, 625), (17, 11, 2, 625), (17, 11, 3, 625), (17, 11, 4, 625),
   (17, 11, 5, 625), (17, 11, 6, 625), (17, 11, 7, 625), (17, 11, 8, 625), (17, 11, 9, 625),
   (17, 11, 10, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c8_pass :
    ∀ e ∈ certRowsW_17_29_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 500), (17, 12, 1, 500), (17, 12, 2, 500), (17, 12, 3, 500), (17, 12, 4, 500),
   (17, 12, 5, 500), (17, 12, 6, 500), (17, 12, 7, 500), (17, 12, 8, 500), (17, 12, 9, 500),
   (17, 12, 10, 500), (17, 12, 11, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c9_pass :
    ∀ e ∈ certRowsW_17_29_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 371), (17, 13, 1, 371), (17, 13, 2, 371), (17, 13, 3, 371), (17, 13, 4, 371),
   (17, 13, 5, 371), (17, 13, 6, 371), (17, 13, 7, 371), (17, 13, 8, 371), (17, 13, 9, 371),
   (17, 13, 10, 371), (17, 13, 11, 371)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c10_pass :
    ∀ e ∈ certRowsW_17_29_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c11_pass :
    ∀ e ∈ certRowsW_17_29_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 245), (17, 14, 1, 245), (17, 14, 2, 245), (17, 14, 3, 245), (17, 14, 4, 245),
   (17, 14, 5, 245), (17, 14, 6, 245), (17, 14, 7, 245), (17, 14, 8, 245), (17, 14, 9, 245),
   (17, 14, 10, 245), (17, 14, 11, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c12_pass :
    ∀ e ∈ certRowsW_17_29_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 201), (17, 14, 13, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c13_pass :
    ∀ e ∈ certRowsW_17_29_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_29_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 72), (17, 15, 12, 58), (17, 15, 13, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_29_16_c14_pass :
    ∀ e ∈ certRowsW_17_29_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_29_16_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_17_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1107), (17, 3, 1, 1107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c0_pass :
    ∀ e ∈ certRowsW_17_15_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1140), (17, 4, 1, 1140), (17, 4, 2, 1140), (17, 4, 3, 851)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c1_pass :
    ∀ e ∈ certRowsW_17_15_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1134), (17, 5, 1, 1134), (17, 5, 2, 1134), (17, 5, 3, 1134), (17, 5, 4, 884)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c2_pass :
    ∀ e ∈ certRowsW_17_15_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1096), (17, 6, 1, 1096), (17, 6, 2, 1096), (17, 6, 3, 1096), (17, 6, 4, 1096),
   (17, 6, 5, 878)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c3_pass :
    ∀ e ∈ certRowsW_17_15_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1033), (17, 7, 1, 1033), (17, 7, 2, 1033), (17, 7, 3, 1033), (17, 7, 4, 1033),
   (17, 7, 5, 1033), (17, 7, 6, 840)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c4_pass :
    ∀ e ∈ certRowsW_17_15_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 951), (17, 8, 1, 951), (17, 8, 2, 951), (17, 8, 3, 951), (17, 8, 4, 951),
   (17, 8, 5, 951), (17, 8, 6, 951), (17, 8, 7, 777)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c5_pass :
    ∀ e ∈ certRowsW_17_15_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 853), (17, 9, 1, 853), (17, 9, 2, 853), (17, 9, 3, 853), (17, 9, 4, 853),
   (17, 9, 5, 853), (17, 9, 6, 853), (17, 9, 7, 853), (17, 9, 8, 695)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c6_pass :
    ∀ e ∈ certRowsW_17_15_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 742), (17, 10, 1, 742), (17, 10, 2, 742), (17, 10, 3, 742), (17, 10, 4, 742),
   (17, 10, 5, 742), (17, 10, 6, 742), (17, 10, 7, 742), (17, 10, 8, 742), (17, 10, 9, 597)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c7_pass :
    ∀ e ∈ certRowsW_17_15_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 623), (17, 11, 1, 623), (17, 11, 2, 623), (17, 11, 3, 623), (17, 11, 4, 623),
   (17, 11, 5, 623), (17, 11, 6, 623), (17, 11, 7, 623), (17, 11, 8, 623), (17, 11, 9, 623),
   (17, 11, 10, 486)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c8_pass :
    ∀ e ∈ certRowsW_17_15_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 497), (17, 12, 1, 497), (17, 12, 2, 497), (17, 12, 3, 497), (17, 12, 4, 497),
   (17, 12, 5, 497), (17, 12, 6, 497), (17, 12, 7, 497), (17, 12, 8, 497), (17, 12, 9, 497),
   (17, 12, 10, 497), (17, 12, 11, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c9_pass :
    ∀ e ∈ certRowsW_17_15_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c9 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 369), (17, 13, 1, 369), (17, 13, 2, 369), (17, 13, 3, 369), (17, 13, 4, 369),
   (17, 13, 5, 369), (17, 13, 6, 369), (17, 13, 7, 369), (17, 13, 8, 369), (17, 13, 9, 369),
   (17, 13, 10, 369), (17, 13, 11, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c10_pass :
    ∀ e ∈ certRowsW_17_15_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c10 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c11_pass :
    ∀ e ∈ certRowsW_17_15_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c11 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 244), (17, 14, 1, 244), (17, 14, 2, 244), (17, 14, 3, 244), (17, 14, 4, 244),
   (17, 14, 5, 244), (17, 14, 6, 244), (17, 14, 7, 244), (17, 14, 8, 244), (17, 14, 9, 244),
   (17, 14, 10, 244), (17, 14, 11, 244)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c12_pass :
    ∀ e ∈ certRowsW_17_15_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c12 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 200), (17, 14, 13, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c13_pass :
    ∀ e ∈ certRowsW_17_15_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c13 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 71), (17, 15, 12, 56), (17, 15, 13, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_15_8_c14_pass :
    ∀ e ∈ certRowsW_17_15_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c14 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_31_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1105), (17, 3, 1, 1105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c0_pass :
    ∀ e ∈ certRowsW_17_31_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1138), (17, 4, 1, 1138), (17, 4, 2, 1138), (17, 4, 3, 849)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c1_pass :
    ∀ e ∈ certRowsW_17_31_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1131), (17, 5, 1, 1131), (17, 5, 2, 1131), (17, 5, 3, 1131), (17, 5, 4, 882)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c2_pass :
    ∀ e ∈ certRowsW_17_31_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1093), (17, 6, 1, 1093), (17, 6, 2, 1093), (17, 6, 3, 1093), (17, 6, 4, 1093),
   (17, 6, 5, 875)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c3_pass :
    ∀ e ∈ certRowsW_17_31_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1030), (17, 7, 1, 1030), (17, 7, 2, 1030), (17, 7, 3, 1030), (17, 7, 4, 1030),
   (17, 7, 5, 1030), (17, 7, 6, 837)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c4_pass :
    ∀ e ∈ certRowsW_17_31_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 948), (17, 8, 1, 948), (17, 8, 2, 948), (17, 8, 3, 948), (17, 8, 4, 948),
   (17, 8, 5, 948), (17, 8, 6, 948), (17, 8, 7, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c5_pass :
    ∀ e ∈ certRowsW_17_31_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 850), (17, 9, 1, 850), (17, 9, 2, 850), (17, 9, 3, 850), (17, 9, 4, 850),
   (17, 9, 5, 850), (17, 9, 6, 850), (17, 9, 7, 850), (17, 9, 8, 692)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c6_pass :
    ∀ e ∈ certRowsW_17_31_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 740), (17, 10, 1, 740), (17, 10, 2, 740), (17, 10, 3, 740), (17, 10, 4, 740),
   (17, 10, 5, 740), (17, 10, 6, 740), (17, 10, 7, 740), (17, 10, 8, 740), (17, 10, 9, 594)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c7_pass :
    ∀ e ∈ certRowsW_17_31_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 621), (17, 11, 1, 621), (17, 11, 2, 621), (17, 11, 3, 621), (17, 11, 4, 621),
   (17, 11, 5, 621), (17, 11, 6, 621), (17, 11, 7, 621), (17, 11, 8, 621), (17, 11, 9, 621),
   (17, 11, 10, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c8_pass :
    ∀ e ∈ certRowsW_17_31_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 495), (17, 12, 1, 495), (17, 12, 2, 495), (17, 12, 3, 495), (17, 12, 4, 495),
   (17, 12, 5, 495), (17, 12, 6, 495), (17, 12, 7, 495), (17, 12, 8, 495), (17, 12, 9, 495),
   (17, 12, 10, 495), (17, 12, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c9_pass :
    ∀ e ∈ certRowsW_17_31_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 367), (17, 13, 1, 367), (17, 13, 2, 367), (17, 13, 3, 367), (17, 13, 4, 367),
   (17, 13, 5, 367), (17, 13, 6, 367), (17, 13, 7, 367), (17, 13, 8, 367), (17, 13, 9, 367),
   (17, 13, 10, 367), (17, 13, 11, 367)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c10_pass :
    ∀ e ∈ certRowsW_17_31_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c11_pass :
    ∀ e ∈ certRowsW_17_31_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 242), (17, 14, 1, 242), (17, 14, 2, 242), (17, 14, 3, 242), (17, 14, 4, 242),
   (17, 14, 5, 242), (17, 14, 6, 242), (17, 14, 7, 242), (17, 14, 8, 242), (17, 14, 9, 242),
   (17, 14, 10, 242), (17, 14, 11, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c12_pass :
    ∀ e ∈ certRowsW_17_31_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 198), (17, 14, 13, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c13_pass :
    ∀ e ∈ certRowsW_17_31_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 69), (17, 15, 12, 55), (17, 15, 13, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_31_16_c14_pass :
    ∀ e ∈ certRowsW_17_31_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_16_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_17_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1102), (17, 3, 1, 1102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c0_pass :
    ∀ e ∈ certRowsW_17_2_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1135), (17, 4, 1, 1135), (17, 4, 2, 1135), (17, 4, 3, 846)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c1_pass :
    ∀ e ∈ certRowsW_17_2_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1128), (17, 5, 1, 1128), (17, 5, 2, 1128), (17, 5, 3, 1128), (17, 5, 4, 879)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c2_pass :
    ∀ e ∈ certRowsW_17_2_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1090), (17, 6, 1, 1090), (17, 6, 2, 1090), (17, 6, 3, 1090), (17, 6, 4, 1090),
   (17, 6, 5, 872)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c3_pass :
    ∀ e ∈ certRowsW_17_2_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c3 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1028), (17, 7, 1, 1028), (17, 7, 2, 1028), (17, 7, 3, 1028), (17, 7, 4, 1028),
   (17, 7, 5, 1028), (17, 7, 6, 834)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c4_pass :
    ∀ e ∈ certRowsW_17_2_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c4 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 945), (17, 8, 1, 945), (17, 8, 2, 945), (17, 8, 3, 945), (17, 8, 4, 945),
   (17, 8, 5, 945), (17, 8, 6, 945), (17, 8, 7, 772)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c5_pass :
    ∀ e ∈ certRowsW_17_2_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c5 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 847), (17, 9, 1, 847), (17, 9, 2, 847), (17, 9, 3, 847), (17, 9, 4, 847),
   (17, 9, 5, 847), (17, 9, 6, 847), (17, 9, 7, 847), (17, 9, 8, 689)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c6_pass :
    ∀ e ∈ certRowsW_17_2_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c6 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 737), (17, 10, 1, 737), (17, 10, 2, 737), (17, 10, 3, 737), (17, 10, 4, 737),
   (17, 10, 5, 737), (17, 10, 6, 737), (17, 10, 7, 737), (17, 10, 8, 737), (17, 10, 9, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c7_pass :
    ∀ e ∈ certRowsW_17_2_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c7 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 618), (17, 11, 1, 618), (17, 11, 2, 618), (17, 11, 3, 618), (17, 11, 4, 618),
   (17, 11, 5, 618), (17, 11, 6, 618), (17, 11, 7, 618), (17, 11, 8, 618), (17, 11, 9, 618),
   (17, 11, 10, 481)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c8_pass :
    ∀ e ∈ certRowsW_17_2_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c8 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 493), (17, 12, 1, 493), (17, 12, 2, 493), (17, 12, 3, 493), (17, 12, 4, 493),
   (17, 12, 5, 493), (17, 12, 6, 493), (17, 12, 7, 493), (17, 12, 8, 493), (17, 12, 9, 493),
   (17, 12, 10, 493), (17, 12, 11, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c9_pass :
    ∀ e ∈ certRowsW_17_2_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c9 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 365), (17, 13, 1, 365), (17, 13, 2, 365), (17, 13, 3, 365), (17, 13, 4, 365),
   (17, 13, 5, 365), (17, 13, 6, 365), (17, 13, 7, 365), (17, 13, 8, 365), (17, 13, 9, 365),
   (17, 13, 10, 365), (17, 13, 11, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c10_pass :
    ∀ e ∈ certRowsW_17_2_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c10 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c11_pass :
    ∀ e ∈ certRowsW_17_2_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c11 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 240), (17, 14, 1, 240), (17, 14, 2, 240), (17, 14, 3, 240), (17, 14, 4, 240),
   (17, 14, 5, 240), (17, 14, 6, 240), (17, 14, 7, 240), (17, 14, 8, 240), (17, 14, 9, 240),
   (17, 14, 10, 240), (17, 14, 11, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c12_pass :
    ∀ e ∈ certRowsW_17_2_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c12 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 196), (17, 14, 13, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c13_pass :
    ∀ e ∈ certRowsW_17_2_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c13 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 68), (17, 15, 12, 53), (17, 15, 13, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_2_1_c14_pass :
    ∀ e ∈ certRowsW_17_2_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c14 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_33_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1100), (17, 3, 1, 1100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c0_pass :
    ∀ e ∈ certRowsW_17_33_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1132), (17, 4, 1, 1132), (17, 4, 2, 1132), (17, 4, 3, 844)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c1_pass :
    ∀ e ∈ certRowsW_17_33_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1125), (17, 5, 1, 1125), (17, 5, 2, 1125), (17, 5, 3, 1125), (17, 5, 4, 876)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c2_pass :
    ∀ e ∈ certRowsW_17_33_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1087), (17, 6, 1, 1087), (17, 6, 2, 1087), (17, 6, 3, 1087), (17, 6, 4, 1087),
   (17, 6, 5, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c3_pass :
    ∀ e ∈ certRowsW_17_33_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1025), (17, 7, 1, 1025), (17, 7, 2, 1025), (17, 7, 3, 1025), (17, 7, 4, 1025),
   (17, 7, 5, 1025), (17, 7, 6, 831)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c4_pass :
    ∀ e ∈ certRowsW_17_33_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 943), (17, 8, 1, 943), (17, 8, 2, 943), (17, 8, 3, 943), (17, 8, 4, 943),
   (17, 8, 5, 943), (17, 8, 6, 943), (17, 8, 7, 769)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c5_pass :
    ∀ e ∈ certRowsW_17_33_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 845), (17, 9, 1, 845), (17, 9, 2, 845), (17, 9, 3, 845), (17, 9, 4, 845),
   (17, 9, 5, 845), (17, 9, 6, 845), (17, 9, 7, 845), (17, 9, 8, 687)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c6_pass :
    ∀ e ∈ certRowsW_17_33_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 735), (17, 10, 1, 735), (17, 10, 2, 735), (17, 10, 3, 735), (17, 10, 4, 735),
   (17, 10, 5, 735), (17, 10, 6, 735), (17, 10, 7, 735), (17, 10, 8, 735), (17, 10, 9, 589)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c7_pass :
    ∀ e ∈ certRowsW_17_33_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 616), (17, 11, 1, 616), (17, 11, 2, 616), (17, 11, 3, 616), (17, 11, 4, 616),
   (17, 11, 5, 616), (17, 11, 6, 616), (17, 11, 7, 616), (17, 11, 8, 616), (17, 11, 9, 616),
   (17, 11, 10, 479)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c8_pass :
    ∀ e ∈ certRowsW_17_33_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 491), (17, 12, 1, 491), (17, 12, 2, 491), (17, 12, 3, 491), (17, 12, 4, 491),
   (17, 12, 5, 491), (17, 12, 6, 491), (17, 12, 7, 491), (17, 12, 8, 491), (17, 12, 9, 491),
   (17, 12, 10, 491), (17, 12, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c9_pass :
    ∀ e ∈ certRowsW_17_33_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 364), (17, 13, 1, 364), (17, 13, 2, 364), (17, 13, 3, 364), (17, 13, 4, 364),
   (17, 13, 5, 364), (17, 13, 6, 364), (17, 13, 7, 364), (17, 13, 8, 364), (17, 13, 9, 364),
   (17, 13, 10, 364), (17, 13, 11, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c10_pass :
    ∀ e ∈ certRowsW_17_33_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c11_pass :
    ∀ e ∈ certRowsW_17_33_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 239), (17, 14, 1, 239), (17, 14, 2, 239), (17, 14, 3, 239), (17, 14, 4, 239),
   (17, 14, 5, 239), (17, 14, 6, 239), (17, 14, 7, 239), (17, 14, 8, 239), (17, 14, 9, 239),
   (17, 14, 10, 239), (17, 14, 11, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c12_pass :
    ∀ e ∈ certRowsW_17_33_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 194), (17, 14, 13, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c13_pass :
    ∀ e ∈ certRowsW_17_33_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_33_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 66), (17, 15, 12, 52), (17, 15, 13, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_33_16_c14_pass :
    ∀ e ∈ certRowsW_17_33_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_16_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_17_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1099), (17, 3, 1, 1099)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c0_pass :
    ∀ e ∈ certRowsW_17_17_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1130), (17, 4, 1, 1130), (17, 4, 2, 1130), (17, 4, 3, 843)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c1_pass :
    ∀ e ∈ certRowsW_17_17_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1123), (17, 5, 1, 1123), (17, 5, 2, 1123), (17, 5, 3, 1123), (17, 5, 4, 874)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c2_pass :
    ∀ e ∈ certRowsW_17_17_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1085), (17, 6, 1, 1085), (17, 6, 2, 1085), (17, 6, 3, 1085), (17, 6, 4, 1085),
   (17, 6, 5, 867)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c3_pass :
    ∀ e ∈ certRowsW_17_17_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1022), (17, 7, 1, 1022), (17, 7, 2, 1022), (17, 7, 3, 1022), (17, 7, 4, 1022),
   (17, 7, 5, 1022), (17, 7, 6, 829)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c4_pass :
    ∀ e ∈ certRowsW_17_17_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 940), (17, 8, 1, 940), (17, 8, 2, 940), (17, 8, 3, 940), (17, 8, 4, 940),
   (17, 8, 5, 940), (17, 8, 6, 940), (17, 8, 7, 766)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c5_pass :
    ∀ e ∈ certRowsW_17_17_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 842), (17, 9, 1, 842), (17, 9, 2, 842), (17, 9, 3, 842), (17, 9, 4, 842),
   (17, 9, 5, 842), (17, 9, 6, 842), (17, 9, 7, 842), (17, 9, 8, 684)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c6_pass :
    ∀ e ∈ certRowsW_17_17_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 732), (17, 10, 1, 732), (17, 10, 2, 732), (17, 10, 3, 732), (17, 10, 4, 732),
   (17, 10, 5, 732), (17, 10, 6, 732), (17, 10, 7, 732), (17, 10, 8, 732), (17, 10, 9, 586)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c7_pass :
    ∀ e ∈ certRowsW_17_17_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 614), (17, 11, 1, 614), (17, 11, 2, 614), (17, 11, 3, 614), (17, 11, 4, 614),
   (17, 11, 5, 614), (17, 11, 6, 614), (17, 11, 7, 614), (17, 11, 8, 614), (17, 11, 9, 614),
   (17, 11, 10, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c8_pass :
    ∀ e ∈ certRowsW_17_17_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c8 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 489), (17, 12, 1, 489), (17, 12, 2, 489), (17, 12, 3, 489), (17, 12, 4, 489),
   (17, 12, 5, 489), (17, 12, 6, 489), (17, 12, 7, 489), (17, 12, 8, 489), (17, 12, 9, 489),
   (17, 12, 10, 489), (17, 12, 11, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c9_pass :
    ∀ e ∈ certRowsW_17_17_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c9 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 362), (17, 13, 1, 362), (17, 13, 2, 362), (17, 13, 3, 362), (17, 13, 4, 362),
   (17, 13, 5, 362), (17, 13, 6, 362), (17, 13, 7, 362), (17, 13, 8, 362), (17, 13, 9, 362),
   (17, 13, 10, 362), (17, 13, 11, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c10_pass :
    ∀ e ∈ certRowsW_17_17_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c10 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c11_pass :
    ∀ e ∈ certRowsW_17_17_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c11 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 237), (17, 14, 1, 237), (17, 14, 2, 237), (17, 14, 3, 237), (17, 14, 4, 237),
   (17, 14, 5, 237), (17, 14, 6, 237), (17, 14, 7, 237), (17, 14, 8, 237), (17, 14, 9, 237),
   (17, 14, 10, 237), (17, 14, 11, 237)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c12_pass :
    ∀ e ∈ certRowsW_17_17_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c12 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 193), (17, 14, 13, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c13_pass :
    ∀ e ∈ certRowsW_17_17_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c13 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 75), (17, 15, 11, 65), (17, 15, 12, 51), (17, 15, 13, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_17_8_c14_pass :
    ∀ e ∈ certRowsW_17_17_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c14 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_35_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1097), (17, 3, 1, 1097)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c0_pass :
    ∀ e ∈ certRowsW_17_35_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c0 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1127), (17, 4, 1, 1127), (17, 4, 2, 1127), (17, 4, 3, 841)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c1_pass :
    ∀ e ∈ certRowsW_17_35_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c1 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1120), (17, 5, 1, 1120), (17, 5, 2, 1120), (17, 5, 3, 1120), (17, 5, 4, 871)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c2_pass :
    ∀ e ∈ certRowsW_17_35_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c2 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1082), (17, 6, 1, 1082), (17, 6, 2, 1082), (17, 6, 3, 1082), (17, 6, 4, 1082),
   (17, 6, 5, 864)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c3_pass :
    ∀ e ∈ certRowsW_17_35_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c3 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1020), (17, 7, 1, 1020), (17, 7, 2, 1020), (17, 7, 3, 1020), (17, 7, 4, 1020),
   (17, 7, 5, 1020), (17, 7, 6, 826)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c4_pass :
    ∀ e ∈ certRowsW_17_35_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c4 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 938), (17, 8, 1, 938), (17, 8, 2, 938), (17, 8, 3, 938), (17, 8, 4, 938),
   (17, 8, 5, 938), (17, 8, 6, 938), (17, 8, 7, 764)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c5_pass :
    ∀ e ∈ certRowsW_17_35_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c5 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 840), (17, 9, 1, 840), (17, 9, 2, 840), (17, 9, 3, 840), (17, 9, 4, 840),
   (17, 9, 5, 840), (17, 9, 6, 840), (17, 9, 7, 840), (17, 9, 8, 682)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c6_pass :
    ∀ e ∈ certRowsW_17_35_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c6 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 730), (17, 10, 1, 730), (17, 10, 2, 730), (17, 10, 3, 730), (17, 10, 4, 730),
   (17, 10, 5, 730), (17, 10, 6, 730), (17, 10, 7, 730), (17, 10, 8, 730), (17, 10, 9, 584)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c7_pass :
    ∀ e ∈ certRowsW_17_35_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c7 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 611), (17, 11, 1, 611), (17, 11, 2, 611), (17, 11, 3, 611), (17, 11, 4, 611),
   (17, 11, 5, 611), (17, 11, 6, 611), (17, 11, 7, 611), (17, 11, 8, 611), (17, 11, 9, 611),
   (17, 11, 10, 474)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c8_pass :
    ∀ e ∈ certRowsW_17_35_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c8 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 487), (17, 12, 1, 487), (17, 12, 2, 487), (17, 12, 3, 487), (17, 12, 4, 487),
   (17, 12, 5, 487), (17, 12, 6, 487), (17, 12, 7, 487), (17, 12, 8, 487), (17, 12, 9, 487),
   (17, 12, 10, 487), (17, 12, 11, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c9_pass :
    ∀ e ∈ certRowsW_17_35_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c9 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 360), (17, 13, 1, 360), (17, 13, 2, 360), (17, 13, 3, 360), (17, 13, 4, 360),
   (17, 13, 5, 360), (17, 13, 6, 360), (17, 13, 7, 360), (17, 13, 8, 360), (17, 13, 9, 360),
   (17, 13, 10, 360), (17, 13, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c10_pass :
    ∀ e ∈ certRowsW_17_35_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c10 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c11_pass :
    ∀ e ∈ certRowsW_17_35_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c11 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 236), (17, 14, 1, 236), (17, 14, 2, 236), (17, 14, 3, 236), (17, 14, 4, 236),
   (17, 14, 5, 236), (17, 14, 6, 236), (17, 14, 7, 236), (17, 14, 8, 236), (17, 14, 9, 236),
   (17, 14, 10, 236), (17, 14, 11, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c12_pass :
    ∀ e ∈ certRowsW_17_35_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c12 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 191), (17, 14, 13, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c13_pass :
    ∀ e ∈ certRowsW_17_35_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c13 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_35_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 74), (17, 15, 11, 64), (17, 15, 12, 50), (17, 15, 13, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_35_16_c14_pass :
    ∀ e ∈ certRowsW_17_35_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_35_16_c14 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_17_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1096), (17, 3, 1, 1096)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c0_pass :
    ∀ e ∈ certRowsW_17_9_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1125), (17, 4, 1, 1125), (17, 4, 2, 1125), (17, 4, 3, 840)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c1_pass :
    ∀ e ∈ certRowsW_17_9_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1118), (17, 5, 1, 1118), (17, 5, 2, 1118), (17, 5, 3, 1118), (17, 5, 4, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c2_pass :
    ∀ e ∈ certRowsW_17_9_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1080), (17, 6, 1, 1080), (17, 6, 2, 1080), (17, 6, 3, 1080), (17, 6, 4, 1080),
   (17, 6, 5, 862)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c3_pass :
    ∀ e ∈ certRowsW_17_9_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1017), (17, 7, 1, 1017), (17, 7, 2, 1017), (17, 7, 3, 1017), (17, 7, 4, 1017),
   (17, 7, 5, 1017), (17, 7, 6, 824)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c4_pass :
    ∀ e ∈ certRowsW_17_9_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 935), (17, 8, 1, 935), (17, 8, 2, 935), (17, 8, 3, 935), (17, 8, 4, 935),
   (17, 8, 5, 935), (17, 8, 6, 935), (17, 8, 7, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c5_pass :
    ∀ e ∈ certRowsW_17_9_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 838), (17, 9, 1, 838), (17, 9, 2, 838), (17, 9, 3, 838), (17, 9, 4, 838),
   (17, 9, 5, 838), (17, 9, 6, 838), (17, 9, 7, 838), (17, 9, 8, 679)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c6_pass :
    ∀ e ∈ certRowsW_17_9_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 728), (17, 10, 1, 728), (17, 10, 2, 728), (17, 10, 3, 728), (17, 10, 4, 728),
   (17, 10, 5, 728), (17, 10, 6, 728), (17, 10, 7, 728), (17, 10, 8, 728), (17, 10, 9, 582)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c7_pass :
    ∀ e ∈ certRowsW_17_9_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 609), (17, 11, 1, 609), (17, 11, 2, 609), (17, 11, 3, 609), (17, 11, 4, 609),
   (17, 11, 5, 609), (17, 11, 6, 609), (17, 11, 7, 609), (17, 11, 8, 609), (17, 11, 9, 609),
   (17, 11, 10, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c8_pass :
    ∀ e ∈ certRowsW_17_9_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 485), (17, 12, 1, 485), (17, 12, 2, 485), (17, 12, 3, 485), (17, 12, 4, 485),
   (17, 12, 5, 485), (17, 12, 6, 485), (17, 12, 7, 485), (17, 12, 8, 485), (17, 12, 9, 485),
   (17, 12, 10, 485), (17, 12, 11, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c9_pass :
    ∀ e ∈ certRowsW_17_9_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 358), (17, 13, 1, 358), (17, 13, 2, 358), (17, 13, 3, 358), (17, 13, 4, 358),
   (17, 13, 5, 358), (17, 13, 6, 358), (17, 13, 7, 358), (17, 13, 8, 358), (17, 13, 9, 358),
   (17, 13, 10, 358), (17, 13, 11, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c10_pass :
    ∀ e ∈ certRowsW_17_9_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c11_pass :
    ∀ e ∈ certRowsW_17_9_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 235), (17, 14, 1, 235), (17, 14, 2, 235), (17, 14, 3, 235), (17, 14, 4, 235),
   (17, 14, 5, 235), (17, 14, 6, 235), (17, 14, 7, 235), (17, 14, 8, 235), (17, 14, 9, 235),
   (17, 14, 10, 235), (17, 14, 11, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c12_pass :
    ∀ e ∈ certRowsW_17_9_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 190), (17, 14, 13, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c13_pass :
    ∀ e ∈ certRowsW_17_9_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 73), (17, 15, 11, 63), (17, 15, 12, 48), (17, 15, 13, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_4_c14_pass :
    ∀ e ∈ certRowsW_17_9_4_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1095), (17, 3, 1, 1095)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c0_pass :
    ∀ e ∈ certRowsW_17_37_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1123), (17, 4, 1, 1123), (17, 4, 2, 1123), (17, 4, 3, 839)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c1_pass :
    ∀ e ∈ certRowsW_17_37_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1115), (17, 5, 1, 1115), (17, 5, 2, 1115), (17, 5, 3, 1115), (17, 5, 4, 867)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c2_pass :
    ∀ e ∈ certRowsW_17_37_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1077), (17, 6, 1, 1077), (17, 6, 2, 1077), (17, 6, 3, 1077), (17, 6, 4, 1077),
   (17, 6, 5, 859)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c3_pass :
    ∀ e ∈ certRowsW_17_37_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1015), (17, 7, 1, 1015), (17, 7, 2, 1015), (17, 7, 3, 1015), (17, 7, 4, 1015),
   (17, 7, 5, 1015), (17, 7, 6, 821)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c4_pass :
    ∀ e ∈ certRowsW_17_37_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 933), (17, 8, 1, 933), (17, 8, 2, 933), (17, 8, 3, 933), (17, 8, 4, 933),
   (17, 8, 5, 933), (17, 8, 6, 933), (17, 8, 7, 759)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c5_pass :
    ∀ e ∈ certRowsW_17_37_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 835), (17, 9, 1, 835), (17, 9, 2, 835), (17, 9, 3, 835), (17, 9, 4, 835),
   (17, 9, 5, 835), (17, 9, 6, 835), (17, 9, 7, 835), (17, 9, 8, 677)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c6_pass :
    ∀ e ∈ certRowsW_17_37_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 726), (17, 10, 1, 726), (17, 10, 2, 726), (17, 10, 3, 726), (17, 10, 4, 726),
   (17, 10, 5, 726), (17, 10, 6, 726), (17, 10, 7, 726), (17, 10, 8, 726), (17, 10, 9, 579)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c7_pass :
    ∀ e ∈ certRowsW_17_37_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 607), (17, 11, 1, 607), (17, 11, 2, 607), (17, 11, 3, 607), (17, 11, 4, 607),
   (17, 11, 5, 607), (17, 11, 6, 607), (17, 11, 7, 607), (17, 11, 8, 607), (17, 11, 9, 607),
   (17, 11, 10, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c8_pass :
    ∀ e ∈ certRowsW_17_37_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 483), (17, 12, 1, 483), (17, 12, 2, 483), (17, 12, 3, 483), (17, 12, 4, 483),
   (17, 12, 5, 483), (17, 12, 6, 483), (17, 12, 7, 483), (17, 12, 8, 483), (17, 12, 9, 483),
   (17, 12, 10, 483), (17, 12, 11, 351)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c9_pass :
    ∀ e ∈ certRowsW_17_37_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 357), (17, 13, 1, 357), (17, 13, 2, 357), (17, 13, 3, 357), (17, 13, 4, 357),
   (17, 13, 5, 357), (17, 13, 6, 357), (17, 13, 7, 357), (17, 13, 8, 357), (17, 13, 9, 357),
   (17, 13, 10, 357), (17, 13, 11, 357)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c10_pass :
    ∀ e ∈ certRowsW_17_37_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c11_pass :
    ∀ e ∈ certRowsW_17_37_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 233), (17, 14, 1, 233), (17, 14, 2, 233), (17, 14, 3, 233), (17, 14, 4, 233),
   (17, 14, 5, 233), (17, 14, 6, 233), (17, 14, 7, 233), (17, 14, 8, 233), (17, 14, 9, 233),
   (17, 14, 10, 233), (17, 14, 11, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c12_pass :
    ∀ e ∈ certRowsW_17_37_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 188), (17, 14, 13, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c13_pass :
    ∀ e ∈ certRowsW_17_37_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_37_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 71), (17, 15, 11, 62), (17, 15, 12, 47), (17, 15, 13, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_37_16_c14_pass :
    ∀ e ∈ certRowsW_17_37_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_37_16_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_17_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1094), (17, 3, 1, 1094)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c0_pass :
    ∀ e ∈ certRowsW_17_19_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1120), (17, 4, 1, 1120), (17, 4, 2, 1120), (17, 4, 3, 838)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c1_pass :
    ∀ e ∈ certRowsW_17_19_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1113), (17, 5, 1, 1113), (17, 5, 2, 1113), (17, 5, 3, 1113), (17, 5, 4, 864)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c2_pass :
    ∀ e ∈ certRowsW_17_19_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1075), (17, 6, 1, 1075), (17, 6, 2, 1075), (17, 6, 3, 1075), (17, 6, 4, 1075),
   (17, 6, 5, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c3_pass :
    ∀ e ∈ certRowsW_17_19_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1012), (17, 7, 1, 1012), (17, 7, 2, 1012), (17, 7, 3, 1012), (17, 7, 4, 1012),
   (17, 7, 5, 1012), (17, 7, 6, 819)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c4_pass :
    ∀ e ∈ certRowsW_17_19_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 930), (17, 8, 1, 930), (17, 8, 2, 930), (17, 8, 3, 930), (17, 8, 4, 930),
   (17, 8, 5, 930), (17, 8, 6, 930), (17, 8, 7, 756)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c5_pass :
    ∀ e ∈ certRowsW_17_19_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 833), (17, 9, 1, 833), (17, 9, 2, 833), (17, 9, 3, 833), (17, 9, 4, 833),
   (17, 9, 5, 833), (17, 9, 6, 833), (17, 9, 7, 833), (17, 9, 8, 674)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c6_pass :
    ∀ e ∈ certRowsW_17_19_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 724), (17, 10, 1, 724), (17, 10, 2, 724), (17, 10, 3, 724), (17, 10, 4, 724),
   (17, 10, 5, 724), (17, 10, 6, 724), (17, 10, 7, 724), (17, 10, 8, 724), (17, 10, 9, 577)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c7_pass :
    ∀ e ∈ certRowsW_17_19_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 605), (17, 11, 1, 605), (17, 11, 2, 605), (17, 11, 3, 605), (17, 11, 4, 605),
   (17, 11, 5, 605), (17, 11, 6, 605), (17, 11, 7, 605), (17, 11, 8, 605), (17, 11, 9, 605),
   (17, 11, 10, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c8_pass :
    ∀ e ∈ certRowsW_17_19_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 481), (17, 12, 1, 481), (17, 12, 2, 481), (17, 12, 3, 481), (17, 12, 4, 481),
   (17, 12, 5, 481), (17, 12, 6, 481), (17, 12, 7, 481), (17, 12, 8, 481), (17, 12, 9, 481),
   (17, 12, 10, 481), (17, 12, 11, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c9_pass :
    ∀ e ∈ certRowsW_17_19_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 355), (17, 13, 1, 355), (17, 13, 2, 355), (17, 13, 3, 355), (17, 13, 4, 355),
   (17, 13, 5, 355), (17, 13, 6, 355), (17, 13, 7, 355), (17, 13, 8, 355), (17, 13, 9, 355),
   (17, 13, 10, 355), (17, 13, 11, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c10_pass :
    ∀ e ∈ certRowsW_17_19_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c11_pass :
    ∀ e ∈ certRowsW_17_19_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 232), (17, 14, 1, 232), (17, 14, 2, 232), (17, 14, 3, 232), (17, 14, 4, 232),
   (17, 14, 5, 232), (17, 14, 6, 232), (17, 14, 7, 232), (17, 14, 8, 232), (17, 14, 9, 232),
   (17, 14, 10, 232), (17, 14, 11, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c12_pass :
    ∀ e ∈ certRowsW_17_19_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 187), (17, 14, 13, 99)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c13_pass :
    ∀ e ∈ certRowsW_17_19_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_19_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 70), (17, 15, 11, 61), (17, 15, 12, 46), (17, 15, 13, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_19_8_c14_pass :
    ∀ e ∈ certRowsW_17_19_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c14 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_39_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1118), (17, 4, 1, 1118), (17, 4, 2, 1118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c0_pass :
    ∀ e ∈ certRowsW_17_39_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1111), (17, 5, 1, 1111), (17, 5, 2, 1111), (17, 5, 3, 1111), (17, 5, 4, 862)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c1_pass :
    ∀ e ∈ certRowsW_17_39_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1072), (17, 6, 1, 1072), (17, 6, 2, 1072), (17, 6, 3, 1072), (17, 6, 4, 1072),
   (17, 6, 5, 855)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c2_pass :
    ∀ e ∈ certRowsW_17_39_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1010), (17, 7, 1, 1010), (17, 7, 2, 1010), (17, 7, 3, 1010), (17, 7, 4, 1010),
   (17, 7, 5, 1010), (17, 7, 6, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c3_pass :
    ∀ e ∈ certRowsW_17_39_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 928), (17, 8, 1, 928), (17, 8, 2, 928), (17, 8, 3, 928), (17, 8, 4, 928),
   (17, 8, 5, 928), (17, 8, 6, 928), (17, 8, 7, 754)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c4_pass :
    ∀ e ∈ certRowsW_17_39_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 831), (17, 9, 1, 831), (17, 9, 2, 831), (17, 9, 3, 831), (17, 9, 4, 831),
   (17, 9, 5, 831), (17, 9, 6, 831), (17, 9, 7, 831), (17, 9, 8, 672)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c5_pass :
    ∀ e ∈ certRowsW_17_39_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 721), (17, 10, 1, 721), (17, 10, 2, 721), (17, 10, 3, 721), (17, 10, 4, 721),
   (17, 10, 5, 721), (17, 10, 6, 721), (17, 10, 7, 721), (17, 10, 8, 721), (17, 10, 9, 575)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c6_pass :
    ∀ e ∈ certRowsW_17_39_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 603), (17, 11, 1, 603), (17, 11, 2, 603), (17, 11, 3, 603), (17, 11, 4, 603),
   (17, 11, 5, 603), (17, 11, 6, 603), (17, 11, 7, 603), (17, 11, 8, 603), (17, 11, 9, 603),
   (17, 11, 10, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c7_pass :
    ∀ e ∈ certRowsW_17_39_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 479), (17, 12, 1, 479), (17, 12, 2, 479), (17, 12, 3, 479), (17, 12, 4, 479),
   (17, 12, 5, 479), (17, 12, 6, 479), (17, 12, 7, 479), (17, 12, 8, 479), (17, 12, 9, 479),
   (17, 12, 10, 479), (17, 12, 11, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c8_pass :
    ∀ e ∈ certRowsW_17_39_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 353), (17, 13, 1, 353), (17, 13, 2, 353), (17, 13, 3, 353), (17, 13, 4, 353),
   (17, 13, 5, 353), (17, 13, 6, 353), (17, 13, 7, 353), (17, 13, 8, 353), (17, 13, 9, 353),
   (17, 13, 10, 353), (17, 13, 11, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c9_pass :
    ∀ e ∈ certRowsW_17_39_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c10_pass :
    ∀ e ∈ certRowsW_17_39_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 231), (17, 14, 1, 231), (17, 14, 2, 231), (17, 14, 3, 231), (17, 14, 4, 231),
   (17, 14, 5, 231), (17, 14, 6, 231), (17, 14, 7, 231), (17, 14, 8, 231), (17, 14, 9, 231),
   (17, 14, 10, 231), (17, 14, 11, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c11_pass :
    ∀ e ∈ certRowsW_17_39_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c11 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 186), (17, 14, 13, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c12_pass :
    ∀ e ∈ certRowsW_17_39_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c12 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_39_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 10, 69), (17, 15, 11, 60), (17, 15, 12, 45), (17, 15, 13, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_39_16_c13_pass :
    ∀ e ∈ certRowsW_17_39_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_39_16_c13 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_17_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1093), (17, 3, 1, 1093)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c0_pass :
    ∀ e ∈ certRowsW_17_5_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1116), (17, 4, 1, 1116), (17, 4, 2, 1116), (17, 4, 3, 837)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c1_pass :
    ∀ e ∈ certRowsW_17_5_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1108), (17, 5, 1, 1108), (17, 5, 2, 1108), (17, 5, 3, 1108), (17, 5, 4, 860)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c2_pass :
    ∀ e ∈ certRowsW_17_5_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1070), (17, 6, 1, 1070), (17, 6, 2, 1070), (17, 6, 3, 1070), (17, 6, 4, 1070),
   (17, 6, 5, 852)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c3_pass :
    ∀ e ∈ certRowsW_17_5_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1008), (17, 7, 1, 1008), (17, 7, 2, 1008), (17, 7, 3, 1008), (17, 7, 4, 1008),
   (17, 7, 5, 1008), (17, 7, 6, 814)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c4_pass :
    ∀ e ∈ certRowsW_17_5_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 926), (17, 8, 1, 926), (17, 8, 2, 926), (17, 8, 3, 926), (17, 8, 4, 926),
   (17, 8, 5, 926), (17, 8, 6, 926), (17, 8, 7, 752)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c5_pass :
    ∀ e ∈ certRowsW_17_5_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 829), (17, 9, 1, 829), (17, 9, 2, 829), (17, 9, 3, 829), (17, 9, 4, 829),
   (17, 9, 5, 829), (17, 9, 6, 829), (17, 9, 7, 829), (17, 9, 8, 670)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c6_pass :
    ∀ e ∈ certRowsW_17_5_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 719), (17, 10, 1, 719), (17, 10, 2, 719), (17, 10, 3, 719), (17, 10, 4, 719),
   (17, 10, 5, 719), (17, 10, 6, 719), (17, 10, 7, 719), (17, 10, 8, 719), (17, 10, 9, 573)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c7_pass :
    ∀ e ∈ certRowsW_17_5_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 601), (17, 11, 1, 601), (17, 11, 2, 601), (17, 11, 3, 601), (17, 11, 4, 601),
   (17, 11, 5, 601), (17, 11, 6, 601), (17, 11, 7, 601), (17, 11, 8, 601), (17, 11, 9, 601),
   (17, 11, 10, 463)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c8_pass :
    ∀ e ∈ certRowsW_17_5_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 478), (17, 12, 1, 478), (17, 12, 2, 478), (17, 12, 3, 478), (17, 12, 4, 478),
   (17, 12, 5, 478), (17, 12, 6, 478), (17, 12, 7, 478), (17, 12, 8, 478), (17, 12, 9, 478),
   (17, 12, 10, 478), (17, 12, 11, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c9_pass :
    ∀ e ∈ certRowsW_17_5_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 352), (17, 13, 1, 352), (17, 13, 2, 352), (17, 13, 3, 352), (17, 13, 4, 352),
   (17, 13, 5, 352), (17, 13, 6, 352), (17, 13, 7, 352), (17, 13, 8, 352), (17, 13, 9, 352),
   (17, 13, 10, 352), (17, 13, 11, 352)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c10_pass :
    ∀ e ∈ certRowsW_17_5_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 222)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c11_pass :
    ∀ e ∈ certRowsW_17_5_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 229), (17, 14, 1, 229), (17, 14, 2, 229), (17, 14, 3, 229), (17, 14, 4, 229),
   (17, 14, 5, 229), (17, 14, 6, 229), (17, 14, 7, 229), (17, 14, 8, 229), (17, 14, 9, 229),
   (17, 14, 10, 229), (17, 14, 11, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c12_pass :
    ∀ e ∈ certRowsW_17_5_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 184), (17, 14, 13, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c13_pass :
    ∀ e ∈ certRowsW_17_5_2_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 59), (17, 15, 12, 44), (17, 15, 13, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_2_c14_pass :
    ∀ e ∈ certRowsW_17_5_2_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_2_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_17_41_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1113), (17, 4, 1, 1113), (17, 4, 2, 1113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c0_pass :
    ∀ e ∈ certRowsW_17_41_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c0 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1106), (17, 5, 1, 1106), (17, 5, 2, 1106), (17, 5, 3, 1106), (17, 5, 4, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c1_pass :
    ∀ e ∈ certRowsW_17_41_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c1 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1068), (17, 6, 1, 1068), (17, 6, 2, 1068), (17, 6, 3, 1068), (17, 6, 4, 1068),
   (17, 6, 5, 850)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c2_pass :
    ∀ e ∈ certRowsW_17_41_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c2 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1005), (17, 7, 1, 1005), (17, 7, 2, 1005), (17, 7, 3, 1005), (17, 7, 4, 1005),
   (17, 7, 5, 1005), (17, 7, 6, 812)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c3_pass :
    ∀ e ∈ certRowsW_17_41_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c3 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 924), (17, 8, 1, 924), (17, 8, 2, 924), (17, 8, 3, 924), (17, 8, 4, 924),
   (17, 8, 5, 924), (17, 8, 6, 924), (17, 8, 7, 749)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c4_pass :
    ∀ e ∈ certRowsW_17_41_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c4 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 826), (17, 9, 1, 826), (17, 9, 2, 826), (17, 9, 3, 826), (17, 9, 4, 826),
   (17, 9, 5, 826), (17, 9, 6, 826), (17, 9, 7, 826), (17, 9, 8, 668)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c5_pass :
    ∀ e ∈ certRowsW_17_41_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c5 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 717), (17, 10, 1, 717), (17, 10, 2, 717), (17, 10, 3, 717), (17, 10, 4, 717),
   (17, 10, 5, 717), (17, 10, 6, 717), (17, 10, 7, 717), (17, 10, 8, 717), (17, 10, 9, 570)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c6_pass :
    ∀ e ∈ certRowsW_17_41_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c6 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 600), (17, 11, 1, 600), (17, 11, 2, 600), (17, 11, 3, 600), (17, 11, 4, 600),
   (17, 11, 5, 600), (17, 11, 6, 600), (17, 11, 7, 600), (17, 11, 8, 600), (17, 11, 9, 600),
   (17, 11, 10, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c7_pass :
    ∀ e ∈ certRowsW_17_41_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c7 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 476), (17, 12, 1, 476), (17, 12, 2, 476), (17, 12, 3, 476), (17, 12, 4, 476),
   (17, 12, 5, 476), (17, 12, 6, 476), (17, 12, 7, 476), (17, 12, 8, 476), (17, 12, 9, 476),
   (17, 12, 10, 476), (17, 12, 11, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c8_pass :
    ∀ e ∈ certRowsW_17_41_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c8 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 351), (17, 13, 1, 351), (17, 13, 2, 351), (17, 13, 3, 351), (17, 13, 4, 351),
   (17, 13, 5, 351), (17, 13, 6, 351), (17, 13, 7, 351), (17, 13, 8, 351), (17, 13, 9, 351),
   (17, 13, 10, 351), (17, 13, 11, 351)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c9_pass :
    ∀ e ∈ certRowsW_17_41_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c9 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c10_pass :
    ∀ e ∈ certRowsW_17_41_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c10 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 228), (17, 14, 1, 228), (17, 14, 2, 228), (17, 14, 3, 228), (17, 14, 4, 228),
   (17, 14, 5, 228), (17, 14, 6, 228), (17, 14, 7, 228), (17, 14, 8, 228), (17, 14, 9, 228),
   (17, 14, 10, 228), (17, 14, 11, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c11_pass :
    ∀ e ∈ certRowsW_17_41_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c11 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 183), (17, 14, 13, 95)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c12_pass :
    ∀ e ∈ certRowsW_17_41_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c12 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_41_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 75), (17, 15, 10, 68), (17, 15, 11, 58), (17, 15, 12, 43), (17, 15, 13, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_41_16_c13_pass :
    ∀ e ∈ certRowsW_17_41_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_41_16_c13 (by decide +kernel)
  rwa [show (((41 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((41 : ℚ) / 16) by norm_num] at h

def certRowsW_17_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1092), (17, 3, 1, 1092)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c0_pass :
    ∀ e ∈ certRowsW_17_21_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1111), (17, 4, 1, 1111), (17, 4, 2, 1111), (17, 4, 3, 836)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c1_pass :
    ∀ e ∈ certRowsW_17_21_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1104), (17, 5, 1, 1104), (17, 5, 2, 1104), (17, 5, 3, 1104), (17, 5, 4, 855)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c2_pass :
    ∀ e ∈ certRowsW_17_21_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1066), (17, 6, 1, 1066), (17, 6, 2, 1066), (17, 6, 3, 1066), (17, 6, 4, 1066),
   (17, 6, 5, 848)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c3_pass :
    ∀ e ∈ certRowsW_17_21_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1003), (17, 7, 1, 1003), (17, 7, 2, 1003), (17, 7, 3, 1003), (17, 7, 4, 1003),
   (17, 7, 5, 1003), (17, 7, 6, 810)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c4_pass :
    ∀ e ∈ certRowsW_17_21_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 921), (17, 8, 1, 921), (17, 8, 2, 921), (17, 8, 3, 921), (17, 8, 4, 921),
   (17, 8, 5, 921), (17, 8, 6, 921), (17, 8, 7, 747)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c5_pass :
    ∀ e ∈ certRowsW_17_21_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 824), (17, 9, 1, 824), (17, 9, 2, 824), (17, 9, 3, 824), (17, 9, 4, 824),
   (17, 9, 5, 824), (17, 9, 6, 824), (17, 9, 7, 824), (17, 9, 8, 665)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c6_pass :
    ∀ e ∈ certRowsW_17_21_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 715), (17, 10, 1, 715), (17, 10, 2, 715), (17, 10, 3, 715), (17, 10, 4, 715),
   (17, 10, 5, 715), (17, 10, 6, 715), (17, 10, 7, 715), (17, 10, 8, 715), (17, 10, 9, 568)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c7_pass :
    ∀ e ∈ certRowsW_17_21_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 598), (17, 11, 1, 598), (17, 11, 2, 598), (17, 11, 3, 598), (17, 11, 4, 598),
   (17, 11, 5, 598), (17, 11, 6, 598), (17, 11, 7, 598), (17, 11, 8, 598), (17, 11, 9, 598),
   (17, 11, 10, 459)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c8_pass :
    ∀ e ∈ certRowsW_17_21_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 474), (17, 12, 1, 474), (17, 12, 2, 474), (17, 12, 3, 474), (17, 12, 4, 474),
   (17, 12, 5, 474), (17, 12, 6, 474), (17, 12, 7, 474), (17, 12, 8, 474), (17, 12, 9, 474),
   (17, 12, 10, 474), (17, 12, 11, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c9_pass :
    ∀ e ∈ certRowsW_17_21_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c9 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 349), (17, 13, 1, 349), (17, 13, 2, 349), (17, 13, 3, 349), (17, 13, 4, 349),
   (17, 13, 5, 349), (17, 13, 6, 349), (17, 13, 7, 349), (17, 13, 8, 349), (17, 13, 9, 349),
   (17, 13, 10, 349), (17, 13, 11, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c10_pass :
    ∀ e ∈ certRowsW_17_21_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c10 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c11_pass :
    ∀ e ∈ certRowsW_17_21_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c11 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 227), (17, 14, 1, 227), (17, 14, 2, 227), (17, 14, 3, 227), (17, 14, 4, 227),
   (17, 14, 5, 227), (17, 14, 6, 227), (17, 14, 7, 227), (17, 14, 8, 227), (17, 14, 9, 227),
   (17, 14, 10, 227), (17, 14, 11, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c12_pass :
    ∀ e ∈ certRowsW_17_21_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c12 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 182), (17, 14, 13, 93)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c13_pass :
    ∀ e ∈ certRowsW_17_21_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c13 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_21_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 74), (17, 15, 10, 67), (17, 15, 11, 57), (17, 15, 12, 42), (17, 15, 13, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_21_8_c14_pass :
    ∀ e ∈ certRowsW_17_21_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_21_8_c14 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_17_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1109), (17, 4, 1, 1109), (17, 4, 2, 1109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c0_pass :
    ∀ e ∈ certRowsW_17_43_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1102), (17, 5, 1, 1102), (17, 5, 2, 1102), (17, 5, 3, 1102), (17, 5, 4, 853)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c1_pass :
    ∀ e ∈ certRowsW_17_43_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1063), (17, 6, 1, 1063), (17, 6, 2, 1063), (17, 6, 3, 1063), (17, 6, 4, 1063),
   (17, 6, 5, 846)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c2_pass :
    ∀ e ∈ certRowsW_17_43_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 1001), (17, 7, 1, 1001), (17, 7, 2, 1001), (17, 7, 3, 1001), (17, 7, 4, 1001),
   (17, 7, 5, 1001), (17, 7, 6, 807)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c3_pass :
    ∀ e ∈ certRowsW_17_43_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 919), (17, 8, 1, 919), (17, 8, 2, 919), (17, 8, 3, 919), (17, 8, 4, 919),
   (17, 8, 5, 919), (17, 8, 6, 919), (17, 8, 7, 745)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c4_pass :
    ∀ e ∈ certRowsW_17_43_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 822), (17, 9, 1, 822), (17, 9, 2, 822), (17, 9, 3, 822), (17, 9, 4, 822),
   (17, 9, 5, 822), (17, 9, 6, 822), (17, 9, 7, 822), (17, 9, 8, 663)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c5_pass :
    ∀ e ∈ certRowsW_17_43_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 714), (17, 10, 1, 714), (17, 10, 2, 714), (17, 10, 3, 714), (17, 10, 4, 714),
   (17, 10, 5, 714), (17, 10, 6, 714), (17, 10, 7, 714), (17, 10, 8, 714), (17, 10, 9, 566)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c6_pass :
    ∀ e ∈ certRowsW_17_43_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 596), (17, 11, 1, 596), (17, 11, 2, 596), (17, 11, 3, 596), (17, 11, 4, 596),
   (17, 11, 5, 596), (17, 11, 6, 596), (17, 11, 7, 596), (17, 11, 8, 596), (17, 11, 9, 596),
   (17, 11, 10, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c7_pass :
    ∀ e ∈ certRowsW_17_43_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 473), (17, 12, 1, 473), (17, 12, 2, 473), (17, 12, 3, 473), (17, 12, 4, 473),
   (17, 12, 5, 473), (17, 12, 6, 473), (17, 12, 7, 473), (17, 12, 8, 473), (17, 12, 9, 473),
   (17, 12, 10, 473), (17, 12, 11, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c8_pass :
    ∀ e ∈ certRowsW_17_43_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c8 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 348), (17, 13, 1, 348), (17, 13, 2, 348), (17, 13, 3, 348), (17, 13, 4, 348),
   (17, 13, 5, 348), (17, 13, 6, 348), (17, 13, 7, 348), (17, 13, 8, 348), (17, 13, 9, 348),
   (17, 13, 10, 348), (17, 13, 11, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c9_pass :
    ∀ e ∈ certRowsW_17_43_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c9 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c10_pass :
    ∀ e ∈ certRowsW_17_43_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c10 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 226), (17, 14, 1, 226), (17, 14, 2, 226), (17, 14, 3, 226), (17, 14, 4, 226),
   (17, 14, 5, 226), (17, 14, 6, 226), (17, 14, 7, 226), (17, 14, 8, 226), (17, 14, 9, 226),
   (17, 14, 10, 226), (17, 14, 11, 226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c11_pass :
    ∀ e ∈ certRowsW_17_43_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c11 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 181), (17, 14, 13, 92)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c12_pass :
    ∀ e ∈ certRowsW_17_43_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c12 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_43_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 73), (17, 15, 10, 66), (17, 15, 11, 56), (17, 15, 12, 41), (17, 15, 13, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_43_16_c13_pass :
    ∀ e ∈ certRowsW_17_43_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_43_16_c13 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_17_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1107), (17, 4, 1, 1107), (17, 4, 2, 1107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c0_pass :
    ∀ e ∈ certRowsW_17_11_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1099), (17, 5, 1, 1099), (17, 5, 2, 1099), (17, 5, 3, 1099), (17, 5, 4, 851)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c1_pass :
    ∀ e ∈ certRowsW_17_11_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1061), (17, 6, 1, 1061), (17, 6, 2, 1061), (17, 6, 3, 1061), (17, 6, 4, 1061),
   (17, 6, 5, 843)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c2_pass :
    ∀ e ∈ certRowsW_17_11_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 999), (17, 7, 1, 999), (17, 7, 2, 999), (17, 7, 3, 999), (17, 7, 4, 999),
   (17, 7, 5, 999), (17, 7, 6, 805)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c3_pass :
    ∀ e ∈ certRowsW_17_11_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 917), (17, 8, 1, 917), (17, 8, 2, 917), (17, 8, 3, 917), (17, 8, 4, 917),
   (17, 8, 5, 917), (17, 8, 6, 917), (17, 8, 7, 743)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c4_pass :
    ∀ e ∈ certRowsW_17_11_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 820), (17, 9, 1, 820), (17, 9, 2, 820), (17, 9, 3, 820), (17, 9, 4, 820),
   (17, 9, 5, 820), (17, 9, 6, 820), (17, 9, 7, 820), (17, 9, 8, 661)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c5_pass :
    ∀ e ∈ certRowsW_17_11_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 712), (17, 10, 1, 712), (17, 10, 2, 712), (17, 10, 3, 712), (17, 10, 4, 712),
   (17, 10, 5, 712), (17, 10, 6, 712), (17, 10, 7, 712), (17, 10, 8, 712), (17, 10, 9, 564)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c6_pass :
    ∀ e ∈ certRowsW_17_11_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 594), (17, 11, 1, 594), (17, 11, 2, 594), (17, 11, 3, 594), (17, 11, 4, 594),
   (17, 11, 5, 594), (17, 11, 6, 594), (17, 11, 7, 594), (17, 11, 8, 594), (17, 11, 9, 594),
   (17, 11, 10, 456)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c7_pass :
    ∀ e ∈ certRowsW_17_11_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 471), (17, 12, 1, 471), (17, 12, 2, 471), (17, 12, 3, 471), (17, 12, 4, 471),
   (17, 12, 5, 471), (17, 12, 6, 471), (17, 12, 7, 471), (17, 12, 8, 471), (17, 12, 9, 471),
   (17, 12, 10, 471), (17, 12, 11, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c8_pass :
    ∀ e ∈ certRowsW_17_11_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 346), (17, 13, 1, 346), (17, 13, 2, 346), (17, 13, 3, 346), (17, 13, 4, 346),
   (17, 13, 5, 346), (17, 13, 6, 346), (17, 13, 7, 346), (17, 13, 8, 346), (17, 13, 9, 346),
   (17, 13, 10, 346), (17, 13, 11, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c9_pass :
    ∀ e ∈ certRowsW_17_11_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c10_pass :
    ∀ e ∈ certRowsW_17_11_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 225), (17, 14, 1, 225), (17, 14, 2, 225), (17, 14, 3, 225), (17, 14, 4, 225),
   (17, 14, 5, 225), (17, 14, 6, 225), (17, 14, 7, 225), (17, 14, 8, 225), (17, 14, 9, 225),
   (17, 14, 10, 225), (17, 14, 11, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c11_pass :
    ∀ e ∈ certRowsW_17_11_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 179), (17, 14, 13, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c12_pass :
    ∀ e ∈ certRowsW_17_11_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 72), (17, 15, 10, 65), (17, 15, 11, 55), (17, 15, 12, 40), (17, 15, 13, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_4_c13_pass :
    ∀ e ∈ certRowsW_17_11_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1091), (17, 3, 1, 1091)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c0_pass :
    ∀ e ∈ certRowsW_17_45_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1105), (17, 4, 1, 1105), (17, 4, 2, 1105), (17, 4, 3, 835)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c1_pass :
    ∀ e ∈ certRowsW_17_45_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1097), (17, 5, 1, 1097), (17, 5, 2, 1097), (17, 5, 3, 1097), (17, 5, 4, 849)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c2_pass :
    ∀ e ∈ certRowsW_17_45_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1059), (17, 6, 1, 1059), (17, 6, 2, 1059), (17, 6, 3, 1059), (17, 6, 4, 1059),
   (17, 6, 5, 841)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c3_pass :
    ∀ e ∈ certRowsW_17_45_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 997), (17, 7, 1, 997), (17, 7, 2, 997), (17, 7, 3, 997), (17, 7, 4, 997),
   (17, 7, 5, 997), (17, 7, 6, 803)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c4_pass :
    ∀ e ∈ certRowsW_17_45_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 915), (17, 8, 1, 915), (17, 8, 2, 915), (17, 8, 3, 915), (17, 8, 4, 915),
   (17, 8, 5, 915), (17, 8, 6, 915), (17, 8, 7, 741)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c5_pass :
    ∀ e ∈ certRowsW_17_45_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 818), (17, 9, 1, 818), (17, 9, 2, 818), (17, 9, 3, 818), (17, 9, 4, 818),
   (17, 9, 5, 818), (17, 9, 6, 818), (17, 9, 7, 818), (17, 9, 8, 659)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c6_pass :
    ∀ e ∈ certRowsW_17_45_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 710), (17, 10, 1, 710), (17, 10, 2, 710), (17, 10, 3, 710), (17, 10, 4, 710),
   (17, 10, 5, 710), (17, 10, 6, 710), (17, 10, 7, 710), (17, 10, 8, 710), (17, 10, 9, 562)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c7_pass :
    ∀ e ∈ certRowsW_17_45_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 593), (17, 11, 1, 593), (17, 11, 2, 593), (17, 11, 3, 593), (17, 11, 4, 593),
   (17, 11, 5, 593), (17, 11, 6, 593), (17, 11, 7, 593), (17, 11, 8, 593), (17, 11, 9, 593),
   (17, 11, 10, 454)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c8_pass :
    ∀ e ∈ certRowsW_17_45_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 470), (17, 12, 1, 470), (17, 12, 2, 470), (17, 12, 3, 470), (17, 12, 4, 470),
   (17, 12, 5, 470), (17, 12, 6, 470), (17, 12, 7, 470), (17, 12, 8, 470), (17, 12, 9, 470),
   (17, 12, 10, 470), (17, 12, 11, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c9_pass :
    ∀ e ∈ certRowsW_17_45_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 345), (17, 13, 1, 345), (17, 13, 2, 345), (17, 13, 3, 345), (17, 13, 4, 345),
   (17, 13, 5, 345), (17, 13, 6, 345), (17, 13, 7, 345), (17, 13, 8, 345), (17, 13, 9, 345),
   (17, 13, 10, 345), (17, 13, 11, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c10_pass :
    ∀ e ∈ certRowsW_17_45_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c10 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c11_pass :
    ∀ e ∈ certRowsW_17_45_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c11 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 224), (17, 14, 1, 224), (17, 14, 2, 224), (17, 14, 3, 224), (17, 14, 4, 224),
   (17, 14, 5, 224), (17, 14, 6, 224), (17, 14, 7, 224), (17, 14, 8, 224), (17, 14, 9, 224),
   (17, 14, 10, 224), (17, 14, 11, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c12_pass :
    ∀ e ∈ certRowsW_17_45_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c12 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 178), (17, 14, 13, 89)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c13_pass :
    ∀ e ∈ certRowsW_17_45_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c13 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_45_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 71), (17, 15, 10, 64), (17, 15, 11, 54), (17, 15, 12, 39), (17, 15, 13, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_45_16_c14_pass :
    ∀ e ∈ certRowsW_17_45_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c14 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1103), (17, 4, 1, 1103), (17, 4, 2, 1103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c0_pass :
    ∀ e ∈ certRowsW_17_23_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1095), (17, 5, 1, 1095), (17, 5, 2, 1095), (17, 5, 3, 1095), (17, 5, 4, 847)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c1_pass :
    ∀ e ∈ certRowsW_17_23_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1057), (17, 6, 1, 1057), (17, 6, 2, 1057), (17, 6, 3, 1057), (17, 6, 4, 1057),
   (17, 6, 5, 839)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c2_pass :
    ∀ e ∈ certRowsW_17_23_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 995), (17, 7, 1, 995), (17, 7, 2, 995), (17, 7, 3, 995), (17, 7, 4, 995),
   (17, 7, 5, 995), (17, 7, 6, 801)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c3_pass :
    ∀ e ∈ certRowsW_17_23_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 913), (17, 8, 1, 913), (17, 8, 2, 913), (17, 8, 3, 913), (17, 8, 4, 913),
   (17, 8, 5, 913), (17, 8, 6, 913), (17, 8, 7, 739)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c4_pass :
    ∀ e ∈ certRowsW_17_23_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 817), (17, 9, 1, 817), (17, 9, 2, 817), (17, 9, 3, 817), (17, 9, 4, 817),
   (17, 9, 5, 817), (17, 9, 6, 817), (17, 9, 7, 817), (17, 9, 8, 657)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c5_pass :
    ∀ e ∈ certRowsW_17_23_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 708), (17, 10, 1, 708), (17, 10, 2, 708), (17, 10, 3, 708), (17, 10, 4, 708),
   (17, 10, 5, 708), (17, 10, 6, 708), (17, 10, 7, 708), (17, 10, 8, 708), (17, 10, 9, 561)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c6_pass :
    ∀ e ∈ certRowsW_17_23_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 591), (17, 11, 1, 591), (17, 11, 2, 591), (17, 11, 3, 591), (17, 11, 4, 591),
   (17, 11, 5, 591), (17, 11, 6, 591), (17, 11, 7, 591), (17, 11, 8, 591), (17, 11, 9, 591),
   (17, 11, 10, 452)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c7_pass :
    ∀ e ∈ certRowsW_17_23_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 468), (17, 12, 1, 468), (17, 12, 2, 468), (17, 12, 3, 468), (17, 12, 4, 468),
   (17, 12, 5, 468), (17, 12, 6, 468), (17, 12, 7, 468), (17, 12, 8, 468), (17, 12, 9, 468),
   (17, 12, 10, 468), (17, 12, 11, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c8_pass :
    ∀ e ∈ certRowsW_17_23_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 344), (17, 13, 1, 344), (17, 13, 2, 344), (17, 13, 3, 344), (17, 13, 4, 344),
   (17, 13, 5, 344), (17, 13, 6, 344), (17, 13, 7, 344), (17, 13, 8, 344), (17, 13, 9, 344),
   (17, 13, 10, 344), (17, 13, 11, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c9_pass :
    ∀ e ∈ certRowsW_17_23_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c10_pass :
    ∀ e ∈ certRowsW_17_23_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 223), (17, 14, 1, 223), (17, 14, 2, 223), (17, 14, 3, 223), (17, 14, 4, 223),
   (17, 14, 5, 223), (17, 14, 6, 223), (17, 14, 7, 223), (17, 14, 8, 223), (17, 14, 9, 223),
   (17, 14, 10, 223), (17, 14, 11, 223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c11_pass :
    ∀ e ∈ certRowsW_17_23_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 177), (17, 14, 13, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c12_pass :
    ∀ e ∈ certRowsW_17_23_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 11, 53), (17, 15, 13, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_23_8_c13_pass :
    ∀ e ∈ certRowsW_17_23_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1102), (17, 4, 1, 1102), (17, 4, 2, 1102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c0_pass :
    ∀ e ∈ certRowsW_17_47_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1093), (17, 5, 1, 1093), (17, 5, 2, 1093), (17, 5, 3, 1093), (17, 5, 4, 846)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c1_pass :
    ∀ e ∈ certRowsW_17_47_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1055), (17, 6, 1, 1055), (17, 6, 2, 1055), (17, 6, 3, 1055), (17, 6, 4, 1055),
   (17, 6, 5, 837)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c2_pass :
    ∀ e ∈ certRowsW_17_47_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 993), (17, 7, 1, 993), (17, 7, 2, 993), (17, 7, 3, 993), (17, 7, 4, 993),
   (17, 7, 5, 993), (17, 7, 6, 799)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c3_pass :
    ∀ e ∈ certRowsW_17_47_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 911), (17, 8, 1, 911), (17, 8, 2, 911), (17, 8, 3, 911), (17, 8, 4, 911),
   (17, 8, 5, 911), (17, 8, 6, 911), (17, 8, 7, 737)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c4_pass :
    ∀ e ∈ certRowsW_17_47_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 815), (17, 9, 1, 815), (17, 9, 2, 815), (17, 9, 3, 815), (17, 9, 4, 815),
   (17, 9, 5, 815), (17, 9, 6, 815), (17, 9, 7, 815), (17, 9, 8, 655)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c5_pass :
    ∀ e ∈ certRowsW_17_47_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 706), (17, 10, 1, 706), (17, 10, 2, 706), (17, 10, 3, 706), (17, 10, 4, 706),
   (17, 10, 5, 706), (17, 10, 6, 706), (17, 10, 7, 706), (17, 10, 8, 706), (17, 10, 9, 559)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c6_pass :
    ∀ e ∈ certRowsW_17_47_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 589), (17, 11, 1, 589), (17, 11, 2, 589), (17, 11, 3, 589), (17, 11, 4, 589),
   (17, 11, 5, 589), (17, 11, 6, 589), (17, 11, 7, 589), (17, 11, 8, 589), (17, 11, 9, 589),
   (17, 11, 10, 450)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c7_pass :
    ∀ e ∈ certRowsW_17_47_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c7 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 467), (17, 12, 1, 467), (17, 12, 2, 467), (17, 12, 3, 467), (17, 12, 4, 467),
   (17, 12, 5, 467), (17, 12, 6, 467), (17, 12, 7, 467), (17, 12, 8, 467), (17, 12, 9, 467),
   (17, 12, 10, 467), (17, 12, 11, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c8_pass :
    ∀ e ∈ certRowsW_17_47_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c8 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 343), (17, 13, 1, 343), (17, 13, 2, 343), (17, 13, 3, 343), (17, 13, 4, 343),
   (17, 13, 5, 343), (17, 13, 6, 343), (17, 13, 7, 343), (17, 13, 8, 343), (17, 13, 9, 343),
   (17, 13, 10, 343), (17, 13, 11, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c9_pass :
    ∀ e ∈ certRowsW_17_47_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c9 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 211)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c10_pass :
    ∀ e ∈ certRowsW_17_47_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c10 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 222), (17, 14, 1, 222), (17, 14, 2, 222), (17, 14, 3, 222), (17, 14, 4, 222),
   (17, 14, 5, 222), (17, 14, 6, 222), (17, 14, 7, 222), (17, 14, 8, 222), (17, 14, 9, 222),
   (17, 14, 10, 222), (17, 14, 11, 222)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c11_pass :
    ∀ e ∈ certRowsW_17_47_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c11 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 176), (17, 14, 13, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c12_pass :
    ∀ e ∈ certRowsW_17_47_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c12 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 8, 75), (17, 15, 9, 70), (17, 15, 10, 63), (17, 15, 12, 38)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_47_16_c13_pass :
    ∀ e ∈ certRowsW_17_47_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c13 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1100), (17, 4, 1, 1100), (17, 4, 2, 1100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c0_pass :
    ∀ e ∈ certRowsW_17_3_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1091), (17, 5, 1, 1091), (17, 5, 2, 1091), (17, 5, 3, 1091), (17, 5, 4, 844)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c1_pass :
    ∀ e ∈ certRowsW_17_3_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1053), (17, 6, 1, 1053), (17, 6, 2, 1053), (17, 6, 3, 1053), (17, 6, 4, 1053),
   (17, 6, 5, 835)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c2_pass :
    ∀ e ∈ certRowsW_17_3_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 991), (17, 7, 1, 991), (17, 7, 2, 991), (17, 7, 3, 991), (17, 7, 4, 991),
   (17, 7, 5, 991), (17, 7, 6, 797)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c3_pass :
    ∀ e ∈ certRowsW_17_3_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 909), (17, 8, 1, 909), (17, 8, 2, 909), (17, 8, 3, 909), (17, 8, 4, 909),
   (17, 8, 5, 909), (17, 8, 6, 909), (17, 8, 7, 735)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c4_pass :
    ∀ e ∈ certRowsW_17_3_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 813), (17, 9, 1, 813), (17, 9, 2, 813), (17, 9, 3, 813), (17, 9, 4, 813),
   (17, 9, 5, 813), (17, 9, 6, 813), (17, 9, 7, 813), (17, 9, 8, 653)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c5_pass :
    ∀ e ∈ certRowsW_17_3_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 705), (17, 10, 1, 705), (17, 10, 2, 705), (17, 10, 3, 705), (17, 10, 4, 705),
   (17, 10, 5, 705), (17, 10, 6, 705), (17, 10, 7, 705), (17, 10, 8, 705), (17, 10, 9, 557)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c6_pass :
    ∀ e ∈ certRowsW_17_3_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 588), (17, 11, 1, 588), (17, 11, 2, 588), (17, 11, 3, 588), (17, 11, 4, 588),
   (17, 11, 5, 588), (17, 11, 6, 588), (17, 11, 7, 588), (17, 11, 8, 588), (17, 11, 9, 588),
   (17, 11, 10, 449)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c7_pass :
    ∀ e ∈ certRowsW_17_3_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 465), (17, 12, 1, 465), (17, 12, 2, 465), (17, 12, 3, 465), (17, 12, 4, 465),
   (17, 12, 5, 465), (17, 12, 6, 465), (17, 12, 7, 465), (17, 12, 8, 465), (17, 12, 9, 465),
   (17, 12, 10, 465), (17, 12, 11, 332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c8_pass :
    ∀ e ∈ certRowsW_17_3_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 342), (17, 13, 1, 342), (17, 13, 2, 342), (17, 13, 3, 342), (17, 13, 4, 342),
   (17, 13, 5, 342), (17, 13, 6, 342), (17, 13, 7, 342), (17, 13, 8, 342), (17, 13, 9, 342),
   (17, 13, 10, 342), (17, 13, 11, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c9_pass :
    ∀ e ∈ certRowsW_17_3_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c10_pass :
    ∀ e ∈ certRowsW_17_3_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c10 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 221), (17, 14, 1, 221), (17, 14, 2, 221), (17, 14, 3, 221), (17, 14, 4, 221),
   (17, 14, 5, 221), (17, 14, 6, 221), (17, 14, 7, 221), (17, 14, 8, 221), (17, 14, 9, 221),
   (17, 14, 10, 221), (17, 14, 11, 221)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c11_pass :
    ∀ e ∈ certRowsW_17_3_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c11 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 175), (17, 14, 13, 86)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c12_pass :
    ∀ e ∈ certRowsW_17_3_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c12 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_3_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 69), (17, 15, 10, 62), (17, 15, 11, 52), (17, 15, 12, 37), (17, 15, 13, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_3_1_c13_pass :
    ∀ e ∈ certRowsW_17_3_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_1_c13 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_17_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1099), (17, 4, 1, 1099), (17, 4, 2, 1099)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c0_pass :
    ∀ e ∈ certRowsW_17_49_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1089), (17, 5, 1, 1089), (17, 5, 2, 1089), (17, 5, 3, 1089), (17, 5, 4, 843)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c1_pass :
    ∀ e ∈ certRowsW_17_49_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1051), (17, 6, 1, 1051), (17, 6, 2, 1051), (17, 6, 3, 1051), (17, 6, 4, 1051),
   (17, 6, 5, 833)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c2_pass :
    ∀ e ∈ certRowsW_17_49_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 989), (17, 7, 1, 989), (17, 7, 2, 989), (17, 7, 3, 989), (17, 7, 4, 989),
   (17, 7, 5, 989), (17, 7, 6, 795)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c3_pass :
    ∀ e ∈ certRowsW_17_49_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 908), (17, 8, 1, 908), (17, 8, 2, 908), (17, 8, 3, 908), (17, 8, 4, 908),
   (17, 8, 5, 908), (17, 8, 6, 908), (17, 8, 7, 733)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c4_pass :
    ∀ e ∈ certRowsW_17_49_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 811), (17, 9, 1, 811), (17, 9, 2, 811), (17, 9, 3, 811), (17, 9, 4, 811),
   (17, 9, 5, 811), (17, 9, 6, 811), (17, 9, 7, 811), (17, 9, 8, 652)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c5_pass :
    ∀ e ∈ certRowsW_17_49_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 703), (17, 10, 1, 703), (17, 10, 2, 703), (17, 10, 3, 703), (17, 10, 4, 703),
   (17, 10, 5, 703), (17, 10, 6, 703), (17, 10, 7, 703), (17, 10, 8, 703), (17, 10, 9, 555)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c6_pass :
    ∀ e ∈ certRowsW_17_49_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 586), (17, 11, 1, 586), (17, 11, 2, 586), (17, 11, 3, 586), (17, 11, 4, 586),
   (17, 11, 5, 586), (17, 11, 6, 586), (17, 11, 7, 586), (17, 11, 8, 586), (17, 11, 9, 586),
   (17, 11, 10, 447)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c7_pass :
    ∀ e ∈ certRowsW_17_49_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 464), (17, 12, 1, 464), (17, 12, 2, 464), (17, 12, 3, 464), (17, 12, 4, 464),
   (17, 12, 5, 464), (17, 12, 6, 464), (17, 12, 7, 464), (17, 12, 8, 464), (17, 12, 9, 464),
   (17, 12, 10, 464), (17, 12, 11, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c8_pass :
    ∀ e ∈ certRowsW_17_49_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 340), (17, 13, 1, 340), (17, 13, 2, 340), (17, 13, 3, 340), (17, 13, 4, 340),
   (17, 13, 5, 340), (17, 13, 6, 340), (17, 13, 7, 340), (17, 13, 8, 340), (17, 13, 9, 340),
   (17, 13, 10, 340), (17, 13, 11, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c9_pass :
    ∀ e ∈ certRowsW_17_49_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 208)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c10_pass :
    ∀ e ∈ certRowsW_17_49_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c10 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 220), (17, 14, 1, 220), (17, 14, 2, 220), (17, 14, 3, 220), (17, 14, 4, 220),
   (17, 14, 5, 220), (17, 14, 6, 220), (17, 14, 7, 220), (17, 14, 8, 220), (17, 14, 9, 220),
   (17, 14, 10, 220), (17, 14, 11, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c11_pass :
    ∀ e ∈ certRowsW_17_49_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c11 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 174), (17, 14, 13, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c12_pass :
    ∀ e ∈ certRowsW_17_49_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c12 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_49_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 8, 74), (17, 15, 10, 61), (17, 15, 11, 51), (17, 15, 12, 36), (17, 15, 13, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_49_16_c13_pass :
    ∀ e ∈ certRowsW_17_49_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_49_16_c13 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_17_25_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1098), (17, 4, 1, 1098), (17, 4, 2, 1098)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c0_pass :
    ∀ e ∈ certRowsW_17_25_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1087), (17, 5, 1, 1087), (17, 5, 2, 1087), (17, 5, 3, 1087), (17, 5, 4, 842)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c1_pass :
    ∀ e ∈ certRowsW_17_25_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1049), (17, 6, 1, 1049), (17, 6, 2, 1049), (17, 6, 3, 1049), (17, 6, 4, 1049),
   (17, 6, 5, 831)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c2_pass :
    ∀ e ∈ certRowsW_17_25_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 987), (17, 7, 1, 987), (17, 7, 2, 987), (17, 7, 3, 987), (17, 7, 4, 987),
   (17, 7, 5, 987), (17, 7, 6, 793)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c3_pass :
    ∀ e ∈ certRowsW_17_25_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 906), (17, 8, 1, 906), (17, 8, 2, 906), (17, 8, 3, 906), (17, 8, 4, 906),
   (17, 8, 5, 906), (17, 8, 6, 906), (17, 8, 7, 731)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c4_pass :
    ∀ e ∈ certRowsW_17_25_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 809), (17, 9, 1, 809), (17, 9, 2, 809), (17, 9, 3, 809), (17, 9, 4, 809),
   (17, 9, 5, 809), (17, 9, 6, 809), (17, 9, 7, 809), (17, 9, 8, 650)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c5_pass :
    ∀ e ∈ certRowsW_17_25_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 701), (17, 10, 1, 701), (17, 10, 2, 701), (17, 10, 3, 701), (17, 10, 4, 701),
   (17, 10, 5, 701), (17, 10, 6, 701), (17, 10, 7, 701), (17, 10, 8, 701), (17, 10, 9, 553)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c6_pass :
    ∀ e ∈ certRowsW_17_25_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 585), (17, 11, 1, 585), (17, 11, 2, 585), (17, 11, 3, 585), (17, 11, 4, 585),
   (17, 11, 5, 585), (17, 11, 6, 585), (17, 11, 7, 585), (17, 11, 8, 585), (17, 11, 9, 585),
   (17, 11, 10, 445)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c7_pass :
    ∀ e ∈ certRowsW_17_25_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 463), (17, 12, 1, 463), (17, 12, 2, 463), (17, 12, 3, 463), (17, 12, 4, 463),
   (17, 12, 5, 463), (17, 12, 6, 463), (17, 12, 7, 463), (17, 12, 8, 463), (17, 12, 9, 463),
   (17, 12, 10, 463), (17, 12, 11, 329)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c8_pass :
    ∀ e ∈ certRowsW_17_25_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 339), (17, 13, 1, 339), (17, 13, 2, 339), (17, 13, 3, 339), (17, 13, 4, 339),
   (17, 13, 5, 339), (17, 13, 6, 339), (17, 13, 7, 339), (17, 13, 8, 339), (17, 13, 9, 339),
   (17, 13, 10, 339), (17, 13, 11, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c9_pass :
    ∀ e ∈ certRowsW_17_25_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c9 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c10_pass :
    ∀ e ∈ certRowsW_17_25_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c10 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 219), (17, 14, 1, 219), (17, 14, 2, 219), (17, 14, 3, 219), (17, 14, 4, 219),
   (17, 14, 5, 219), (17, 14, 6, 219), (17, 14, 7, 219), (17, 14, 8, 219), (17, 14, 9, 219),
   (17, 14, 10, 219), (17, 14, 11, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c11_pass :
    ∀ e ∈ certRowsW_17_25_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c11 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 173), (17, 14, 13, 83)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c12_pass :
    ∀ e ∈ certRowsW_17_25_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c12 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_25_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 8, 73), (17, 15, 9, 68), (17, 15, 13, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_25_8_c13_pass :
    ∀ e ∈ certRowsW_17_25_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_25_8_c13 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_17_51_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1085), (17, 5, 1, 1085), (17, 5, 2, 1085), (17, 5, 3, 1085)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c0_pass :
    ∀ e ∈ certRowsW_17_51_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c0 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1047), (17, 6, 1, 1047), (17, 6, 2, 1047), (17, 6, 3, 1047), (17, 6, 4, 1047),
   (17, 6, 5, 829)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c1_pass :
    ∀ e ∈ certRowsW_17_51_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c1 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 985), (17, 7, 1, 985), (17, 7, 2, 985), (17, 7, 3, 985), (17, 7, 4, 985),
   (17, 7, 5, 985), (17, 7, 6, 791)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c2_pass :
    ∀ e ∈ certRowsW_17_51_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c2 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 904), (17, 8, 1, 904), (17, 8, 2, 904), (17, 8, 3, 904), (17, 8, 4, 904),
   (17, 8, 5, 904), (17, 8, 6, 904), (17, 8, 7, 729)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c3_pass :
    ∀ e ∈ certRowsW_17_51_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c3 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 808), (17, 9, 1, 808), (17, 9, 2, 808), (17, 9, 3, 808), (17, 9, 4, 808),
   (17, 9, 5, 808), (17, 9, 6, 808), (17, 9, 7, 808), (17, 9, 8, 648)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c4_pass :
    ∀ e ∈ certRowsW_17_51_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c4 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 700), (17, 10, 1, 700), (17, 10, 2, 700), (17, 10, 3, 700), (17, 10, 4, 700),
   (17, 10, 5, 700), (17, 10, 6, 700), (17, 10, 7, 700), (17, 10, 8, 700), (17, 10, 9, 552)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c5_pass :
    ∀ e ∈ certRowsW_17_51_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c5 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 583), (17, 11, 1, 583), (17, 11, 2, 583), (17, 11, 3, 583), (17, 11, 4, 583),
   (17, 11, 5, 583), (17, 11, 6, 583), (17, 11, 7, 583), (17, 11, 8, 583), (17, 11, 9, 583),
   (17, 11, 10, 444)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c6_pass :
    ∀ e ∈ certRowsW_17_51_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c6 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 462), (17, 12, 1, 462), (17, 12, 2, 462), (17, 12, 3, 462), (17, 12, 4, 462),
   (17, 12, 5, 462), (17, 12, 6, 462), (17, 12, 7, 462), (17, 12, 8, 462), (17, 12, 9, 462),
   (17, 12, 10, 462), (17, 12, 11, 327)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c7_pass :
    ∀ e ∈ certRowsW_17_51_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c7 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 338), (17, 13, 1, 338), (17, 13, 2, 338), (17, 13, 3, 338), (17, 13, 4, 338),
   (17, 13, 5, 338), (17, 13, 6, 338), (17, 13, 7, 338), (17, 13, 8, 338), (17, 13, 9, 338),
   (17, 13, 10, 338), (17, 13, 11, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c8_pass :
    ∀ e ∈ certRowsW_17_51_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c8 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c9_pass :
    ∀ e ∈ certRowsW_17_51_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c9 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 172), (17, 14, 13, 82)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c10_pass :
    ∀ e ∈ certRowsW_17_51_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c10 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_51_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 67), (17, 15, 10, 60), (17, 15, 11, 50), (17, 15, 12, 35), (17, 15, 13, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_51_16_c11_pass :
    ∀ e ∈ certRowsW_17_51_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_51_16_c11 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_17_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1097), (17, 4, 1, 1097), (17, 4, 2, 1097)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c0_pass :
    ∀ e ∈ certRowsW_17_13_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1083), (17, 5, 1, 1083), (17, 5, 2, 1083), (17, 5, 3, 1083), (17, 5, 4, 841)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c1_pass :
    ∀ e ∈ certRowsW_17_13_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1045), (17, 6, 1, 1045), (17, 6, 2, 1045), (17, 6, 3, 1045), (17, 6, 4, 1045),
   (17, 6, 5, 827)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c2_pass :
    ∀ e ∈ certRowsW_17_13_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 983), (17, 7, 1, 983), (17, 7, 2, 983), (17, 7, 3, 983), (17, 7, 4, 983),
   (17, 7, 5, 983), (17, 7, 6, 789)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c3_pass :
    ∀ e ∈ certRowsW_17_13_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 902), (17, 8, 1, 902), (17, 8, 2, 902), (17, 8, 3, 902), (17, 8, 4, 902),
   (17, 8, 5, 902), (17, 8, 6, 902), (17, 8, 7, 727)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c4_pass :
    ∀ e ∈ certRowsW_17_13_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 806), (17, 9, 1, 806), (17, 9, 2, 806), (17, 9, 3, 806), (17, 9, 4, 806),
   (17, 9, 5, 806), (17, 9, 6, 806), (17, 9, 7, 806), (17, 9, 8, 646)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c5_pass :
    ∀ e ∈ certRowsW_17_13_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 698), (17, 10, 1, 698), (17, 10, 2, 698), (17, 10, 3, 698), (17, 10, 4, 698),
   (17, 10, 5, 698), (17, 10, 6, 698), (17, 10, 7, 698), (17, 10, 8, 698), (17, 10, 9, 550)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c6_pass :
    ∀ e ∈ certRowsW_17_13_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 582), (17, 11, 1, 582), (17, 11, 2, 582), (17, 11, 3, 582), (17, 11, 4, 582),
   (17, 11, 5, 582), (17, 11, 6, 582), (17, 11, 7, 582), (17, 11, 8, 582), (17, 11, 9, 582),
   (17, 11, 10, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c7_pass :
    ∀ e ∈ certRowsW_17_13_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 460), (17, 12, 1, 460), (17, 12, 2, 460), (17, 12, 3, 460), (17, 12, 4, 460),
   (17, 12, 5, 460), (17, 12, 6, 460), (17, 12, 7, 460), (17, 12, 8, 460), (17, 12, 9, 460),
   (17, 12, 10, 460), (17, 12, 11, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c8_pass :
    ∀ e ∈ certRowsW_17_13_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 337), (17, 13, 1, 337), (17, 13, 2, 337), (17, 13, 3, 337), (17, 13, 4, 337),
   (17, 13, 5, 337), (17, 13, 6, 337), (17, 13, 7, 337), (17, 13, 8, 337), (17, 13, 9, 337),
   (17, 13, 10, 337), (17, 13, 11, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c9_pass :
    ∀ e ∈ certRowsW_17_13_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 204)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c10_pass :
    ∀ e ∈ certRowsW_17_13_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 218), (17, 14, 1, 218), (17, 14, 2, 218), (17, 14, 3, 218), (17, 14, 4, 218),
   (17, 14, 5, 218), (17, 14, 6, 218), (17, 14, 7, 218), (17, 14, 8, 218), (17, 14, 9, 218),
   (17, 14, 10, 218), (17, 14, 11, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c11_pass :
    ∀ e ∈ certRowsW_17_13_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 171), (17, 14, 13, 81)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c12_pass :
    ∀ e ∈ certRowsW_17_13_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_13_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 8, 72), (17, 15, 10, 59), (17, 15, 11, 49), (17, 15, 12, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_13_4_c13_pass :
    ∀ e ∈ certRowsW_17_13_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_13_4_c13 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_17_53_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1096), (17, 4, 1, 1096), (17, 4, 2, 1096)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c0_pass :
    ∀ e ∈ certRowsW_17_53_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c0 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1082), (17, 5, 1, 1082), (17, 5, 2, 1082), (17, 5, 3, 1082), (17, 5, 4, 840)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c1_pass :
    ∀ e ∈ certRowsW_17_53_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c1 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1043), (17, 6, 1, 1043), (17, 6, 2, 1043), (17, 6, 3, 1043), (17, 6, 4, 1043),
   (17, 6, 5, 826)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c2_pass :
    ∀ e ∈ certRowsW_17_53_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c2 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 981), (17, 7, 1, 981), (17, 7, 2, 981), (17, 7, 3, 981), (17, 7, 4, 981),
   (17, 7, 5, 981), (17, 7, 6, 787)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c3_pass :
    ∀ e ∈ certRowsW_17_53_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c3 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 900), (17, 8, 1, 900), (17, 8, 2, 900), (17, 8, 3, 900), (17, 8, 4, 900),
   (17, 8, 5, 900), (17, 8, 6, 900), (17, 8, 7, 725)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c4_pass :
    ∀ e ∈ certRowsW_17_53_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c4 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 804), (17, 9, 1, 804), (17, 9, 2, 804), (17, 9, 3, 804), (17, 9, 4, 804),
   (17, 9, 5, 804), (17, 9, 6, 804), (17, 9, 7, 804), (17, 9, 8, 644)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c5_pass :
    ∀ e ∈ certRowsW_17_53_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c5 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 697), (17, 10, 1, 697), (17, 10, 2, 697), (17, 10, 3, 697), (17, 10, 4, 697),
   (17, 10, 5, 697), (17, 10, 6, 697), (17, 10, 7, 697), (17, 10, 8, 697), (17, 10, 9, 548)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c6_pass :
    ∀ e ∈ certRowsW_17_53_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c6 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 580), (17, 11, 1, 580), (17, 11, 2, 580), (17, 11, 3, 580), (17, 11, 4, 580),
   (17, 11, 5, 580), (17, 11, 6, 580), (17, 11, 7, 580), (17, 11, 8, 580), (17, 11, 9, 580),
   (17, 11, 10, 441)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c7_pass :
    ∀ e ∈ certRowsW_17_53_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c7 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 459), (17, 12, 1, 459), (17, 12, 2, 459), (17, 12, 3, 459), (17, 12, 4, 459),
   (17, 12, 5, 459), (17, 12, 6, 459), (17, 12, 7, 459), (17, 12, 8, 459), (17, 12, 9, 459),
   (17, 12, 10, 459), (17, 12, 11, 324)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c8_pass :
    ∀ e ∈ certRowsW_17_53_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c8 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 336), (17, 13, 1, 336), (17, 13, 2, 336), (17, 13, 3, 336), (17, 13, 4, 336),
   (17, 13, 5, 336), (17, 13, 6, 336), (17, 13, 7, 336), (17, 13, 8, 336), (17, 13, 9, 336),
   (17, 13, 10, 336), (17, 13, 11, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c9_pass :
    ∀ e ∈ certRowsW_17_53_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c9 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 203)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c10_pass :
    ∀ e ∈ certRowsW_17_53_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c10 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 217), (17, 14, 1, 217), (17, 14, 2, 217), (17, 14, 3, 217), (17, 14, 4, 217),
   (17, 14, 5, 217), (17, 14, 6, 217), (17, 14, 7, 217), (17, 14, 8, 217), (17, 14, 9, 217),
   (17, 14, 10, 217), (17, 14, 11, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c11_pass :
    ∀ e ∈ certRowsW_17_53_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c11 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 13, 80)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c12_pass :
    ∀ e ∈ certRowsW_17_53_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c12 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_53_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 66), (17, 15, 13, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_53_16_c13_pass :
    ∀ e ∈ certRowsW_17_53_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_53_16_c13 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1080), (17, 5, 1, 1080), (17, 5, 2, 1080), (17, 5, 3, 1080)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c0_pass :
    ∀ e ∈ certRowsW_17_27_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1042), (17, 6, 1, 1042), (17, 6, 2, 1042), (17, 6, 3, 1042), (17, 6, 4, 1042),
   (17, 6, 5, 824)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c1_pass :
    ∀ e ∈ certRowsW_17_27_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 980), (17, 7, 1, 980), (17, 7, 2, 980), (17, 7, 3, 980), (17, 7, 4, 980),
   (17, 7, 5, 980), (17, 7, 6, 786)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c2_pass :
    ∀ e ∈ certRowsW_17_27_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 899), (17, 8, 1, 899), (17, 8, 2, 899), (17, 8, 3, 899), (17, 8, 4, 899),
   (17, 8, 5, 899), (17, 8, 6, 899), (17, 8, 7, 724)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c3_pass :
    ∀ e ∈ certRowsW_17_27_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 803), (17, 9, 1, 803), (17, 9, 2, 803), (17, 9, 3, 803), (17, 9, 4, 803),
   (17, 9, 5, 803), (17, 9, 6, 803), (17, 9, 7, 803), (17, 9, 8, 643)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c4_pass :
    ∀ e ∈ certRowsW_17_27_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 695), (17, 10, 1, 695), (17, 10, 2, 695), (17, 10, 3, 695), (17, 10, 4, 695),
   (17, 10, 5, 695), (17, 10, 6, 695), (17, 10, 7, 695), (17, 10, 8, 695), (17, 10, 9, 547)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c5_pass :
    ∀ e ∈ certRowsW_17_27_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 579), (17, 11, 1, 579), (17, 11, 2, 579), (17, 11, 3, 579), (17, 11, 4, 579),
   (17, 11, 5, 579), (17, 11, 6, 579), (17, 11, 7, 579), (17, 11, 8, 579), (17, 11, 9, 579),
   (17, 11, 10, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c6_pass :
    ∀ e ∈ certRowsW_17_27_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 458), (17, 12, 1, 458), (17, 12, 2, 458), (17, 12, 3, 458), (17, 12, 4, 458),
   (17, 12, 5, 458), (17, 12, 6, 458), (17, 12, 7, 458), (17, 12, 8, 458), (17, 12, 9, 458),
   (17, 12, 10, 458), (17, 12, 11, 323)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c7_pass :
    ∀ e ∈ certRowsW_17_27_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 335), (17, 13, 1, 335), (17, 13, 2, 335), (17, 13, 3, 335), (17, 13, 4, 335),
   (17, 13, 5, 335), (17, 13, 6, 335), (17, 13, 7, 335), (17, 13, 8, 335), (17, 13, 9, 335),
   (17, 13, 10, 335), (17, 13, 11, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c8_pass :
    ∀ e ∈ certRowsW_17_27_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 202)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c9_pass :
    ∀ e ∈ certRowsW_17_27_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 216), (17, 14, 1, 216), (17, 14, 2, 216), (17, 14, 3, 216), (17, 14, 4, 216),
   (17, 14, 5, 216), (17, 14, 6, 216), (17, 14, 7, 216), (17, 14, 8, 216), (17, 14, 9, 216),
   (17, 14, 10, 216), (17, 14, 11, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c10_pass :
    ∀ e ∈ certRowsW_17_27_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 170), (17, 14, 13, 79)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c11_pass :
    ∀ e ∈ certRowsW_17_27_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 7, 75), (17, 15, 8, 71), (17, 15, 9, 65), (17, 15, 10, 58), (17, 15, 11, 48),
   (17, 15, 12, 33), (17, 15, 13, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_27_8_c12_pass :
    ∀ e ∈ certRowsW_17_27_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_55_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1078), (17, 5, 1, 1078), (17, 5, 2, 1078), (17, 5, 3, 1078)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c0_pass :
    ∀ e ∈ certRowsW_17_55_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c0 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1040), (17, 6, 1, 1040), (17, 6, 2, 1040), (17, 6, 3, 1040), (17, 6, 4, 1040),
   (17, 6, 5, 822)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c1_pass :
    ∀ e ∈ certRowsW_17_55_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c1 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 978), (17, 7, 1, 978), (17, 7, 2, 978), (17, 7, 3, 978), (17, 7, 4, 978),
   (17, 7, 5, 978), (17, 7, 6, 784)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c2_pass :
    ∀ e ∈ certRowsW_17_55_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c2 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 897), (17, 8, 1, 897), (17, 8, 2, 897), (17, 8, 3, 897), (17, 8, 4, 897),
   (17, 8, 5, 897), (17, 8, 6, 897), (17, 8, 7, 722)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c3_pass :
    ∀ e ∈ certRowsW_17_55_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c3 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 801), (17, 9, 1, 801), (17, 9, 2, 801), (17, 9, 3, 801), (17, 9, 4, 801),
   (17, 9, 5, 801), (17, 9, 6, 801), (17, 9, 7, 801), (17, 9, 8, 641)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c4_pass :
    ∀ e ∈ certRowsW_17_55_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c4 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 694), (17, 10, 1, 694), (17, 10, 2, 694), (17, 10, 3, 694), (17, 10, 4, 694),
   (17, 10, 5, 694), (17, 10, 6, 694), (17, 10, 7, 694), (17, 10, 8, 694), (17, 10, 9, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c5_pass :
    ∀ e ∈ certRowsW_17_55_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c5 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 578), (17, 11, 1, 578), (17, 11, 2, 578), (17, 11, 3, 578), (17, 11, 4, 578),
   (17, 11, 5, 578), (17, 11, 6, 578), (17, 11, 7, 578), (17, 11, 8, 578), (17, 11, 9, 578),
   (17, 11, 10, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c6_pass :
    ∀ e ∈ certRowsW_17_55_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c6 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 457), (17, 12, 1, 457), (17, 12, 2, 457), (17, 12, 3, 457), (17, 12, 4, 457),
   (17, 12, 5, 457), (17, 12, 6, 457), (17, 12, 7, 457), (17, 12, 8, 457), (17, 12, 9, 457),
   (17, 12, 10, 457), (17, 12, 11, 322)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c7_pass :
    ∀ e ∈ certRowsW_17_55_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c7 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 334), (17, 13, 1, 334), (17, 13, 2, 334), (17, 13, 3, 334), (17, 13, 4, 334),
   (17, 13, 5, 334), (17, 13, 6, 334), (17, 13, 7, 334), (17, 13, 8, 334), (17, 13, 9, 334),
   (17, 13, 10, 334), (17, 13, 11, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c8_pass :
    ∀ e ∈ certRowsW_17_55_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c8 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 201)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c9_pass :
    ∀ e ∈ certRowsW_17_55_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c9 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 169), (17, 14, 13, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c10_pass :
    ∀ e ∈ certRowsW_17_55_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c10 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 8, 70), (17, 15, 11, 47), (17, 15, 12, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_55_16_c11_pass :
    ∀ e ∈ certRowsW_17_55_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c11 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1095), (17, 4, 1, 1095), (17, 4, 2, 1095)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c0_pass :
    ∀ e ∈ certRowsW_17_7_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1076), (17, 5, 1, 1076), (17, 5, 2, 1076), (17, 5, 3, 1076), (17, 5, 4, 839)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c1_pass :
    ∀ e ∈ certRowsW_17_7_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1038), (17, 6, 1, 1038), (17, 6, 2, 1038), (17, 6, 3, 1038), (17, 6, 4, 1038),
   (17, 6, 5, 820)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c2_pass :
    ∀ e ∈ certRowsW_17_7_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 976), (17, 7, 1, 976), (17, 7, 2, 976), (17, 7, 3, 976), (17, 7, 4, 976),
   (17, 7, 5, 976), (17, 7, 6, 782)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c3_pass :
    ∀ e ∈ certRowsW_17_7_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 895), (17, 8, 1, 895), (17, 8, 2, 895), (17, 8, 3, 895), (17, 8, 4, 895),
   (17, 8, 5, 895), (17, 8, 6, 895), (17, 8, 7, 720)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c4_pass :
    ∀ e ∈ certRowsW_17_7_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 800), (17, 9, 1, 800), (17, 9, 2, 800), (17, 9, 3, 800), (17, 9, 4, 800),
   (17, 9, 5, 800), (17, 9, 6, 800), (17, 9, 7, 800), (17, 9, 8, 639)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c5_pass :
    ∀ e ∈ certRowsW_17_7_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 692), (17, 10, 1, 692), (17, 10, 2, 692), (17, 10, 3, 692), (17, 10, 4, 692),
   (17, 10, 5, 692), (17, 10, 6, 692), (17, 10, 7, 692), (17, 10, 8, 692), (17, 10, 9, 544)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c6_pass :
    ∀ e ∈ certRowsW_17_7_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 576), (17, 11, 1, 576), (17, 11, 2, 576), (17, 11, 3, 576), (17, 11, 4, 576),
   (17, 11, 5, 576), (17, 11, 6, 576), (17, 11, 7, 576), (17, 11, 8, 576), (17, 11, 9, 576),
   (17, 11, 10, 436)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c7_pass :
    ∀ e ∈ certRowsW_17_7_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 456), (17, 12, 1, 456), (17, 12, 2, 456), (17, 12, 3, 456), (17, 12, 4, 456),
   (17, 12, 5, 456), (17, 12, 6, 456), (17, 12, 7, 456), (17, 12, 8, 456), (17, 12, 9, 456),
   (17, 12, 10, 456), (17, 12, 11, 320)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c8_pass :
    ∀ e ∈ certRowsW_17_7_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 333), (17, 13, 1, 333), (17, 13, 2, 333), (17, 13, 3, 333), (17, 13, 4, 333),
   (17, 13, 5, 333), (17, 13, 6, 333), (17, 13, 7, 333), (17, 13, 8, 333), (17, 13, 9, 333),
   (17, 13, 10, 333), (17, 13, 11, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c9_pass :
    ∀ e ∈ certRowsW_17_7_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 200)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c10_pass :
    ∀ e ∈ certRowsW_17_7_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 215), (17, 14, 1, 215), (17, 14, 2, 215), (17, 14, 3, 215), (17, 14, 4, 215),
   (17, 14, 5, 215), (17, 14, 6, 215), (17, 14, 7, 215), (17, 14, 8, 215), (17, 14, 9, 215),
   (17, 14, 10, 215), (17, 14, 11, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c11_pass :
    ∀ e ∈ certRowsW_17_7_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 168), (17, 14, 13, 77)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c12_pass :
    ∀ e ∈ certRowsW_17_7_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_7_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 7, 74), (17, 15, 9, 64), (17, 15, 10, 57), (17, 15, 13, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_7_2_c13_pass :
    ∀ e ∈ certRowsW_17_7_2_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_2_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_17_57_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1074), (17, 5, 1, 1074), (17, 5, 2, 1074), (17, 5, 3, 1074)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c0_pass :
    ∀ e ∈ certRowsW_17_57_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c0 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1036), (17, 6, 1, 1036), (17, 6, 2, 1036), (17, 6, 3, 1036), (17, 6, 4, 1036),
   (17, 6, 5, 818)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c1_pass :
    ∀ e ∈ certRowsW_17_57_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c1 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 975), (17, 7, 1, 975), (17, 7, 2, 975), (17, 7, 3, 975), (17, 7, 4, 975),
   (17, 7, 5, 975), (17, 7, 6, 780)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c2_pass :
    ∀ e ∈ certRowsW_17_57_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c2 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 894), (17, 8, 1, 894), (17, 8, 2, 894), (17, 8, 3, 894), (17, 8, 4, 894),
   (17, 8, 5, 894), (17, 8, 6, 894), (17, 8, 7, 719)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c3_pass :
    ∀ e ∈ certRowsW_17_57_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c3 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 798), (17, 9, 1, 798), (17, 9, 2, 798), (17, 9, 3, 798), (17, 9, 4, 798),
   (17, 9, 5, 798), (17, 9, 6, 798), (17, 9, 7, 798), (17, 9, 8, 638)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c4_pass :
    ∀ e ∈ certRowsW_17_57_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c4 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 691), (17, 10, 1, 691), (17, 10, 2, 691), (17, 10, 3, 691), (17, 10, 4, 691),
   (17, 10, 5, 691), (17, 10, 6, 691), (17, 10, 7, 691), (17, 10, 8, 691), (17, 10, 9, 542)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c5_pass :
    ∀ e ∈ certRowsW_17_57_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c5 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 575), (17, 11, 1, 575), (17, 11, 2, 575), (17, 11, 3, 575), (17, 11, 4, 575),
   (17, 11, 5, 575), (17, 11, 6, 575), (17, 11, 7, 575), (17, 11, 8, 575), (17, 11, 9, 575),
   (17, 11, 10, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c6_pass :
    ∀ e ∈ certRowsW_17_57_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c6 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 454), (17, 12, 1, 454), (17, 12, 2, 454), (17, 12, 3, 454), (17, 12, 4, 454),
   (17, 12, 5, 454), (17, 12, 6, 454), (17, 12, 7, 454), (17, 12, 8, 454), (17, 12, 9, 454),
   (17, 12, 10, 454), (17, 12, 11, 319)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c7_pass :
    ∀ e ∈ certRowsW_17_57_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c7 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 332), (17, 13, 1, 332), (17, 13, 2, 332), (17, 13, 3, 332), (17, 13, 4, 332),
   (17, 13, 5, 332), (17, 13, 6, 332), (17, 13, 7, 332), (17, 13, 8, 332), (17, 13, 9, 332),
   (17, 13, 10, 332), (17, 13, 11, 332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c8_pass :
    ∀ e ∈ certRowsW_17_57_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c8 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 198)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c9_pass :
    ∀ e ∈ certRowsW_17_57_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c9 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 214), (17, 14, 1, 214), (17, 14, 2, 214), (17, 14, 3, 214), (17, 14, 4, 214),
   (17, 14, 5, 214), (17, 14, 6, 214), (17, 14, 7, 214), (17, 14, 8, 214), (17, 14, 9, 214),
   (17, 14, 10, 214), (17, 14, 11, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c10_pass :
    ∀ e ∈ certRowsW_17_57_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c10 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 167), (17, 14, 13, 76)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c11_pass :
    ∀ e ∈ certRowsW_17_57_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c11 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_57_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 7, 73), (17, 15, 8, 69), (17, 15, 9, 63), (17, 15, 10, 56), (17, 15, 11, 46),
   (17, 15, 12, 31), (17, 15, 13, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_57_16_c12_pass :
    ∀ e ∈ certRowsW_17_57_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_57_16_c12 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1094), (17, 4, 1, 1094), (17, 4, 2, 1094)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c0_pass :
    ∀ e ∈ certRowsW_17_59_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c0 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1072), (17, 5, 1, 1072), (17, 5, 2, 1072), (17, 5, 3, 1072), (17, 5, 4, 838)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c1_pass :
    ∀ e ∈ certRowsW_17_59_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c1 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1033), (17, 6, 1, 1033), (17, 6, 2, 1033), (17, 6, 3, 1033), (17, 6, 4, 1033),
   (17, 6, 5, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c2_pass :
    ∀ e ∈ certRowsW_17_59_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c2 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 971), (17, 7, 1, 971), (17, 7, 2, 971), (17, 7, 3, 971), (17, 7, 4, 971),
   (17, 7, 5, 971), (17, 7, 6, 777)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c3_pass :
    ∀ e ∈ certRowsW_17_59_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c3 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 891), (17, 8, 1, 891), (17, 8, 2, 891), (17, 8, 3, 891), (17, 8, 4, 891),
   (17, 8, 5, 891), (17, 8, 6, 891), (17, 8, 7, 715)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c4_pass :
    ∀ e ∈ certRowsW_17_59_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c4 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 795), (17, 9, 1, 795), (17, 9, 2, 795), (17, 9, 3, 795), (17, 9, 4, 795),
   (17, 9, 5, 795), (17, 9, 6, 795), (17, 9, 7, 795), (17, 9, 8, 635)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c5_pass :
    ∀ e ∈ certRowsW_17_59_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c5 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 688), (17, 10, 1, 688), (17, 10, 2, 688), (17, 10, 3, 688), (17, 10, 4, 688),
   (17, 10, 5, 688), (17, 10, 6, 688), (17, 10, 7, 688), (17, 10, 8, 688), (17, 10, 9, 539)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c6_pass :
    ∀ e ∈ certRowsW_17_59_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c6 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 573), (17, 11, 1, 573), (17, 11, 2, 573), (17, 11, 3, 573), (17, 11, 4, 573),
   (17, 11, 5, 573), (17, 11, 6, 573), (17, 11, 7, 573), (17, 11, 8, 573), (17, 11, 9, 573),
   (17, 11, 10, 432)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c7_pass :
    ∀ e ∈ certRowsW_17_59_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c7 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 452), (17, 12, 1, 452), (17, 12, 2, 452), (17, 12, 3, 452), (17, 12, 4, 452),
   (17, 12, 5, 452), (17, 12, 6, 452), (17, 12, 7, 452), (17, 12, 8, 452), (17, 12, 9, 452),
   (17, 12, 10, 452), (17, 12, 11, 317)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c8_pass :
    ∀ e ∈ certRowsW_17_59_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c8 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 330), (17, 13, 1, 330), (17, 13, 2, 330), (17, 13, 3, 330), (17, 13, 4, 330),
   (17, 13, 5, 330), (17, 13, 6, 330), (17, 13, 7, 330), (17, 13, 8, 330), (17, 13, 9, 330),
   (17, 13, 10, 330), (17, 13, 11, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c9_pass :
    ∀ e ∈ certRowsW_17_59_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c9 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 196)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c10_pass :
    ∀ e ∈ certRowsW_17_59_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c10 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 212), (17, 14, 1, 212), (17, 14, 2, 212), (17, 14, 3, 212), (17, 14, 4, 212),
   (17, 14, 5, 212), (17, 14, 6, 212), (17, 14, 7, 212), (17, 14, 8, 212), (17, 14, 9, 212),
   (17, 14, 10, 212), (17, 14, 11, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c11_pass :
    ∀ e ∈ certRowsW_17_59_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c11 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 166), (17, 14, 13, 74)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c12_pass :
    ∀ e ∈ certRowsW_17_59_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c12 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_59_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 7, 72), (17, 15, 8, 68), (17, 15, 9, 62), (17, 15, 10, 55), (17, 15, 11, 45),
   (17, 15, 12, 30), (17, 15, 13, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_59_16_c13_pass :
    ∀ e ∈ certRowsW_17_59_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_59_16_c13 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1069), (17, 5, 1, 1069), (17, 5, 2, 1069), (17, 5, 3, 1069)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c0_pass :
    ∀ e ∈ certRowsW_17_61_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c0 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1030), (17, 6, 1, 1030), (17, 6, 2, 1030), (17, 6, 3, 1030), (17, 6, 4, 1030),
   (17, 6, 5, 813)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c1_pass :
    ∀ e ∈ certRowsW_17_61_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c1 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 968), (17, 7, 1, 968), (17, 7, 2, 968), (17, 7, 3, 968), (17, 7, 4, 968),
   (17, 7, 5, 968), (17, 7, 6, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c2_pass :
    ∀ e ∈ certRowsW_17_61_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c2 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 888), (17, 8, 1, 888), (17, 8, 2, 888), (17, 8, 3, 888), (17, 8, 4, 888),
   (17, 8, 5, 888), (17, 8, 6, 888), (17, 8, 7, 712)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c3_pass :
    ∀ e ∈ certRowsW_17_61_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c3 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 792), (17, 9, 1, 792), (17, 9, 2, 792), (17, 9, 3, 792), (17, 9, 4, 792),
   (17, 9, 5, 792), (17, 9, 6, 792), (17, 9, 7, 792), (17, 9, 8, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c4_pass :
    ∀ e ∈ certRowsW_17_61_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c4 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 685), (17, 10, 1, 685), (17, 10, 2, 685), (17, 10, 3, 685), (17, 10, 4, 685),
   (17, 10, 5, 685), (17, 10, 6, 685), (17, 10, 7, 685), (17, 10, 8, 685), (17, 10, 9, 536)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c5_pass :
    ∀ e ∈ certRowsW_17_61_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c5 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 570), (17, 11, 1, 570), (17, 11, 2, 570), (17, 11, 3, 570), (17, 11, 4, 570),
   (17, 11, 5, 570), (17, 11, 6, 570), (17, 11, 7, 570), (17, 11, 8, 570), (17, 11, 9, 570),
   (17, 11, 10, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c6_pass :
    ∀ e ∈ certRowsW_17_61_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c6 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 450), (17, 12, 1, 450), (17, 12, 2, 450), (17, 12, 3, 450), (17, 12, 4, 450),
   (17, 12, 5, 450), (17, 12, 6, 450), (17, 12, 7, 450), (17, 12, 8, 450), (17, 12, 9, 450),
   (17, 12, 10, 450), (17, 12, 11, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c7_pass :
    ∀ e ∈ certRowsW_17_61_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c7 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 329), (17, 13, 1, 329), (17, 13, 2, 329), (17, 13, 3, 329), (17, 13, 4, 329),
   (17, 13, 5, 329), (17, 13, 6, 329), (17, 13, 7, 329), (17, 13, 8, 329), (17, 13, 9, 329),
   (17, 13, 10, 329), (17, 13, 11, 329)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c8_pass :
    ∀ e ∈ certRowsW_17_61_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c8 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 194)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c9_pass :
    ∀ e ∈ certRowsW_17_61_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c9 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 211), (17, 14, 1, 211), (17, 14, 2, 211), (17, 14, 3, 211), (17, 14, 4, 211),
   (17, 14, 5, 211), (17, 14, 6, 211), (17, 14, 7, 211), (17, 14, 8, 211), (17, 14, 9, 211),
   (17, 14, 10, 211), (17, 14, 11, 211)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c10_pass :
    ∀ e ∈ certRowsW_17_61_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c10 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 164), (17, 14, 13, 73)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c11_pass :
    ∀ e ∈ certRowsW_17_61_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c11 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_61_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 6, 75), (17, 15, 7, 71), (17, 15, 8, 67), (17, 15, 9, 61), (17, 15, 10, 54),
   (17, 15, 11, 44), (17, 15, 12, 28), (17, 15, 13, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_61_16_c12_pass :
    ∀ e ∈ certRowsW_17_61_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_61_16_c12 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1067), (17, 5, 1, 1067), (17, 5, 2, 1067), (17, 5, 3, 1067)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c0_pass :
    ∀ e ∈ certRowsW_17_65_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c0 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1024), (17, 6, 1, 1024), (17, 6, 2, 1024), (17, 6, 3, 1024), (17, 6, 4, 1024),
   (17, 6, 5, 811)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c1_pass :
    ∀ e ∈ certRowsW_17_65_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c1 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 962), (17, 7, 1, 962), (17, 7, 2, 962), (17, 7, 3, 962), (17, 7, 4, 962),
   (17, 7, 5, 962), (17, 7, 6, 768)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c2_pass :
    ∀ e ∈ certRowsW_17_65_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c2 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 882), (17, 8, 1, 882), (17, 8, 2, 882), (17, 8, 3, 882), (17, 8, 4, 882),
   (17, 8, 5, 882), (17, 8, 6, 882), (17, 8, 7, 706)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c3_pass :
    ∀ e ∈ certRowsW_17_65_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c3 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 787), (17, 9, 1, 787), (17, 9, 2, 787), (17, 9, 3, 787), (17, 9, 4, 787),
   (17, 9, 5, 787), (17, 9, 6, 787), (17, 9, 7, 787), (17, 9, 8, 626)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c4_pass :
    ∀ e ∈ certRowsW_17_65_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c4 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 680), (17, 10, 1, 680), (17, 10, 2, 680), (17, 10, 3, 680), (17, 10, 4, 680),
   (17, 10, 5, 680), (17, 10, 6, 680), (17, 10, 7, 680), (17, 10, 8, 680), (17, 10, 9, 531)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c5_pass :
    ∀ e ∈ certRowsW_17_65_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c5 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 566), (17, 11, 1, 566), (17, 11, 2, 566), (17, 11, 3, 566), (17, 11, 4, 566),
   (17, 11, 5, 566), (17, 11, 6, 566), (17, 11, 7, 566), (17, 11, 8, 566), (17, 11, 9, 566),
   (17, 11, 10, 424)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c6_pass :
    ∀ e ∈ certRowsW_17_65_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c6 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 446), (17, 12, 1, 446), (17, 12, 2, 446), (17, 12, 3, 446), (17, 12, 4, 446),
   (17, 12, 5, 446), (17, 12, 6, 446), (17, 12, 7, 446), (17, 12, 8, 446), (17, 12, 9, 446),
   (17, 12, 10, 446), (17, 12, 11, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c7_pass :
    ∀ e ∈ certRowsW_17_65_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c7 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 325), (17, 13, 1, 325), (17, 13, 2, 325), (17, 13, 3, 325), (17, 13, 4, 325),
   (17, 13, 5, 325), (17, 13, 6, 325), (17, 13, 7, 325), (17, 13, 8, 325), (17, 13, 9, 325),
   (17, 13, 10, 325), (17, 13, 11, 325)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c8_pass :
    ∀ e ∈ certRowsW_17_65_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c8 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 190)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c9_pass :
    ∀ e ∈ certRowsW_17_65_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c9 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 209), (17, 14, 1, 209), (17, 14, 2, 209), (17, 14, 3, 209), (17, 14, 4, 209),
   (17, 14, 5, 209), (17, 14, 6, 209), (17, 14, 7, 209), (17, 14, 8, 209), (17, 14, 9, 209),
   (17, 14, 10, 209), (17, 14, 11, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c10_pass :
    ∀ e ∈ certRowsW_17_65_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c10 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 161), (17, 14, 13, 69)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c11_pass :
    ∀ e ∈ certRowsW_17_65_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c11 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_65_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 6, 73), (17, 15, 8, 65), (17, 15, 10, 52), (17, 15, 11, 42), (17, 15, 12, 26),
   (17, 15, 13, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_65_16_c12_pass :
    ∀ e ∈ certRowsW_17_65_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_65_16_c12 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1066), (17, 5, 1, 1066), (17, 5, 2, 1066), (17, 5, 3, 1066)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c0_pass :
    ∀ e ∈ certRowsW_17_67_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c0 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1021), (17, 6, 1, 1021), (17, 6, 2, 1021), (17, 6, 3, 1021), (17, 6, 4, 1021),
   (17, 6, 5, 810)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c1_pass :
    ∀ e ∈ certRowsW_17_67_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c1 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 959), (17, 7, 1, 959), (17, 7, 2, 959), (17, 7, 3, 959), (17, 7, 4, 959),
   (17, 7, 5, 959), (17, 7, 6, 765)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c2_pass :
    ∀ e ∈ certRowsW_17_67_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c2 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 879), (17, 8, 1, 879), (17, 8, 2, 879), (17, 8, 3, 879), (17, 8, 4, 879),
   (17, 8, 5, 879), (17, 8, 6, 879), (17, 8, 7, 703)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c3_pass :
    ∀ e ∈ certRowsW_17_67_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c3 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 784), (17, 9, 1, 784), (17, 9, 2, 784), (17, 9, 3, 784), (17, 9, 4, 784),
   (17, 9, 5, 784), (17, 9, 6, 784), (17, 9, 7, 784), (17, 9, 8, 623)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c4_pass :
    ∀ e ∈ certRowsW_17_67_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c4 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 678), (17, 10, 1, 678), (17, 10, 2, 678), (17, 10, 3, 678), (17, 10, 4, 678),
   (17, 10, 5, 678), (17, 10, 6, 678), (17, 10, 7, 678), (17, 10, 8, 678), (17, 10, 9, 528)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c5_pass :
    ∀ e ∈ certRowsW_17_67_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c5 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 564), (17, 11, 1, 564), (17, 11, 2, 564), (17, 11, 3, 564), (17, 11, 4, 564),
   (17, 11, 5, 564), (17, 11, 6, 564), (17, 11, 7, 564), (17, 11, 8, 564), (17, 11, 9, 564),
   (17, 11, 10, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c6_pass :
    ∀ e ∈ certRowsW_17_67_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c6 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 444), (17, 12, 1, 444), (17, 12, 2, 444), (17, 12, 3, 444), (17, 12, 4, 444),
   (17, 12, 5, 444), (17, 12, 6, 444), (17, 12, 7, 444), (17, 12, 8, 444), (17, 12, 9, 444),
   (17, 12, 10, 444), (17, 12, 11, 308)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c7_pass :
    ∀ e ∈ certRowsW_17_67_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c7 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 324), (17, 13, 1, 324), (17, 13, 2, 324), (17, 13, 3, 324), (17, 13, 4, 324),
   (17, 13, 5, 324), (17, 13, 6, 324), (17, 13, 7, 324), (17, 13, 8, 324), (17, 13, 9, 324),
   (17, 13, 10, 324), (17, 13, 11, 324)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c8_pass :
    ∀ e ∈ certRowsW_17_67_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c8 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 188)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c9_pass :
    ∀ e ∈ certRowsW_17_67_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c9 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 208), (17, 14, 1, 208), (17, 14, 2, 208), (17, 14, 3, 208), (17, 14, 4, 208),
   (17, 14, 5, 208), (17, 14, 6, 208), (17, 14, 7, 208), (17, 14, 8, 208), (17, 14, 9, 208),
   (17, 14, 10, 208), (17, 14, 11, 208)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c10_pass :
    ∀ e ∈ certRowsW_17_67_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c10 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 160), (17, 14, 13, 68)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c11_pass :
    ∀ e ∈ certRowsW_17_67_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c11 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_67_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 4, 75), (17, 15, 5, 75), (17, 15, 6, 72), (17, 15, 7, 69), (17, 15, 8, 64),
   (17, 15, 9, 59), (17, 15, 10, 51), (17, 15, 11, 41), (17, 15, 12, 25), (17, 15, 13, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_67_16_c12_pass :
    ∀ e ∈ certRowsW_17_67_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_67_16_c12 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_17_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 943), (17, 7, 1, 943), (17, 7, 2, 943), (17, 7, 3, 943), (17, 7, 4, 943),
   (17, 7, 5, 943)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c0_pass :
    ∀ e ∈ certRowsW_17_5_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 863), (17, 8, 1, 863), (17, 8, 2, 863), (17, 8, 3, 863), (17, 8, 4, 863),
   (17, 8, 5, 863), (17, 8, 6, 863), (17, 8, 7, 687)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c1_pass :
    ∀ e ∈ certRowsW_17_5_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 770), (17, 9, 1, 770), (17, 9, 2, 770), (17, 9, 3, 770), (17, 9, 4, 770),
   (17, 9, 5, 770), (17, 9, 6, 770), (17, 9, 7, 770), (17, 9, 8, 607)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c2_pass :
    ∀ e ∈ certRowsW_17_5_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 665), (17, 10, 1, 665), (17, 10, 2, 665), (17, 10, 3, 665), (17, 10, 4, 665),
   (17, 10, 5, 665), (17, 10, 6, 665), (17, 10, 7, 665), (17, 10, 8, 665), (17, 10, 9, 514)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c3_pass :
    ∀ e ∈ certRowsW_17_5_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 552), (17, 11, 1, 552), (17, 11, 2, 552), (17, 11, 3, 552), (17, 11, 4, 552),
   (17, 11, 5, 552), (17, 11, 6, 552), (17, 11, 7, 552), (17, 11, 8, 552), (17, 11, 9, 552),
   (17, 11, 10, 409)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c4_pass :
    ∀ e ∈ certRowsW_17_5_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 434), (17, 12, 1, 434), (17, 12, 2, 434), (17, 12, 3, 434), (17, 12, 4, 434),
   (17, 12, 5, 434), (17, 12, 6, 434), (17, 12, 7, 434), (17, 12, 8, 434), (17, 12, 9, 434),
   (17, 12, 10, 434), (17, 12, 11, 296)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c5_pass :
    ∀ e ∈ certRowsW_17_5_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 316), (17, 13, 1, 316), (17, 13, 2, 316), (17, 13, 3, 316), (17, 13, 4, 316),
   (17, 13, 5, 316), (17, 13, 6, 316), (17, 13, 7, 316), (17, 13, 8, 316), (17, 13, 9, 316),
   (17, 13, 10, 316), (17, 13, 11, 316)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c6_pass :
    ∀ e ∈ certRowsW_17_5_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 178)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c7_pass :
    ∀ e ∈ certRowsW_17_5_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 201), (17, 14, 1, 201), (17, 14, 2, 201), (17, 14, 3, 201), (17, 14, 4, 201),
   (17, 14, 5, 201), (17, 14, 6, 201), (17, 14, 7, 201), (17, 14, 8, 201), (17, 14, 9, 201),
   (17, 14, 10, 201), (17, 14, 11, 201)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c8_pass :
    ∀ e ∈ certRowsW_17_5_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 153), (17, 14, 13, 60)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c9_pass :
    ∀ e ∈ certRowsW_17_5_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 3, 75), (17, 15, 4, 73), (17, 15, 5, 71), (17, 15, 6, 68), (17, 15, 7, 64),
   (17, 15, 8, 60), (17, 15, 9, 54), (17, 15, 10, 46), (17, 15, 11, 36), (17, 15, 12, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_5_1_c10_pass :
    ∀ e ∈ certRowsW_17_5_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 855), (17, 8, 1, 855), (17, 8, 2, 855), (17, 8, 3, 855), (17, 8, 4, 855),
   (17, 8, 5, 855), (17, 8, 6, 855)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c0_pass :
    ∀ e ∈ certRowsW_17_11_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 762), (17, 9, 1, 762), (17, 9, 2, 762), (17, 9, 3, 762), (17, 9, 4, 762),
   (17, 9, 5, 762), (17, 9, 6, 762), (17, 9, 7, 762), (17, 9, 8, 599)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c1_pass :
    ∀ e ∈ certRowsW_17_11_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 658), (17, 10, 1, 658), (17, 10, 2, 658), (17, 10, 3, 658), (17, 10, 4, 658),
   (17, 10, 5, 658), (17, 10, 6, 658), (17, 10, 7, 658), (17, 10, 8, 658), (17, 10, 9, 506)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c2_pass :
    ∀ e ∈ certRowsW_17_11_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 546), (17, 11, 1, 546), (17, 11, 2, 546), (17, 11, 3, 546), (17, 11, 4, 546),
   (17, 11, 5, 546), (17, 11, 6, 546), (17, 11, 7, 546), (17, 11, 8, 546), (17, 11, 9, 546),
   (17, 11, 10, 402)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c3_pass :
    ∀ e ∈ certRowsW_17_11_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 429), (17, 12, 1, 429), (17, 12, 2, 429), (17, 12, 3, 429), (17, 12, 4, 429),
   (17, 12, 5, 429), (17, 12, 6, 429), (17, 12, 7, 429), (17, 12, 8, 429), (17, 12, 9, 429),
   (17, 12, 10, 429), (17, 12, 11, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c4_pass :
    ∀ e ∈ certRowsW_17_11_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 311), (17, 13, 1, 311), (17, 13, 2, 311), (17, 13, 3, 311), (17, 13, 4, 311),
   (17, 13, 5, 311), (17, 13, 6, 311), (17, 13, 7, 311), (17, 13, 8, 311), (17, 13, 9, 311),
   (17, 13, 10, 311), (17, 13, 11, 311)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c5_pass :
    ∀ e ∈ certRowsW_17_11_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c6_pass :
    ∀ e ∈ certRowsW_17_11_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 198), (17, 14, 1, 198), (17, 14, 2, 198), (17, 14, 3, 198), (17, 14, 4, 198),
   (17, 14, 5, 198), (17, 14, 6, 198), (17, 14, 7, 198), (17, 14, 8, 198), (17, 14, 9, 198),
   (17, 14, 10, 198), (17, 14, 11, 198)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c7_pass :
    ∀ e ∈ certRowsW_17_11_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 150), (17, 14, 13, 55)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c8_pass :
    ∀ e ∈ certRowsW_17_11_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 73), (17, 15, 4, 71), (17, 15, 5, 68),
   (17, 15, 6, 65), (17, 15, 7, 62), (17, 15, 8, 57), (17, 15, 9, 52), (17, 15, 10, 44),
   (17, 15, 11, 33), (17, 15, 12, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_11_2_c9_pass :
    ∀ e ∈ certRowsW_17_11_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_9_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c0_pass :
    ∀ e ∈ certRowsW_17_9_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 1043), (17, 2, 1, 662)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c1_pass :
    ∀ e ∈ certRowsW_17_9_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 1090), (17, 3, 1, 1090), (17, 3, 2, 787)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c2_pass :
    ∀ e ∈ certRowsW_17_9_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 1093), (17, 4, 1, 1093), (17, 4, 2, 1093), (17, 4, 3, 834)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c3_pass :
    ∀ e ∈ certRowsW_17_9_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 1065), (17, 5, 1, 1065), (17, 5, 2, 1065), (17, 5, 3, 1065), (17, 5, 4, 837)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c4_pass :
    ∀ e ∈ certRowsW_17_9_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 1011), (17, 6, 1, 1011), (17, 6, 2, 1011), (17, 6, 3, 1011), (17, 6, 4, 1011),
   (17, 6, 5, 809)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c5_pass :
    ∀ e ∈ certRowsW_17_9_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 939), (17, 7, 1, 939), (17, 7, 2, 939), (17, 7, 3, 939), (17, 7, 4, 939),
   (17, 7, 5, 939), (17, 7, 6, 755)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c6_pass :
    ∀ e ∈ certRowsW_17_9_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 851), (17, 8, 1, 851), (17, 8, 2, 851), (17, 8, 3, 851), (17, 8, 4, 851),
   (17, 8, 5, 851), (17, 8, 6, 851), (17, 8, 7, 683)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c7_pass :
    ∀ e ∈ certRowsW_17_9_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 752), (17, 9, 1, 752), (17, 9, 2, 752), (17, 9, 3, 752), (17, 9, 4, 752),
   (17, 9, 5, 752), (17, 9, 6, 752), (17, 9, 7, 752), (17, 9, 8, 595)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c8_pass :
    ∀ e ∈ certRowsW_17_9_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 644), (17, 10, 1, 644), (17, 10, 2, 644), (17, 10, 3, 644), (17, 10, 4, 644),
   (17, 10, 5, 644), (17, 10, 6, 644), (17, 10, 7, 644), (17, 10, 8, 644), (17, 10, 9, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c9_pass :
    ∀ e ∈ certRowsW_17_9_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c9 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 530), (17, 11, 1, 530), (17, 11, 2, 530), (17, 11, 3, 530), (17, 11, 4, 530),
   (17, 11, 5, 530), (17, 11, 6, 530), (17, 11, 7, 530), (17, 11, 8, 530), (17, 11, 9, 530),
   (17, 11, 10, 388)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c10_pass :
    ∀ e ∈ certRowsW_17_9_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c10 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 414), (17, 12, 1, 414), (17, 12, 2, 414), (17, 12, 3, 414), (17, 12, 4, 414),
   (17, 12, 5, 414), (17, 12, 6, 414), (17, 12, 7, 414), (17, 12, 8, 414), (17, 12, 9, 414),
   (17, 12, 10, 414), (17, 12, 11, 274)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c11_pass :
    ∀ e ∈ certRowsW_17_9_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c11 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 298), (17, 13, 1, 298), (17, 13, 2, 298), (17, 13, 3, 298), (17, 13, 4, 298),
   (17, 13, 5, 298), (17, 13, 6, 298), (17, 13, 7, 298), (17, 13, 8, 298), (17, 13, 9, 298),
   (17, 13, 10, 298), (17, 13, 11, 298)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c12_pass :
    ∀ e ∈ certRowsW_17_9_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c12 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 158)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c13_pass :
    ∀ e ∈ certRowsW_17_9_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c13 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 187), (17, 14, 1, 187), (17, 14, 2, 187), (17, 14, 3, 187), (17, 14, 4, 187),
   (17, 14, 5, 187), (17, 14, 6, 187), (17, 14, 7, 187), (17, 14, 8, 187), (17, 14, 9, 187),
   (17, 14, 10, 187), (17, 14, 11, 187)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c14_pass :
    ∀ e ∈ certRowsW_17_9_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c14 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 138), (17, 14, 13, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c15_pass :
    ∀ e ∈ certRowsW_17_9_1_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c15 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 72), (17, 15, 1, 70), (17, 15, 2, 69), (17, 15, 3, 67), (17, 15, 4, 65),
   (17, 15, 5, 62), (17, 15, 6, 59), (17, 15, 7, 55), (17, 15, 8, 50), (17, 15, 9, 44),
   (17, 15, 10, 36), (17, 15, 11, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c16_pass :
    ∀ e ∈ certRowsW_17_9_1_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c16 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 12, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_17_9_1_c17_pass :
    ∀ e ∈ certRowsW_17_9_1_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c17 (by decide +kernel)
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
  ((25 : ℚ) / 16, certRowsW_17_25_16_c15),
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
  ((27 : ℚ) / 16, certRowsW_17_27_16_c0)
]

theorem certTableW_17_g0_pass :
    ∀ p ∈ certTableW_17_g0, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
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
  · exact certRowsW_17_25_16_c15_pass e he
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

def certTableW_17_g1 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((27 : ℚ) / 16, certRowsW_17_27_16_c1),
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
  ((29 : ℚ) / 16, certRowsW_17_29_16_c2)
]

theorem certTableW_17_g1_pass :
    ∀ p ∈ certTableW_17_g1, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_27_16_c1_pass e he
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

def certTableW_17_g2 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((29 : ℚ) / 16, certRowsW_17_29_16_c3),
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
  ((15 : ℚ) / 8, certRowsW_17_15_8_c14),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c0),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c1),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c2),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c3),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c4)
]

theorem certTableW_17_g2_pass :
    ∀ p ∈ certTableW_17_g2, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_29_16_c3_pass e he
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
  · exact certRowsW_17_15_8_c14_pass e he
  · exact certRowsW_17_31_16_c0_pass e he
  · exact certRowsW_17_31_16_c1_pass e he
  · exact certRowsW_17_31_16_c2_pass e he
  · exact certRowsW_17_31_16_c3_pass e he
  · exact certRowsW_17_31_16_c4_pass e he

def certTableW_17_g3 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((31 : ℚ) / 16, certRowsW_17_31_16_c5),
  ((31 : ℚ) / 16, certRowsW_17_31_16_c6),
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
  ((33 : ℚ) / 16, certRowsW_17_33_16_c6)
]

theorem certTableW_17_g3_pass :
    ∀ p ∈ certTableW_17_g3, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_31_16_c5_pass e he
  · exact certRowsW_17_31_16_c6_pass e he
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

def certTableW_17_g4 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((33 : ℚ) / 16, certRowsW_17_33_16_c7),
  ((33 : ℚ) / 16, certRowsW_17_33_16_c8),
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
  ((17 : ℚ) / 8, certRowsW_17_17_8_c13),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c14),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c0),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c1),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c2),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c3),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c4),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c5),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c6),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c7),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c8)
]

theorem certTableW_17_g4_pass :
    ∀ p ∈ certTableW_17_g4, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_33_16_c7_pass e he
  · exact certRowsW_17_33_16_c8_pass e he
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
  · exact certRowsW_17_17_8_c13_pass e he
  · exact certRowsW_17_17_8_c14_pass e he
  · exact certRowsW_17_35_16_c0_pass e he
  · exact certRowsW_17_35_16_c1_pass e he
  · exact certRowsW_17_35_16_c2_pass e he
  · exact certRowsW_17_35_16_c3_pass e he
  · exact certRowsW_17_35_16_c4_pass e he
  · exact certRowsW_17_35_16_c5_pass e he
  · exact certRowsW_17_35_16_c6_pass e he
  · exact certRowsW_17_35_16_c7_pass e he
  · exact certRowsW_17_35_16_c8_pass e he

def certTableW_17_g5 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((35 : ℚ) / 16, certRowsW_17_35_16_c9),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c10),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c11),
  ((35 : ℚ) / 16, certRowsW_17_35_16_c12),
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
  ((9 : ℚ) / 4, certRowsW_17_9_4_c14),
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
  ((37 : ℚ) / 16, certRowsW_17_37_16_c10)
]

theorem certTableW_17_g5_pass :
    ∀ p ∈ certTableW_17_g5, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_35_16_c9_pass e he
  · exact certRowsW_17_35_16_c10_pass e he
  · exact certRowsW_17_35_16_c11_pass e he
  · exact certRowsW_17_35_16_c12_pass e he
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
  · exact certRowsW_17_9_4_c14_pass e he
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

def certTableW_17_g6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((37 : ℚ) / 16, certRowsW_17_37_16_c11),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c12),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c13),
  ((37 : ℚ) / 16, certRowsW_17_37_16_c14),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c1),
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
  ((19 : ℚ) / 8, certRowsW_17_19_8_c14),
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
  ((39 : ℚ) / 16, certRowsW_17_39_16_c11),
  ((39 : ℚ) / 16, certRowsW_17_39_16_c12)
]

theorem certTableW_17_g6_pass :
    ∀ p ∈ certTableW_17_g6, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_37_16_c11_pass e he
  · exact certRowsW_17_37_16_c12_pass e he
  · exact certRowsW_17_37_16_c13_pass e he
  · exact certRowsW_17_37_16_c14_pass e he
  · exact certRowsW_17_19_8_c0_pass e he
  · exact certRowsW_17_19_8_c1_pass e he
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
  · exact certRowsW_17_19_8_c14_pass e he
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
  · exact certRowsW_17_39_16_c11_pass e he
  · exact certRowsW_17_39_16_c12_pass e he

def certTableW_17_g7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((39 : ℚ) / 16, certRowsW_17_39_16_c13),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c2),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c3),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c4),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c5),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c6),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c7),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c8),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c9),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c10),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c11),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c12),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c13),
  ((5 : ℚ) / 2, certRowsW_17_5_2_c14),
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
  ((41 : ℚ) / 16, certRowsW_17_41_16_c13),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c0),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c1)
]

theorem certTableW_17_g7_pass :
    ∀ p ∈ certTableW_17_g7, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_39_16_c13_pass e he
  · exact certRowsW_17_5_2_c0_pass e he
  · exact certRowsW_17_5_2_c1_pass e he
  · exact certRowsW_17_5_2_c2_pass e he
  · exact certRowsW_17_5_2_c3_pass e he
  · exact certRowsW_17_5_2_c4_pass e he
  · exact certRowsW_17_5_2_c5_pass e he
  · exact certRowsW_17_5_2_c6_pass e he
  · exact certRowsW_17_5_2_c7_pass e he
  · exact certRowsW_17_5_2_c8_pass e he
  · exact certRowsW_17_5_2_c9_pass e he
  · exact certRowsW_17_5_2_c10_pass e he
  · exact certRowsW_17_5_2_c11_pass e he
  · exact certRowsW_17_5_2_c12_pass e he
  · exact certRowsW_17_5_2_c13_pass e he
  · exact certRowsW_17_5_2_c14_pass e he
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
  · exact certRowsW_17_41_16_c13_pass e he
  · exact certRowsW_17_21_8_c0_pass e he
  · exact certRowsW_17_21_8_c1_pass e he

def certTableW_17_g8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((21 : ℚ) / 8, certRowsW_17_21_8_c2),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c3),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c4),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c5),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c6),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c7),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c8),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c9),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c10),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c11),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c12),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c13),
  ((21 : ℚ) / 8, certRowsW_17_21_8_c14),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_17_43_16_c3),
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
  ((11 : ℚ) / 4, certRowsW_17_11_4_c4)
]

theorem certTableW_17_g8_pass :
    ∀ p ∈ certTableW_17_g8, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_21_8_c2_pass e he
  · exact certRowsW_17_21_8_c3_pass e he
  · exact certRowsW_17_21_8_c4_pass e he
  · exact certRowsW_17_21_8_c5_pass e he
  · exact certRowsW_17_21_8_c6_pass e he
  · exact certRowsW_17_21_8_c7_pass e he
  · exact certRowsW_17_21_8_c8_pass e he
  · exact certRowsW_17_21_8_c9_pass e he
  · exact certRowsW_17_21_8_c10_pass e he
  · exact certRowsW_17_21_8_c11_pass e he
  · exact certRowsW_17_21_8_c12_pass e he
  · exact certRowsW_17_21_8_c13_pass e he
  · exact certRowsW_17_21_8_c14_pass e he
  · exact certRowsW_17_43_16_c0_pass e he
  · exact certRowsW_17_43_16_c1_pass e he
  · exact certRowsW_17_43_16_c2_pass e he
  · exact certRowsW_17_43_16_c3_pass e he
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

def certTableW_17_g9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((11 : ℚ) / 4, certRowsW_17_11_4_c5),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c6),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c7),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c8),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c9),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c10),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c11),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c12),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c13),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c8),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c9),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c10),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c11),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c12),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c13),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c14),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c1),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c2),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c3),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c4),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c5),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c6),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c7)
]

theorem certTableW_17_g9_pass :
    ∀ p ∈ certTableW_17_g9, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_11_4_c5_pass e he
  · exact certRowsW_17_11_4_c6_pass e he
  · exact certRowsW_17_11_4_c7_pass e he
  · exact certRowsW_17_11_4_c8_pass e he
  · exact certRowsW_17_11_4_c9_pass e he
  · exact certRowsW_17_11_4_c10_pass e he
  · exact certRowsW_17_11_4_c11_pass e he
  · exact certRowsW_17_11_4_c12_pass e he
  · exact certRowsW_17_11_4_c13_pass e he
  · exact certRowsW_17_45_16_c0_pass e he
  · exact certRowsW_17_45_16_c1_pass e he
  · exact certRowsW_17_45_16_c2_pass e he
  · exact certRowsW_17_45_16_c3_pass e he
  · exact certRowsW_17_45_16_c4_pass e he
  · exact certRowsW_17_45_16_c5_pass e he
  · exact certRowsW_17_45_16_c6_pass e he
  · exact certRowsW_17_45_16_c7_pass e he
  · exact certRowsW_17_45_16_c8_pass e he
  · exact certRowsW_17_45_16_c9_pass e he
  · exact certRowsW_17_45_16_c10_pass e he
  · exact certRowsW_17_45_16_c11_pass e he
  · exact certRowsW_17_45_16_c12_pass e he
  · exact certRowsW_17_45_16_c13_pass e he
  · exact certRowsW_17_45_16_c14_pass e he
  · exact certRowsW_17_23_8_c0_pass e he
  · exact certRowsW_17_23_8_c1_pass e he
  · exact certRowsW_17_23_8_c2_pass e he
  · exact certRowsW_17_23_8_c3_pass e he
  · exact certRowsW_17_23_8_c4_pass e he
  · exact certRowsW_17_23_8_c5_pass e he
  · exact certRowsW_17_23_8_c6_pass e he
  · exact certRowsW_17_23_8_c7_pass e he

def certTableW_17_g10 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((23 : ℚ) / 8, certRowsW_17_23_8_c8),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c9),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c10),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c11),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c12),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c13),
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
  ((47 : ℚ) / 16, certRowsW_17_47_16_c13),
  ((3 : ℚ), certRowsW_17_3_1_c0),
  ((3 : ℚ), certRowsW_17_3_1_c1),
  ((3 : ℚ), certRowsW_17_3_1_c2),
  ((3 : ℚ), certRowsW_17_3_1_c3),
  ((3 : ℚ), certRowsW_17_3_1_c4),
  ((3 : ℚ), certRowsW_17_3_1_c5),
  ((3 : ℚ), certRowsW_17_3_1_c6),
  ((3 : ℚ), certRowsW_17_3_1_c7),
  ((3 : ℚ), certRowsW_17_3_1_c8),
  ((3 : ℚ), certRowsW_17_3_1_c9),
  ((3 : ℚ), certRowsW_17_3_1_c10),
  ((3 : ℚ), certRowsW_17_3_1_c11)
]

theorem certTableW_17_g10_pass :
    ∀ p ∈ certTableW_17_g10, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_23_8_c8_pass e he
  · exact certRowsW_17_23_8_c9_pass e he
  · exact certRowsW_17_23_8_c10_pass e he
  · exact certRowsW_17_23_8_c11_pass e he
  · exact certRowsW_17_23_8_c12_pass e he
  · exact certRowsW_17_23_8_c13_pass e he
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
  · exact certRowsW_17_47_16_c13_pass e he
  · exact certRowsW_17_3_1_c0_pass e he
  · exact certRowsW_17_3_1_c1_pass e he
  · exact certRowsW_17_3_1_c2_pass e he
  · exact certRowsW_17_3_1_c3_pass e he
  · exact certRowsW_17_3_1_c4_pass e he
  · exact certRowsW_17_3_1_c5_pass e he
  · exact certRowsW_17_3_1_c6_pass e he
  · exact certRowsW_17_3_1_c7_pass e he
  · exact certRowsW_17_3_1_c8_pass e he
  · exact certRowsW_17_3_1_c9_pass e he
  · exact certRowsW_17_3_1_c10_pass e he
  · exact certRowsW_17_3_1_c11_pass e he

def certTableW_17_g11 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((3 : ℚ), certRowsW_17_3_1_c12),
  ((3 : ℚ), certRowsW_17_3_1_c13),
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
  ((25 : ℚ) / 8, certRowsW_17_25_8_c10),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c11),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c12),
  ((25 : ℚ) / 8, certRowsW_17_25_8_c13),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c0),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c1)
]

theorem certTableW_17_g11_pass :
    ∀ p ∈ certTableW_17_g11, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_3_1_c12_pass e he
  · exact certRowsW_17_3_1_c13_pass e he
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
  · exact certRowsW_17_25_8_c11_pass e he
  · exact certRowsW_17_25_8_c12_pass e he
  · exact certRowsW_17_25_8_c13_pass e he
  · exact certRowsW_17_51_16_c0_pass e he
  · exact certRowsW_17_51_16_c1_pass e he

def certTableW_17_g12 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((51 : ℚ) / 16, certRowsW_17_51_16_c2),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c3),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c4),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c5),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c6),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c7),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c8),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c9),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c10),
  ((51 : ℚ) / 16, certRowsW_17_51_16_c11),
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
  ((13 : ℚ) / 4, certRowsW_17_13_4_c11),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c12),
  ((13 : ℚ) / 4, certRowsW_17_13_4_c13),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c0),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c1),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c2),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c3),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c4),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c5),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c6),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c7)
]

theorem certTableW_17_g12_pass :
    ∀ p ∈ certTableW_17_g12, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_51_16_c2_pass e he
  · exact certRowsW_17_51_16_c3_pass e he
  · exact certRowsW_17_51_16_c4_pass e he
  · exact certRowsW_17_51_16_c5_pass e he
  · exact certRowsW_17_51_16_c6_pass e he
  · exact certRowsW_17_51_16_c7_pass e he
  · exact certRowsW_17_51_16_c8_pass e he
  · exact certRowsW_17_51_16_c9_pass e he
  · exact certRowsW_17_51_16_c10_pass e he
  · exact certRowsW_17_51_16_c11_pass e he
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
  · exact certRowsW_17_13_4_c11_pass e he
  · exact certRowsW_17_13_4_c12_pass e he
  · exact certRowsW_17_13_4_c13_pass e he
  · exact certRowsW_17_53_16_c0_pass e he
  · exact certRowsW_17_53_16_c1_pass e he
  · exact certRowsW_17_53_16_c2_pass e he
  · exact certRowsW_17_53_16_c3_pass e he
  · exact certRowsW_17_53_16_c4_pass e he
  · exact certRowsW_17_53_16_c5_pass e he
  · exact certRowsW_17_53_16_c6_pass e he
  · exact certRowsW_17_53_16_c7_pass e he

def certTableW_17_g13 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((53 : ℚ) / 16, certRowsW_17_53_16_c8),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c9),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c10),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c11),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c12),
  ((53 : ℚ) / 16, certRowsW_17_53_16_c13),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c0),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c1),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c2),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c3),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c4),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c5),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c6),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c7),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c8),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c9),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c10),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c11),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c12),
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
  ((7 : ℚ) / 2, certRowsW_17_7_2_c0)
]

theorem certTableW_17_g13_pass :
    ∀ p ∈ certTableW_17_g13, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_53_16_c8_pass e he
  · exact certRowsW_17_53_16_c9_pass e he
  · exact certRowsW_17_53_16_c10_pass e he
  · exact certRowsW_17_53_16_c11_pass e he
  · exact certRowsW_17_53_16_c12_pass e he
  · exact certRowsW_17_53_16_c13_pass e he
  · exact certRowsW_17_27_8_c0_pass e he
  · exact certRowsW_17_27_8_c1_pass e he
  · exact certRowsW_17_27_8_c2_pass e he
  · exact certRowsW_17_27_8_c3_pass e he
  · exact certRowsW_17_27_8_c4_pass e he
  · exact certRowsW_17_27_8_c5_pass e he
  · exact certRowsW_17_27_8_c6_pass e he
  · exact certRowsW_17_27_8_c7_pass e he
  · exact certRowsW_17_27_8_c8_pass e he
  · exact certRowsW_17_27_8_c9_pass e he
  · exact certRowsW_17_27_8_c10_pass e he
  · exact certRowsW_17_27_8_c11_pass e he
  · exact certRowsW_17_27_8_c12_pass e he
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
  · exact certRowsW_17_7_2_c0_pass e he

def certTableW_17_g14 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((7 : ℚ) / 2, certRowsW_17_7_2_c1),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c2),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c3),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c4),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c5),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c6),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c7),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c8),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c9),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c10),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c11),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c12),
  ((7 : ℚ) / 2, certRowsW_17_7_2_c13),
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
  ((59 : ℚ) / 16, certRowsW_17_59_16_c0),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c1),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c2),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c3),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c4),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c5)
]

theorem certTableW_17_g14_pass :
    ∀ p ∈ certTableW_17_g14, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_7_2_c1_pass e he
  · exact certRowsW_17_7_2_c2_pass e he
  · exact certRowsW_17_7_2_c3_pass e he
  · exact certRowsW_17_7_2_c4_pass e he
  · exact certRowsW_17_7_2_c5_pass e he
  · exact certRowsW_17_7_2_c6_pass e he
  · exact certRowsW_17_7_2_c7_pass e he
  · exact certRowsW_17_7_2_c8_pass e he
  · exact certRowsW_17_7_2_c9_pass e he
  · exact certRowsW_17_7_2_c10_pass e he
  · exact certRowsW_17_7_2_c11_pass e he
  · exact certRowsW_17_7_2_c12_pass e he
  · exact certRowsW_17_7_2_c13_pass e he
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
  · exact certRowsW_17_59_16_c0_pass e he
  · exact certRowsW_17_59_16_c1_pass e he
  · exact certRowsW_17_59_16_c2_pass e he
  · exact certRowsW_17_59_16_c3_pass e he
  · exact certRowsW_17_59_16_c4_pass e he
  · exact certRowsW_17_59_16_c5_pass e he

def certTableW_17_g15 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((59 : ℚ) / 16, certRowsW_17_59_16_c6),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c7),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c8),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c9),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c10),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c11),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c12),
  ((59 : ℚ) / 16, certRowsW_17_59_16_c13),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c0),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c1),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c2),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c3),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c4),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c5),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c6),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c7),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c8),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c9),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c10),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c11),
  ((61 : ℚ) / 16, certRowsW_17_61_16_c12),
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
  ((65 : ℚ) / 16, certRowsW_17_65_16_c10)
]

theorem certTableW_17_g15_pass :
    ∀ p ∈ certTableW_17_g15, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_59_16_c6_pass e he
  · exact certRowsW_17_59_16_c7_pass e he
  · exact certRowsW_17_59_16_c8_pass e he
  · exact certRowsW_17_59_16_c9_pass e he
  · exact certRowsW_17_59_16_c10_pass e he
  · exact certRowsW_17_59_16_c11_pass e he
  · exact certRowsW_17_59_16_c12_pass e he
  · exact certRowsW_17_59_16_c13_pass e he
  · exact certRowsW_17_61_16_c0_pass e he
  · exact certRowsW_17_61_16_c1_pass e he
  · exact certRowsW_17_61_16_c2_pass e he
  · exact certRowsW_17_61_16_c3_pass e he
  · exact certRowsW_17_61_16_c4_pass e he
  · exact certRowsW_17_61_16_c5_pass e he
  · exact certRowsW_17_61_16_c6_pass e he
  · exact certRowsW_17_61_16_c7_pass e he
  · exact certRowsW_17_61_16_c8_pass e he
  · exact certRowsW_17_61_16_c9_pass e he
  · exact certRowsW_17_61_16_c10_pass e he
  · exact certRowsW_17_61_16_c11_pass e he
  · exact certRowsW_17_61_16_c12_pass e he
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

def certTableW_17_g16 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((65 : ℚ) / 16, certRowsW_17_65_16_c11),
  ((65 : ℚ) / 16, certRowsW_17_65_16_c12),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c0),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c1),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c2),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c3),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c4),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c5),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c6),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c7),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c8),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c9),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c10),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c11),
  ((67 : ℚ) / 16, certRowsW_17_67_16_c12),
  ((5 : ℚ), certRowsW_17_5_1_c0),
  ((5 : ℚ), certRowsW_17_5_1_c1),
  ((5 : ℚ), certRowsW_17_5_1_c2),
  ((5 : ℚ), certRowsW_17_5_1_c3),
  ((5 : ℚ), certRowsW_17_5_1_c4),
  ((5 : ℚ), certRowsW_17_5_1_c5),
  ((5 : ℚ), certRowsW_17_5_1_c6),
  ((5 : ℚ), certRowsW_17_5_1_c7),
  ((5 : ℚ), certRowsW_17_5_1_c8),
  ((5 : ℚ), certRowsW_17_5_1_c9),
  ((5 : ℚ), certRowsW_17_5_1_c10),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c1),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c2),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c3),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c4),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c5)
]

theorem certTableW_17_g16_pass :
    ∀ p ∈ certTableW_17_g16, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_65_16_c11_pass e he
  · exact certRowsW_17_65_16_c12_pass e he
  · exact certRowsW_17_67_16_c0_pass e he
  · exact certRowsW_17_67_16_c1_pass e he
  · exact certRowsW_17_67_16_c2_pass e he
  · exact certRowsW_17_67_16_c3_pass e he
  · exact certRowsW_17_67_16_c4_pass e he
  · exact certRowsW_17_67_16_c5_pass e he
  · exact certRowsW_17_67_16_c6_pass e he
  · exact certRowsW_17_67_16_c7_pass e he
  · exact certRowsW_17_67_16_c8_pass e he
  · exact certRowsW_17_67_16_c9_pass e he
  · exact certRowsW_17_67_16_c10_pass e he
  · exact certRowsW_17_67_16_c11_pass e he
  · exact certRowsW_17_67_16_c12_pass e he
  · exact certRowsW_17_5_1_c0_pass e he
  · exact certRowsW_17_5_1_c1_pass e he
  · exact certRowsW_17_5_1_c2_pass e he
  · exact certRowsW_17_5_1_c3_pass e he
  · exact certRowsW_17_5_1_c4_pass e he
  · exact certRowsW_17_5_1_c5_pass e he
  · exact certRowsW_17_5_1_c6_pass e he
  · exact certRowsW_17_5_1_c7_pass e he
  · exact certRowsW_17_5_1_c8_pass e he
  · exact certRowsW_17_5_1_c9_pass e he
  · exact certRowsW_17_5_1_c10_pass e he
  · exact certRowsW_17_11_2_c0_pass e he
  · exact certRowsW_17_11_2_c1_pass e he
  · exact certRowsW_17_11_2_c2_pass e he
  · exact certRowsW_17_11_2_c3_pass e he
  · exact certRowsW_17_11_2_c4_pass e he
  · exact certRowsW_17_11_2_c5_pass e he

def certTableW_17_g17 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((11 : ℚ) / 2, certRowsW_17_11_2_c6),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c7),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c8),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c9),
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

theorem certTableW_17_g17_pass :
    ∀ p ∈ certTableW_17_g17, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_17_g17, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_11_2_c6_pass e he
  · exact certRowsW_17_11_2_c7_pass e he
  · exact certRowsW_17_11_2_c8_pass e he
  · exact certRowsW_17_11_2_c9_pass e he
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
  certTableW_17_g0 ++ (certTableW_17_g1 ++ (certTableW_17_g2 ++ (certTableW_17_g3 ++ (certTableW_17_g4 ++ (certTableW_17_g5 ++ (certTableW_17_g6 ++ (certTableW_17_g7 ++ (certTableW_17_g8 ++ (certTableW_17_g9 ++ (certTableW_17_g10 ++ (certTableW_17_g11 ++ (certTableW_17_g12 ++ (certTableW_17_g13 ++ (certTableW_17_g14 ++ (certTableW_17_g15 ++ (certTableW_17_g16 ++ (certTableW_17_g17)))))))))))))))))

theorem certTableW_17_pass :
    ∀ p ∈ certTableW_17, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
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
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g14_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g15_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_17_g16_pass p hp_g e he
  exact certTableW_17_g17_pass p hp e he

/-! ## Per-Slice Tables (`n = 17`) -/

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 25/16`, `M = 2048`. -/
def tableRppW_17_25_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1044), (17, 2, 1, 662), (17, 3, 0, 1121), (17, 3, 1, 1121),
   (17, 3, 2, 788), (17, 4, 0, 1155), (17, 4, 1, 1155), (17, 4, 2, 1155), (17, 4, 3, 865),
   (17, 5, 0, 1148), (17, 5, 1, 1148), (17, 5, 2, 1148), (17, 5, 3, 1148), (17, 5, 4, 899),
   (17, 6, 0, 1111), (17, 6, 1, 1111), (17, 6, 2, 1111), (17, 6, 3, 1111), (17, 6, 4, 1111),
   (17, 6, 5, 892), (17, 7, 0, 1048), (17, 7, 1, 1048), (17, 7, 2, 1048), (17, 7, 3, 1048),
   (17, 7, 4, 1048), (17, 7, 5, 1048), (17, 7, 6, 855), (17, 8, 0, 966), (17, 8, 1, 966),
   (17, 8, 2, 966), (17, 8, 3, 966), (17, 8, 4, 966), (17, 8, 5, 966), (17, 8, 6, 966),
   (17, 8, 7, 792), (17, 9, 0, 867), (17, 9, 1, 867), (17, 9, 2, 867), (17, 9, 3, 867),
   (17, 9, 4, 867), (17, 9, 5, 867), (17, 9, 6, 867), (17, 9, 7, 867), (17, 9, 8, 710),
   (17, 10, 0, 757), (17, 10, 1, 757), (17, 10, 2, 757), (17, 10, 3, 757), (17, 10, 4, 757),
   (17, 10, 5, 757), (17, 10, 6, 757), (17, 10, 7, 757), (17, 10, 8, 757), (17, 10, 9, 611),
   (17, 11, 0, 636), (17, 11, 1, 636), (17, 11, 2, 636), (17, 11, 3, 636), (17, 11, 4, 636),
   (17, 11, 5, 636), (17, 11, 6, 636), (17, 11, 7, 636), (17, 11, 8, 636), (17, 11, 9, 636),
   (17, 11, 10, 501), (17, 12, 0, 510), (17, 12, 1, 510), (17, 12, 2, 510), (17, 12, 3, 510),
   (17, 12, 4, 510), (17, 12, 5, 510), (17, 12, 6, 510), (17, 12, 7, 510), (17, 12, 8, 510),
   (17, 12, 9, 510), (17, 12, 10, 510), (17, 12, 11, 380), (17, 13, 0, 381), (17, 13, 1, 381),
   (17, 13, 2, 381), (17, 13, 3, 381), (17, 13, 4, 381), (17, 13, 5, 381), (17, 13, 6, 381),
   (17, 13, 7, 381), (17, 13, 8, 381), (17, 13, 9, 381), (17, 13, 10, 381), (17, 13, 11, 381),
   (17, 13, 12, 254), (17, 14, 0, 253), (17, 14, 1, 253), (17, 14, 2, 253), (17, 14, 3, 253),
   (17, 14, 4, 253), (17, 14, 5, 253), (17, 14, 6, 253), (17, 14, 7, 253), (17, 14, 8, 253),
   (17, 14, 9, 253), (17, 14, 10, 253), (17, 14, 11, 253), (17, 14, 12, 210), (17, 14, 13, 125),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 75), (17, 15, 12, 65), (17, 15, 13, 42)]

theorem tableRppW_17_25_16_pass :
    ∀ e ∈ tableRppW_17_25_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 13/8`, `M = 2048`. -/
def tableRppW_17_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1118), (17, 3, 1, 1118),
   (17, 3, 2, 787), (17, 4, 0, 1152), (17, 4, 1, 1152), (17, 4, 2, 1152), (17, 4, 3, 862),
   (17, 5, 0, 1145), (17, 5, 1, 1145), (17, 5, 2, 1145), (17, 5, 3, 1145), (17, 5, 4, 896),
   (17, 6, 0, 1108), (17, 6, 1, 1108), (17, 6, 2, 1108), (17, 6, 3, 1108), (17, 6, 4, 1108),
   (17, 6, 5, 889), (17, 7, 0, 1045), (17, 7, 1, 1045), (17, 7, 2, 1045), (17, 7, 3, 1045),
   (17, 7, 4, 1045), (17, 7, 5, 1045), (17, 7, 6, 852), (17, 8, 0, 962), (17, 8, 1, 962),
   (17, 8, 2, 962), (17, 8, 3, 962), (17, 8, 4, 962), (17, 8, 5, 962), (17, 8, 6, 962),
   (17, 8, 7, 789), (17, 9, 0, 864), (17, 9, 1, 864), (17, 9, 2, 864), (17, 9, 3, 864),
   (17, 9, 4, 864), (17, 9, 5, 864), (17, 9, 6, 864), (17, 9, 7, 864), (17, 9, 8, 706),
   (17, 10, 0, 754), (17, 10, 1, 754), (17, 10, 2, 754), (17, 10, 3, 754), (17, 10, 4, 754),
   (17, 10, 5, 754), (17, 10, 6, 754), (17, 10, 7, 754), (17, 10, 8, 754), (17, 10, 9, 608),
   (17, 11, 0, 634), (17, 11, 1, 634), (17, 11, 2, 634), (17, 11, 3, 634), (17, 11, 4, 634),
   (17, 11, 5, 634), (17, 11, 6, 634), (17, 11, 7, 634), (17, 11, 8, 634), (17, 11, 9, 634),
   (17, 11, 10, 498), (17, 12, 0, 507), (17, 12, 1, 507), (17, 12, 2, 507), (17, 12, 3, 507),
   (17, 12, 4, 507), (17, 12, 5, 507), (17, 12, 6, 507), (17, 12, 7, 507), (17, 12, 8, 507),
   (17, 12, 9, 507), (17, 12, 10, 507), (17, 12, 11, 378), (17, 13, 0, 378), (17, 13, 1, 378),
   (17, 13, 2, 378), (17, 13, 3, 378), (17, 13, 4, 378), (17, 13, 5, 378), (17, 13, 6, 378),
   (17, 13, 7, 378), (17, 13, 8, 378), (17, 13, 9, 378), (17, 13, 10, 378), (17, 13, 11, 378),
   (17, 13, 12, 251), (17, 14, 0, 251), (17, 14, 1, 251), (17, 14, 2, 251), (17, 14, 3, 251),
   (17, 14, 4, 251), (17, 14, 5, 251), (17, 14, 6, 251), (17, 14, 7, 251), (17, 14, 8, 251),
   (17, 14, 9, 251), (17, 14, 10, 251), (17, 14, 11, 251), (17, 14, 12, 208), (17, 14, 13, 122),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 75), (17, 15, 12, 63), (17, 15, 13, 40)]

theorem tableRppW_17_13_8_pass :
    ∀ e ∈ tableRppW_17_13_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 27/16`, `M = 2048`. -/
def tableRppW_17_27_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1115), (17, 3, 1, 1115),
   (17, 3, 2, 787), (17, 4, 0, 1149), (17, 4, 1, 1149), (17, 4, 2, 1149), (17, 4, 3, 859),
   (17, 5, 0, 1142), (17, 5, 1, 1142), (17, 5, 2, 1142), (17, 5, 3, 1142), (17, 5, 4, 893),
   (17, 6, 0, 1105), (17, 6, 1, 1105), (17, 6, 2, 1105), (17, 6, 3, 1105), (17, 6, 4, 1105),
   (17, 6, 5, 886), (17, 7, 0, 1042), (17, 7, 1, 1042), (17, 7, 2, 1042), (17, 7, 3, 1042),
   (17, 7, 4, 1042), (17, 7, 5, 1042), (17, 7, 6, 849), (17, 8, 0, 959), (17, 8, 1, 959),
   (17, 8, 2, 959), (17, 8, 3, 959), (17, 8, 4, 959), (17, 8, 5, 959), (17, 8, 6, 959),
   (17, 8, 7, 786), (17, 9, 0, 861), (17, 9, 1, 861), (17, 9, 2, 861), (17, 9, 3, 861),
   (17, 9, 4, 861), (17, 9, 5, 861), (17, 9, 6, 861), (17, 9, 7, 861), (17, 9, 8, 703),
   (17, 10, 0, 751), (17, 10, 1, 751), (17, 10, 2, 751), (17, 10, 3, 751), (17, 10, 4, 751),
   (17, 10, 5, 751), (17, 10, 6, 751), (17, 10, 7, 751), (17, 10, 8, 751), (17, 10, 9, 605),
   (17, 11, 0, 631), (17, 11, 1, 631), (17, 11, 2, 631), (17, 11, 3, 631), (17, 11, 4, 631),
   (17, 11, 5, 631), (17, 11, 6, 631), (17, 11, 7, 631), (17, 11, 8, 631), (17, 11, 9, 631),
   (17, 11, 10, 495), (17, 12, 0, 505), (17, 12, 1, 505), (17, 12, 2, 505), (17, 12, 3, 505),
   (17, 12, 4, 505), (17, 12, 5, 505), (17, 12, 6, 505), (17, 12, 7, 505), (17, 12, 8, 505),
   (17, 12, 9, 505), (17, 12, 10, 505), (17, 12, 11, 375), (17, 13, 0, 376), (17, 13, 1, 376),
   (17, 13, 2, 376), (17, 13, 3, 376), (17, 13, 4, 376), (17, 13, 5, 376), (17, 13, 6, 376),
   (17, 13, 7, 376), (17, 13, 8, 376), (17, 13, 9, 376), (17, 13, 10, 376), (17, 13, 11, 376),
   (17, 13, 12, 249), (17, 14, 0, 249), (17, 14, 1, 249), (17, 14, 2, 249), (17, 14, 3, 249),
   (17, 14, 4, 249), (17, 14, 5, 249), (17, 14, 6, 249), (17, 14, 7, 249), (17, 14, 8, 249),
   (17, 14, 9, 249), (17, 14, 10, 249), (17, 14, 11, 249), (17, 14, 12, 205), (17, 14, 13, 120),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 75), (17, 15, 12, 61), (17, 15, 13, 38)]

theorem tableRppW_17_27_16_pass :
    ∀ e ∈ tableRppW_17_27_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 7/4`, `M = 2048`. -/
def tableRppW_17_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1113), (17, 3, 1, 1113),
   (17, 3, 2, 787), (17, 4, 0, 1146), (17, 4, 1, 1146), (17, 4, 2, 1146), (17, 4, 3, 857),
   (17, 5, 0, 1139), (17, 5, 1, 1139), (17, 5, 2, 1139), (17, 5, 3, 1139), (17, 5, 4, 890),
   (17, 6, 0, 1102), (17, 6, 1, 1102), (17, 6, 2, 1102), (17, 6, 3, 1102), (17, 6, 4, 1102),
   (17, 6, 5, 883), (17, 7, 0, 1039), (17, 7, 1, 1039), (17, 7, 2, 1039), (17, 7, 3, 1039),
   (17, 7, 4, 1039), (17, 7, 5, 1039), (17, 7, 6, 846), (17, 8, 0, 956), (17, 8, 1, 956),
   (17, 8, 2, 956), (17, 8, 3, 956), (17, 8, 4, 956), (17, 8, 5, 956), (17, 8, 6, 956),
   (17, 8, 7, 783), (17, 9, 0, 858), (17, 9, 1, 858), (17, 9, 2, 858), (17, 9, 3, 858),
   (17, 9, 4, 858), (17, 9, 5, 858), (17, 9, 6, 858), (17, 9, 7, 858), (17, 9, 8, 700),
   (17, 10, 0, 748), (17, 10, 1, 748), (17, 10, 2, 748), (17, 10, 3, 748), (17, 10, 4, 748),
   (17, 10, 5, 748), (17, 10, 6, 748), (17, 10, 7, 748), (17, 10, 8, 748), (17, 10, 9, 602),
   (17, 11, 0, 628), (17, 11, 1, 628), (17, 11, 2, 628), (17, 11, 3, 628), (17, 11, 4, 628),
   (17, 11, 5, 628), (17, 11, 6, 628), (17, 11, 7, 628), (17, 11, 8, 628), (17, 11, 9, 628),
   (17, 11, 10, 492), (17, 12, 0, 502), (17, 12, 1, 502), (17, 12, 2, 502), (17, 12, 3, 502),
   (17, 12, 4, 502), (17, 12, 5, 502), (17, 12, 6, 502), (17, 12, 7, 502), (17, 12, 8, 502),
   (17, 12, 9, 502), (17, 12, 10, 502), (17, 12, 11, 372), (17, 13, 0, 374), (17, 13, 1, 374),
   (17, 13, 2, 374), (17, 13, 3, 374), (17, 13, 4, 374), (17, 13, 5, 374), (17, 13, 6, 374),
   (17, 13, 7, 374), (17, 13, 8, 374), (17, 13, 9, 374), (17, 13, 10, 374), (17, 13, 11, 374),
   (17, 13, 12, 246), (17, 14, 0, 247), (17, 14, 1, 247), (17, 14, 2, 247), (17, 14, 3, 247),
   (17, 14, 4, 247), (17, 14, 5, 247), (17, 14, 6, 247), (17, 14, 7, 247), (17, 14, 8, 247),
   (17, 14, 9, 247), (17, 14, 10, 247), (17, 14, 11, 247), (17, 14, 12, 203), (17, 14, 13, 118),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 74), (17, 15, 12, 59), (17, 15, 13, 36)]

theorem tableRppW_17_7_4_pass :
    ∀ e ∈ tableRppW_17_7_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 29/16`, `M = 2048`. -/
def tableRppW_17_29_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1110), (17, 3, 1, 1110),
   (17, 3, 2, 787), (17, 4, 0, 1143), (17, 4, 1, 1143), (17, 4, 2, 1143), (17, 4, 3, 854),
   (17, 5, 0, 1136), (17, 5, 1, 1136), (17, 5, 2, 1136), (17, 5, 3, 1136), (17, 5, 4, 887),
   (17, 6, 0, 1099), (17, 6, 1, 1099), (17, 6, 2, 1099), (17, 6, 3, 1099), (17, 6, 4, 1099),
   (17, 6, 5, 880), (17, 7, 0, 1036), (17, 7, 1, 1036), (17, 7, 2, 1036), (17, 7, 3, 1036),
   (17, 7, 4, 1036), (17, 7, 5, 1036), (17, 7, 6, 843), (17, 8, 0, 954), (17, 8, 1, 954),
   (17, 8, 2, 954), (17, 8, 3, 954), (17, 8, 4, 954), (17, 8, 5, 954), (17, 8, 6, 954),
   (17, 8, 7, 780), (17, 9, 0, 855), (17, 9, 1, 855), (17, 9, 2, 855), (17, 9, 3, 855),
   (17, 9, 4, 855), (17, 9, 5, 855), (17, 9, 6, 855), (17, 9, 7, 855), (17, 9, 8, 698),
   (17, 10, 0, 745), (17, 10, 1, 745), (17, 10, 2, 745), (17, 10, 3, 745), (17, 10, 4, 745),
   (17, 10, 5, 745), (17, 10, 6, 745), (17, 10, 7, 745), (17, 10, 8, 745), (17, 10, 9, 599),
   (17, 11, 0, 625), (17, 11, 1, 625), (17, 11, 2, 625), (17, 11, 3, 625), (17, 11, 4, 625),
   (17, 11, 5, 625), (17, 11, 6, 625), (17, 11, 7, 625), (17, 11, 8, 625), (17, 11, 9, 625),
   (17, 11, 10, 489), (17, 12, 0, 500), (17, 12, 1, 500), (17, 12, 2, 500), (17, 12, 3, 500),
   (17, 12, 4, 500), (17, 12, 5, 500), (17, 12, 6, 500), (17, 12, 7, 500), (17, 12, 8, 500),
   (17, 12, 9, 500), (17, 12, 10, 500), (17, 12, 11, 369), (17, 13, 0, 371), (17, 13, 1, 371),
   (17, 13, 2, 371), (17, 13, 3, 371), (17, 13, 4, 371), (17, 13, 5, 371), (17, 13, 6, 371),
   (17, 13, 7, 371), (17, 13, 8, 371), (17, 13, 9, 371), (17, 13, 10, 371), (17, 13, 11, 371),
   (17, 13, 12, 244), (17, 14, 0, 245), (17, 14, 1, 245), (17, 14, 2, 245), (17, 14, 3, 245),
   (17, 14, 4, 245), (17, 14, 5, 245), (17, 14, 6, 245), (17, 14, 7, 245), (17, 14, 8, 245),
   (17, 14, 9, 245), (17, 14, 10, 245), (17, 14, 11, 245), (17, 14, 12, 201), (17, 14, 13, 115),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 72), (17, 15, 12, 58), (17, 15, 13, 35)]

theorem tableRppW_17_29_16_pass :
    ∀ e ∈ tableRppW_17_29_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 15/8`, `M = 2048`. -/
def tableRppW_17_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1107), (17, 3, 1, 1107),
   (17, 3, 2, 787), (17, 4, 0, 1140), (17, 4, 1, 1140), (17, 4, 2, 1140), (17, 4, 3, 851),
   (17, 5, 0, 1134), (17, 5, 1, 1134), (17, 5, 2, 1134), (17, 5, 3, 1134), (17, 5, 4, 884),
   (17, 6, 0, 1096), (17, 6, 1, 1096), (17, 6, 2, 1096), (17, 6, 3, 1096), (17, 6, 4, 1096),
   (17, 6, 5, 878), (17, 7, 0, 1033), (17, 7, 1, 1033), (17, 7, 2, 1033), (17, 7, 3, 1033),
   (17, 7, 4, 1033), (17, 7, 5, 1033), (17, 7, 6, 840), (17, 8, 0, 951), (17, 8, 1, 951),
   (17, 8, 2, 951), (17, 8, 3, 951), (17, 8, 4, 951), (17, 8, 5, 951), (17, 8, 6, 951),
   (17, 8, 7, 777), (17, 9, 0, 853), (17, 9, 1, 853), (17, 9, 2, 853), (17, 9, 3, 853),
   (17, 9, 4, 853), (17, 9, 5, 853), (17, 9, 6, 853), (17, 9, 7, 853), (17, 9, 8, 695),
   (17, 10, 0, 742), (17, 10, 1, 742), (17, 10, 2, 742), (17, 10, 3, 742), (17, 10, 4, 742),
   (17, 10, 5, 742), (17, 10, 6, 742), (17, 10, 7, 742), (17, 10, 8, 742), (17, 10, 9, 597),
   (17, 11, 0, 623), (17, 11, 1, 623), (17, 11, 2, 623), (17, 11, 3, 623), (17, 11, 4, 623),
   (17, 11, 5, 623), (17, 11, 6, 623), (17, 11, 7, 623), (17, 11, 8, 623), (17, 11, 9, 623),
   (17, 11, 10, 486), (17, 12, 0, 497), (17, 12, 1, 497), (17, 12, 2, 497), (17, 12, 3, 497),
   (17, 12, 4, 497), (17, 12, 5, 497), (17, 12, 6, 497), (17, 12, 7, 497), (17, 12, 8, 497),
   (17, 12, 9, 497), (17, 12, 10, 497), (17, 12, 11, 367), (17, 13, 0, 369), (17, 13, 1, 369),
   (17, 13, 2, 369), (17, 13, 3, 369), (17, 13, 4, 369), (17, 13, 5, 369), (17, 13, 6, 369),
   (17, 13, 7, 369), (17, 13, 8, 369), (17, 13, 9, 369), (17, 13, 10, 369), (17, 13, 11, 369),
   (17, 13, 12, 241), (17, 14, 0, 244), (17, 14, 1, 244), (17, 14, 2, 244), (17, 14, 3, 244),
   (17, 14, 4, 244), (17, 14, 5, 244), (17, 14, 6, 244), (17, 14, 7, 244), (17, 14, 8, 244),
   (17, 14, 9, 244), (17, 14, 10, 244), (17, 14, 11, 244), (17, 14, 12, 200), (17, 14, 13, 113),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 71), (17, 15, 12, 56), (17, 15, 13, 33)]

theorem tableRppW_17_15_8_pass :
    ∀ e ∈ tableRppW_17_15_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 31/16`, `M = 2048`. -/
def tableRppW_17_31_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1105), (17, 3, 1, 1105),
   (17, 3, 2, 787), (17, 4, 0, 1138), (17, 4, 1, 1138), (17, 4, 2, 1138), (17, 4, 3, 849),
   (17, 5, 0, 1131), (17, 5, 1, 1131), (17, 5, 2, 1131), (17, 5, 3, 1131), (17, 5, 4, 882),
   (17, 6, 0, 1093), (17, 6, 1, 1093), (17, 6, 2, 1093), (17, 6, 3, 1093), (17, 6, 4, 1093),
   (17, 6, 5, 875), (17, 7, 0, 1030), (17, 7, 1, 1030), (17, 7, 2, 1030), (17, 7, 3, 1030),
   (17, 7, 4, 1030), (17, 7, 5, 1030), (17, 7, 6, 837), (17, 8, 0, 948), (17, 8, 1, 948),
   (17, 8, 2, 948), (17, 8, 3, 948), (17, 8, 4, 948), (17, 8, 5, 948), (17, 8, 6, 948),
   (17, 8, 7, 774), (17, 9, 0, 850), (17, 9, 1, 850), (17, 9, 2, 850), (17, 9, 3, 850),
   (17, 9, 4, 850), (17, 9, 5, 850), (17, 9, 6, 850), (17, 9, 7, 850), (17, 9, 8, 692),
   (17, 10, 0, 740), (17, 10, 1, 740), (17, 10, 2, 740), (17, 10, 3, 740), (17, 10, 4, 740),
   (17, 10, 5, 740), (17, 10, 6, 740), (17, 10, 7, 740), (17, 10, 8, 740), (17, 10, 9, 594),
   (17, 11, 0, 621), (17, 11, 1, 621), (17, 11, 2, 621), (17, 11, 3, 621), (17, 11, 4, 621),
   (17, 11, 5, 621), (17, 11, 6, 621), (17, 11, 7, 621), (17, 11, 8, 621), (17, 11, 9, 621),
   (17, 11, 10, 484), (17, 12, 0, 495), (17, 12, 1, 495), (17, 12, 2, 495), (17, 12, 3, 495),
   (17, 12, 4, 495), (17, 12, 5, 495), (17, 12, 6, 495), (17, 12, 7, 495), (17, 12, 8, 495),
   (17, 12, 9, 495), (17, 12, 10, 495), (17, 12, 11, 365), (17, 13, 0, 367), (17, 13, 1, 367),
   (17, 13, 2, 367), (17, 13, 3, 367), (17, 13, 4, 367), (17, 13, 5, 367), (17, 13, 6, 367),
   (17, 13, 7, 367), (17, 13, 8, 367), (17, 13, 9, 367), (17, 13, 10, 367), (17, 13, 11, 367),
   (17, 13, 12, 239), (17, 14, 0, 242), (17, 14, 1, 242), (17, 14, 2, 242), (17, 14, 3, 242),
   (17, 14, 4, 242), (17, 14, 5, 242), (17, 14, 6, 242), (17, 14, 7, 242), (17, 14, 8, 242),
   (17, 14, 9, 242), (17, 14, 10, 242), (17, 14, 11, 242), (17, 14, 12, 198), (17, 14, 13, 111),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 69), (17, 15, 12, 55), (17, 15, 13, 32)]

theorem tableRppW_17_31_16_pass :
    ∀ e ∈ tableRppW_17_31_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 2/1`, `M = 2048`. -/
def tableRppW_17_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1102), (17, 3, 1, 1102),
   (17, 3, 2, 787), (17, 4, 0, 1135), (17, 4, 1, 1135), (17, 4, 2, 1135), (17, 4, 3, 846),
   (17, 5, 0, 1128), (17, 5, 1, 1128), (17, 5, 2, 1128), (17, 5, 3, 1128), (17, 5, 4, 879),
   (17, 6, 0, 1090), (17, 6, 1, 1090), (17, 6, 2, 1090), (17, 6, 3, 1090), (17, 6, 4, 1090),
   (17, 6, 5, 872), (17, 7, 0, 1028), (17, 7, 1, 1028), (17, 7, 2, 1028), (17, 7, 3, 1028),
   (17, 7, 4, 1028), (17, 7, 5, 1028), (17, 7, 6, 834), (17, 8, 0, 945), (17, 8, 1, 945),
   (17, 8, 2, 945), (17, 8, 3, 945), (17, 8, 4, 945), (17, 8, 5, 945), (17, 8, 6, 945),
   (17, 8, 7, 772), (17, 9, 0, 847), (17, 9, 1, 847), (17, 9, 2, 847), (17, 9, 3, 847),
   (17, 9, 4, 847), (17, 9, 5, 847), (17, 9, 6, 847), (17, 9, 7, 847), (17, 9, 8, 689),
   (17, 10, 0, 737), (17, 10, 1, 737), (17, 10, 2, 737), (17, 10, 3, 737), (17, 10, 4, 737),
   (17, 10, 5, 737), (17, 10, 6, 737), (17, 10, 7, 737), (17, 10, 8, 737), (17, 10, 9, 591),
   (17, 11, 0, 618), (17, 11, 1, 618), (17, 11, 2, 618), (17, 11, 3, 618), (17, 11, 4, 618),
   (17, 11, 5, 618), (17, 11, 6, 618), (17, 11, 7, 618), (17, 11, 8, 618), (17, 11, 9, 618),
   (17, 11, 10, 481), (17, 12, 0, 493), (17, 12, 1, 493), (17, 12, 2, 493), (17, 12, 3, 493),
   (17, 12, 4, 493), (17, 12, 5, 493), (17, 12, 6, 493), (17, 12, 7, 493), (17, 12, 8, 493),
   (17, 12, 9, 493), (17, 12, 10, 493), (17, 12, 11, 362), (17, 13, 0, 365), (17, 13, 1, 365),
   (17, 13, 2, 365), (17, 13, 3, 365), (17, 13, 4, 365), (17, 13, 5, 365), (17, 13, 6, 365),
   (17, 13, 7, 365), (17, 13, 8, 365), (17, 13, 9, 365), (17, 13, 10, 365), (17, 13, 11, 365),
   (17, 13, 12, 237), (17, 14, 0, 240), (17, 14, 1, 240), (17, 14, 2, 240), (17, 14, 3, 240),
   (17, 14, 4, 240), (17, 14, 5, 240), (17, 14, 6, 240), (17, 14, 7, 240), (17, 14, 8, 240),
   (17, 14, 9, 240), (17, 14, 10, 240), (17, 14, 11, 240), (17, 14, 12, 196), (17, 14, 13, 109),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 68), (17, 15, 12, 53), (17, 15, 13, 30)]

theorem tableRppW_17_2_1_pass :
    ∀ e ∈ tableRppW_17_2_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((2 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 33/16`, `M = 2048`. -/
def tableRppW_17_33_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1100), (17, 3, 1, 1100),
   (17, 3, 2, 787), (17, 4, 0, 1132), (17, 4, 1, 1132), (17, 4, 2, 1132), (17, 4, 3, 844),
   (17, 5, 0, 1125), (17, 5, 1, 1125), (17, 5, 2, 1125), (17, 5, 3, 1125), (17, 5, 4, 876),
   (17, 6, 0, 1087), (17, 6, 1, 1087), (17, 6, 2, 1087), (17, 6, 3, 1087), (17, 6, 4, 1087),
   (17, 6, 5, 869), (17, 7, 0, 1025), (17, 7, 1, 1025), (17, 7, 2, 1025), (17, 7, 3, 1025),
   (17, 7, 4, 1025), (17, 7, 5, 1025), (17, 7, 6, 831), (17, 8, 0, 943), (17, 8, 1, 943),
   (17, 8, 2, 943), (17, 8, 3, 943), (17, 8, 4, 943), (17, 8, 5, 943), (17, 8, 6, 943),
   (17, 8, 7, 769), (17, 9, 0, 845), (17, 9, 1, 845), (17, 9, 2, 845), (17, 9, 3, 845),
   (17, 9, 4, 845), (17, 9, 5, 845), (17, 9, 6, 845), (17, 9, 7, 845), (17, 9, 8, 687),
   (17, 10, 0, 735), (17, 10, 1, 735), (17, 10, 2, 735), (17, 10, 3, 735), (17, 10, 4, 735),
   (17, 10, 5, 735), (17, 10, 6, 735), (17, 10, 7, 735), (17, 10, 8, 735), (17, 10, 9, 589),
   (17, 11, 0, 616), (17, 11, 1, 616), (17, 11, 2, 616), (17, 11, 3, 616), (17, 11, 4, 616),
   (17, 11, 5, 616), (17, 11, 6, 616), (17, 11, 7, 616), (17, 11, 8, 616), (17, 11, 9, 616),
   (17, 11, 10, 479), (17, 12, 0, 491), (17, 12, 1, 491), (17, 12, 2, 491), (17, 12, 3, 491),
   (17, 12, 4, 491), (17, 12, 5, 491), (17, 12, 6, 491), (17, 12, 7, 491), (17, 12, 8, 491),
   (17, 12, 9, 491), (17, 12, 10, 491), (17, 12, 11, 360), (17, 13, 0, 364), (17, 13, 1, 364),
   (17, 13, 2, 364), (17, 13, 3, 364), (17, 13, 4, 364), (17, 13, 5, 364), (17, 13, 6, 364),
   (17, 13, 7, 364), (17, 13, 8, 364), (17, 13, 9, 364), (17, 13, 10, 364), (17, 13, 11, 364),
   (17, 13, 12, 235), (17, 14, 0, 239), (17, 14, 1, 239), (17, 14, 2, 239), (17, 14, 3, 239),
   (17, 14, 4, 239), (17, 14, 5, 239), (17, 14, 6, 239), (17, 14, 7, 239), (17, 14, 8, 239),
   (17, 14, 9, 239), (17, 14, 10, 239), (17, 14, 11, 239), (17, 14, 12, 194), (17, 14, 13, 108),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 66), (17, 15, 12, 52), (17, 15, 13, 29)]

theorem tableRppW_17_33_16_pass :
    ∀ e ∈ tableRppW_17_33_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((33 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 17/8`, `M = 2048`. -/
def tableRppW_17_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1099), (17, 3, 1, 1099),
   (17, 3, 2, 787), (17, 4, 0, 1130), (17, 4, 1, 1130), (17, 4, 2, 1130), (17, 4, 3, 843),
   (17, 5, 0, 1123), (17, 5, 1, 1123), (17, 5, 2, 1123), (17, 5, 3, 1123), (17, 5, 4, 874),
   (17, 6, 0, 1085), (17, 6, 1, 1085), (17, 6, 2, 1085), (17, 6, 3, 1085), (17, 6, 4, 1085),
   (17, 6, 5, 867), (17, 7, 0, 1022), (17, 7, 1, 1022), (17, 7, 2, 1022), (17, 7, 3, 1022),
   (17, 7, 4, 1022), (17, 7, 5, 1022), (17, 7, 6, 829), (17, 8, 0, 940), (17, 8, 1, 940),
   (17, 8, 2, 940), (17, 8, 3, 940), (17, 8, 4, 940), (17, 8, 5, 940), (17, 8, 6, 940),
   (17, 8, 7, 766), (17, 9, 0, 842), (17, 9, 1, 842), (17, 9, 2, 842), (17, 9, 3, 842),
   (17, 9, 4, 842), (17, 9, 5, 842), (17, 9, 6, 842), (17, 9, 7, 842), (17, 9, 8, 684),
   (17, 10, 0, 732), (17, 10, 1, 732), (17, 10, 2, 732), (17, 10, 3, 732), (17, 10, 4, 732),
   (17, 10, 5, 732), (17, 10, 6, 732), (17, 10, 7, 732), (17, 10, 8, 732), (17, 10, 9, 586),
   (17, 11, 0, 614), (17, 11, 1, 614), (17, 11, 2, 614), (17, 11, 3, 614), (17, 11, 4, 614),
   (17, 11, 5, 614), (17, 11, 6, 614), (17, 11, 7, 614), (17, 11, 8, 614), (17, 11, 9, 614),
   (17, 11, 10, 476), (17, 12, 0, 489), (17, 12, 1, 489), (17, 12, 2, 489), (17, 12, 3, 489),
   (17, 12, 4, 489), (17, 12, 5, 489), (17, 12, 6, 489), (17, 12, 7, 489), (17, 12, 8, 489),
   (17, 12, 9, 489), (17, 12, 10, 489), (17, 12, 11, 358), (17, 13, 0, 362), (17, 13, 1, 362),
   (17, 13, 2, 362), (17, 13, 3, 362), (17, 13, 4, 362), (17, 13, 5, 362), (17, 13, 6, 362),
   (17, 13, 7, 362), (17, 13, 8, 362), (17, 13, 9, 362), (17, 13, 10, 362), (17, 13, 11, 362),
   (17, 13, 12, 233), (17, 14, 0, 237), (17, 14, 1, 237), (17, 14, 2, 237), (17, 14, 3, 237),
   (17, 14, 4, 237), (17, 14, 5, 237), (17, 14, 6, 237), (17, 14, 7, 237), (17, 14, 8, 237),
   (17, 14, 9, 237), (17, 14, 10, 237), (17, 14, 11, 237), (17, 14, 12, 193), (17, 14, 13, 106),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 75), (17, 15, 11, 65), (17, 15, 12, 51), (17, 15, 13, 27)]

theorem tableRppW_17_17_8_pass :
    ∀ e ∈ tableRppW_17_17_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 35/16`, `M = 2048`. -/
def tableRppW_17_35_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1097), (17, 3, 1, 1097),
   (17, 3, 2, 787), (17, 4, 0, 1127), (17, 4, 1, 1127), (17, 4, 2, 1127), (17, 4, 3, 841),
   (17, 5, 0, 1120), (17, 5, 1, 1120), (17, 5, 2, 1120), (17, 5, 3, 1120), (17, 5, 4, 871),
   (17, 6, 0, 1082), (17, 6, 1, 1082), (17, 6, 2, 1082), (17, 6, 3, 1082), (17, 6, 4, 1082),
   (17, 6, 5, 864), (17, 7, 0, 1020), (17, 7, 1, 1020), (17, 7, 2, 1020), (17, 7, 3, 1020),
   (17, 7, 4, 1020), (17, 7, 5, 1020), (17, 7, 6, 826), (17, 8, 0, 938), (17, 8, 1, 938),
   (17, 8, 2, 938), (17, 8, 3, 938), (17, 8, 4, 938), (17, 8, 5, 938), (17, 8, 6, 938),
   (17, 8, 7, 764), (17, 9, 0, 840), (17, 9, 1, 840), (17, 9, 2, 840), (17, 9, 3, 840),
   (17, 9, 4, 840), (17, 9, 5, 840), (17, 9, 6, 840), (17, 9, 7, 840), (17, 9, 8, 682),
   (17, 10, 0, 730), (17, 10, 1, 730), (17, 10, 2, 730), (17, 10, 3, 730), (17, 10, 4, 730),
   (17, 10, 5, 730), (17, 10, 6, 730), (17, 10, 7, 730), (17, 10, 8, 730), (17, 10, 9, 584),
   (17, 11, 0, 611), (17, 11, 1, 611), (17, 11, 2, 611), (17, 11, 3, 611), (17, 11, 4, 611),
   (17, 11, 5, 611), (17, 11, 6, 611), (17, 11, 7, 611), (17, 11, 8, 611), (17, 11, 9, 611),
   (17, 11, 10, 474), (17, 12, 0, 487), (17, 12, 1, 487), (17, 12, 2, 487), (17, 12, 3, 487),
   (17, 12, 4, 487), (17, 12, 5, 487), (17, 12, 6, 487), (17, 12, 7, 487), (17, 12, 8, 487),
   (17, 12, 9, 487), (17, 12, 10, 487), (17, 12, 11, 355), (17, 13, 0, 360), (17, 13, 1, 360),
   (17, 13, 2, 360), (17, 13, 3, 360), (17, 13, 4, 360), (17, 13, 5, 360), (17, 13, 6, 360),
   (17, 13, 7, 360), (17, 13, 8, 360), (17, 13, 9, 360), (17, 13, 10, 360), (17, 13, 11, 360),
   (17, 13, 12, 231), (17, 14, 0, 236), (17, 14, 1, 236), (17, 14, 2, 236), (17, 14, 3, 236),
   (17, 14, 4, 236), (17, 14, 5, 236), (17, 14, 6, 236), (17, 14, 7, 236), (17, 14, 8, 236),
   (17, 14, 9, 236), (17, 14, 10, 236), (17, 14, 11, 236), (17, 14, 12, 191), (17, 14, 13, 104),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 74), (17, 15, 11, 64), (17, 15, 12, 50), (17, 15, 13, 26)]

theorem tableRppW_17_35_16_pass :
    ∀ e ∈ tableRppW_17_35_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 9/4`, `M = 2048`. -/
def tableRppW_17_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1096), (17, 3, 1, 1096),
   (17, 3, 2, 787), (17, 4, 0, 1125), (17, 4, 1, 1125), (17, 4, 2, 1125), (17, 4, 3, 840),
   (17, 5, 0, 1118), (17, 5, 1, 1118), (17, 5, 2, 1118), (17, 5, 3, 1118), (17, 5, 4, 869),
   (17, 6, 0, 1080), (17, 6, 1, 1080), (17, 6, 2, 1080), (17, 6, 3, 1080), (17, 6, 4, 1080),
   (17, 6, 5, 862), (17, 7, 0, 1017), (17, 7, 1, 1017), (17, 7, 2, 1017), (17, 7, 3, 1017),
   (17, 7, 4, 1017), (17, 7, 5, 1017), (17, 7, 6, 824), (17, 8, 0, 935), (17, 8, 1, 935),
   (17, 8, 2, 935), (17, 8, 3, 935), (17, 8, 4, 935), (17, 8, 5, 935), (17, 8, 6, 935),
   (17, 8, 7, 761), (17, 9, 0, 838), (17, 9, 1, 838), (17, 9, 2, 838), (17, 9, 3, 838),
   (17, 9, 4, 838), (17, 9, 5, 838), (17, 9, 6, 838), (17, 9, 7, 838), (17, 9, 8, 679),
   (17, 10, 0, 728), (17, 10, 1, 728), (17, 10, 2, 728), (17, 10, 3, 728), (17, 10, 4, 728),
   (17, 10, 5, 728), (17, 10, 6, 728), (17, 10, 7, 728), (17, 10, 8, 728), (17, 10, 9, 582),
   (17, 11, 0, 609), (17, 11, 1, 609), (17, 11, 2, 609), (17, 11, 3, 609), (17, 11, 4, 609),
   (17, 11, 5, 609), (17, 11, 6, 609), (17, 11, 7, 609), (17, 11, 8, 609), (17, 11, 9, 609),
   (17, 11, 10, 472), (17, 12, 0, 485), (17, 12, 1, 485), (17, 12, 2, 485), (17, 12, 3, 485),
   (17, 12, 4, 485), (17, 12, 5, 485), (17, 12, 6, 485), (17, 12, 7, 485), (17, 12, 8, 485),
   (17, 12, 9, 485), (17, 12, 10, 485), (17, 12, 11, 353), (17, 13, 0, 358), (17, 13, 1, 358),
   (17, 13, 2, 358), (17, 13, 3, 358), (17, 13, 4, 358), (17, 13, 5, 358), (17, 13, 6, 358),
   (17, 13, 7, 358), (17, 13, 8, 358), (17, 13, 9, 358), (17, 13, 10, 358), (17, 13, 11, 358),
   (17, 13, 12, 229), (17, 14, 0, 235), (17, 14, 1, 235), (17, 14, 2, 235), (17, 14, 3, 235),
   (17, 14, 4, 235), (17, 14, 5, 235), (17, 14, 6, 235), (17, 14, 7, 235), (17, 14, 8, 235),
   (17, 14, 9, 235), (17, 14, 10, 235), (17, 14, 11, 235), (17, 14, 12, 190), (17, 14, 13, 102),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 73), (17, 15, 11, 63), (17, 15, 12, 48), (17, 15, 13, 25)]

theorem tableRppW_17_9_4_pass :
    ∀ e ∈ tableRppW_17_9_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 37/16`, `M = 2048`. -/
def tableRppW_17_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1095), (17, 3, 1, 1095),
   (17, 3, 2, 787), (17, 4, 0, 1123), (17, 4, 1, 1123), (17, 4, 2, 1123), (17, 4, 3, 839),
   (17, 5, 0, 1115), (17, 5, 1, 1115), (17, 5, 2, 1115), (17, 5, 3, 1115), (17, 5, 4, 867),
   (17, 6, 0, 1077), (17, 6, 1, 1077), (17, 6, 2, 1077), (17, 6, 3, 1077), (17, 6, 4, 1077),
   (17, 6, 5, 859), (17, 7, 0, 1015), (17, 7, 1, 1015), (17, 7, 2, 1015), (17, 7, 3, 1015),
   (17, 7, 4, 1015), (17, 7, 5, 1015), (17, 7, 6, 821), (17, 8, 0, 933), (17, 8, 1, 933),
   (17, 8, 2, 933), (17, 8, 3, 933), (17, 8, 4, 933), (17, 8, 5, 933), (17, 8, 6, 933),
   (17, 8, 7, 759), (17, 9, 0, 835), (17, 9, 1, 835), (17, 9, 2, 835), (17, 9, 3, 835),
   (17, 9, 4, 835), (17, 9, 5, 835), (17, 9, 6, 835), (17, 9, 7, 835), (17, 9, 8, 677),
   (17, 10, 0, 726), (17, 10, 1, 726), (17, 10, 2, 726), (17, 10, 3, 726), (17, 10, 4, 726),
   (17, 10, 5, 726), (17, 10, 6, 726), (17, 10, 7, 726), (17, 10, 8, 726), (17, 10, 9, 579),
   (17, 11, 0, 607), (17, 11, 1, 607), (17, 11, 2, 607), (17, 11, 3, 607), (17, 11, 4, 607),
   (17, 11, 5, 607), (17, 11, 6, 607), (17, 11, 7, 607), (17, 11, 8, 607), (17, 11, 9, 607),
   (17, 11, 10, 470), (17, 12, 0, 483), (17, 12, 1, 483), (17, 12, 2, 483), (17, 12, 3, 483),
   (17, 12, 4, 483), (17, 12, 5, 483), (17, 12, 6, 483), (17, 12, 7, 483), (17, 12, 8, 483),
   (17, 12, 9, 483), (17, 12, 10, 483), (17, 12, 11, 351), (17, 13, 0, 357), (17, 13, 1, 357),
   (17, 13, 2, 357), (17, 13, 3, 357), (17, 13, 4, 357), (17, 13, 5, 357), (17, 13, 6, 357),
   (17, 13, 7, 357), (17, 13, 8, 357), (17, 13, 9, 357), (17, 13, 10, 357), (17, 13, 11, 357),
   (17, 13, 12, 227), (17, 14, 0, 233), (17, 14, 1, 233), (17, 14, 2, 233), (17, 14, 3, 233),
   (17, 14, 4, 233), (17, 14, 5, 233), (17, 14, 6, 233), (17, 14, 7, 233), (17, 14, 8, 233),
   (17, 14, 9, 233), (17, 14, 10, 233), (17, 14, 11, 233), (17, 14, 12, 188), (17, 14, 13, 101),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 71), (17, 15, 11, 62), (17, 15, 12, 47), (17, 15, 13, 23)]

theorem tableRppW_17_37_16_pass :
    ∀ e ∈ tableRppW_17_37_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 19/8`, `M = 2048`. -/
def tableRppW_17_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1094), (17, 3, 1, 1094),
   (17, 3, 2, 787), (17, 4, 0, 1120), (17, 4, 1, 1120), (17, 4, 2, 1120), (17, 4, 3, 838),
   (17, 5, 0, 1113), (17, 5, 1, 1113), (17, 5, 2, 1113), (17, 5, 3, 1113), (17, 5, 4, 864),
   (17, 6, 0, 1075), (17, 6, 1, 1075), (17, 6, 2, 1075), (17, 6, 3, 1075), (17, 6, 4, 1075),
   (17, 6, 5, 857), (17, 7, 0, 1012), (17, 7, 1, 1012), (17, 7, 2, 1012), (17, 7, 3, 1012),
   (17, 7, 4, 1012), (17, 7, 5, 1012), (17, 7, 6, 819), (17, 8, 0, 930), (17, 8, 1, 930),
   (17, 8, 2, 930), (17, 8, 3, 930), (17, 8, 4, 930), (17, 8, 5, 930), (17, 8, 6, 930),
   (17, 8, 7, 756), (17, 9, 0, 833), (17, 9, 1, 833), (17, 9, 2, 833), (17, 9, 3, 833),
   (17, 9, 4, 833), (17, 9, 5, 833), (17, 9, 6, 833), (17, 9, 7, 833), (17, 9, 8, 674),
   (17, 10, 0, 724), (17, 10, 1, 724), (17, 10, 2, 724), (17, 10, 3, 724), (17, 10, 4, 724),
   (17, 10, 5, 724), (17, 10, 6, 724), (17, 10, 7, 724), (17, 10, 8, 724), (17, 10, 9, 577),
   (17, 11, 0, 605), (17, 11, 1, 605), (17, 11, 2, 605), (17, 11, 3, 605), (17, 11, 4, 605),
   (17, 11, 5, 605), (17, 11, 6, 605), (17, 11, 7, 605), (17, 11, 8, 605), (17, 11, 9, 605),
   (17, 11, 10, 468), (17, 12, 0, 481), (17, 12, 1, 481), (17, 12, 2, 481), (17, 12, 3, 481),
   (17, 12, 4, 481), (17, 12, 5, 481), (17, 12, 6, 481), (17, 12, 7, 481), (17, 12, 8, 481),
   (17, 12, 9, 481), (17, 12, 10, 481), (17, 12, 11, 349), (17, 13, 0, 355), (17, 13, 1, 355),
   (17, 13, 2, 355), (17, 13, 3, 355), (17, 13, 4, 355), (17, 13, 5, 355), (17, 13, 6, 355),
   (17, 13, 7, 355), (17, 13, 8, 355), (17, 13, 9, 355), (17, 13, 10, 355), (17, 13, 11, 355),
   (17, 13, 12, 225), (17, 14, 0, 232), (17, 14, 1, 232), (17, 14, 2, 232), (17, 14, 3, 232),
   (17, 14, 4, 232), (17, 14, 5, 232), (17, 14, 6, 232), (17, 14, 7, 232), (17, 14, 8, 232),
   (17, 14, 9, 232), (17, 14, 10, 232), (17, 14, 11, 232), (17, 14, 12, 187), (17, 14, 13, 99),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 70), (17, 15, 11, 61), (17, 15, 12, 46), (17, 15, 13, 22)]

theorem tableRppW_17_19_8_pass :
    ∀ e ∈ tableRppW_17_19_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 39/16`, `M = 2048`. -/
def tableRppW_17_39_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1093), (17, 3, 1, 1093),
   (17, 3, 2, 787), (17, 4, 0, 1118), (17, 4, 1, 1118), (17, 4, 2, 1118), (17, 4, 3, 837),
   (17, 5, 0, 1111), (17, 5, 1, 1111), (17, 5, 2, 1111), (17, 5, 3, 1111), (17, 5, 4, 862),
   (17, 6, 0, 1072), (17, 6, 1, 1072), (17, 6, 2, 1072), (17, 6, 3, 1072), (17, 6, 4, 1072),
   (17, 6, 5, 855), (17, 7, 0, 1010), (17, 7, 1, 1010), (17, 7, 2, 1010), (17, 7, 3, 1010),
   (17, 7, 4, 1010), (17, 7, 5, 1010), (17, 7, 6, 816), (17, 8, 0, 928), (17, 8, 1, 928),
   (17, 8, 2, 928), (17, 8, 3, 928), (17, 8, 4, 928), (17, 8, 5, 928), (17, 8, 6, 928),
   (17, 8, 7, 754), (17, 9, 0, 831), (17, 9, 1, 831), (17, 9, 2, 831), (17, 9, 3, 831),
   (17, 9, 4, 831), (17, 9, 5, 831), (17, 9, 6, 831), (17, 9, 7, 831), (17, 9, 8, 672),
   (17, 10, 0, 721), (17, 10, 1, 721), (17, 10, 2, 721), (17, 10, 3, 721), (17, 10, 4, 721),
   (17, 10, 5, 721), (17, 10, 6, 721), (17, 10, 7, 721), (17, 10, 8, 721), (17, 10, 9, 575),
   (17, 11, 0, 603), (17, 11, 1, 603), (17, 11, 2, 603), (17, 11, 3, 603), (17, 11, 4, 603),
   (17, 11, 5, 603), (17, 11, 6, 603), (17, 11, 7, 603), (17, 11, 8, 603), (17, 11, 9, 603),
   (17, 11, 10, 465), (17, 12, 0, 479), (17, 12, 1, 479), (17, 12, 2, 479), (17, 12, 3, 479),
   (17, 12, 4, 479), (17, 12, 5, 479), (17, 12, 6, 479), (17, 12, 7, 479), (17, 12, 8, 479),
   (17, 12, 9, 479), (17, 12, 10, 479), (17, 12, 11, 347), (17, 13, 0, 353), (17, 13, 1, 353),
   (17, 13, 2, 353), (17, 13, 3, 353), (17, 13, 4, 353), (17, 13, 5, 353), (17, 13, 6, 353),
   (17, 13, 7, 353), (17, 13, 8, 353), (17, 13, 9, 353), (17, 13, 10, 353), (17, 13, 11, 353),
   (17, 13, 12, 223), (17, 14, 0, 231), (17, 14, 1, 231), (17, 14, 2, 231), (17, 14, 3, 231),
   (17, 14, 4, 231), (17, 14, 5, 231), (17, 14, 6, 231), (17, 14, 7, 231), (17, 14, 8, 231),
   (17, 14, 9, 231), (17, 14, 10, 231), (17, 14, 11, 231), (17, 14, 12, 186), (17, 14, 13, 97),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 69), (17, 15, 11, 60), (17, 15, 12, 45), (17, 15, 13, 21)]

theorem tableRppW_17_39_16_pass :
    ∀ e ∈ tableRppW_17_39_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 5/2`, `M = 2048`. -/
def tableRppW_17_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1093), (17, 3, 1, 1093),
   (17, 3, 2, 787), (17, 4, 0, 1116), (17, 4, 1, 1116), (17, 4, 2, 1116), (17, 4, 3, 837),
   (17, 5, 0, 1108), (17, 5, 1, 1108), (17, 5, 2, 1108), (17, 5, 3, 1108), (17, 5, 4, 860),
   (17, 6, 0, 1070), (17, 6, 1, 1070), (17, 6, 2, 1070), (17, 6, 3, 1070), (17, 6, 4, 1070),
   (17, 6, 5, 852), (17, 7, 0, 1008), (17, 7, 1, 1008), (17, 7, 2, 1008), (17, 7, 3, 1008),
   (17, 7, 4, 1008), (17, 7, 5, 1008), (17, 7, 6, 814), (17, 8, 0, 926), (17, 8, 1, 926),
   (17, 8, 2, 926), (17, 8, 3, 926), (17, 8, 4, 926), (17, 8, 5, 926), (17, 8, 6, 926),
   (17, 8, 7, 752), (17, 9, 0, 829), (17, 9, 1, 829), (17, 9, 2, 829), (17, 9, 3, 829),
   (17, 9, 4, 829), (17, 9, 5, 829), (17, 9, 6, 829), (17, 9, 7, 829), (17, 9, 8, 670),
   (17, 10, 0, 719), (17, 10, 1, 719), (17, 10, 2, 719), (17, 10, 3, 719), (17, 10, 4, 719),
   (17, 10, 5, 719), (17, 10, 6, 719), (17, 10, 7, 719), (17, 10, 8, 719), (17, 10, 9, 573),
   (17, 11, 0, 601), (17, 11, 1, 601), (17, 11, 2, 601), (17, 11, 3, 601), (17, 11, 4, 601),
   (17, 11, 5, 601), (17, 11, 6, 601), (17, 11, 7, 601), (17, 11, 8, 601), (17, 11, 9, 601),
   (17, 11, 10, 463), (17, 12, 0, 478), (17, 12, 1, 478), (17, 12, 2, 478), (17, 12, 3, 478),
   (17, 12, 4, 478), (17, 12, 5, 478), (17, 12, 6, 478), (17, 12, 7, 478), (17, 12, 8, 478),
   (17, 12, 9, 478), (17, 12, 10, 478), (17, 12, 11, 345), (17, 13, 0, 352), (17, 13, 1, 352),
   (17, 13, 2, 352), (17, 13, 3, 352), (17, 13, 4, 352), (17, 13, 5, 352), (17, 13, 6, 352),
   (17, 13, 7, 352), (17, 13, 8, 352), (17, 13, 9, 352), (17, 13, 10, 352), (17, 13, 11, 352),
   (17, 13, 12, 222), (17, 14, 0, 229), (17, 14, 1, 229), (17, 14, 2, 229), (17, 14, 3, 229),
   (17, 14, 4, 229), (17, 14, 5, 229), (17, 14, 6, 229), (17, 14, 7, 229), (17, 14, 8, 229),
   (17, 14, 9, 229), (17, 14, 10, 229), (17, 14, 11, 229), (17, 14, 12, 184), (17, 14, 13, 96),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 68), (17, 15, 11, 59), (17, 15, 12, 44), (17, 15, 13, 20)]

theorem tableRppW_17_5_2_pass :
    ∀ e ∈ tableRppW_17_5_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 41/16`, `M = 2048`. -/
def tableRppW_17_41_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1092), (17, 3, 1, 1092),
   (17, 3, 2, 787), (17, 4, 0, 1113), (17, 4, 1, 1113), (17, 4, 2, 1113), (17, 4, 3, 836),
   (17, 5, 0, 1106), (17, 5, 1, 1106), (17, 5, 2, 1106), (17, 5, 3, 1106), (17, 5, 4, 857),
   (17, 6, 0, 1068), (17, 6, 1, 1068), (17, 6, 2, 1068), (17, 6, 3, 1068), (17, 6, 4, 1068),
   (17, 6, 5, 850), (17, 7, 0, 1005), (17, 7, 1, 1005), (17, 7, 2, 1005), (17, 7, 3, 1005),
   (17, 7, 4, 1005), (17, 7, 5, 1005), (17, 7, 6, 812), (17, 8, 0, 924), (17, 8, 1, 924),
   (17, 8, 2, 924), (17, 8, 3, 924), (17, 8, 4, 924), (17, 8, 5, 924), (17, 8, 6, 924),
   (17, 8, 7, 749), (17, 9, 0, 826), (17, 9, 1, 826), (17, 9, 2, 826), (17, 9, 3, 826),
   (17, 9, 4, 826), (17, 9, 5, 826), (17, 9, 6, 826), (17, 9, 7, 826), (17, 9, 8, 668),
   (17, 10, 0, 717), (17, 10, 1, 717), (17, 10, 2, 717), (17, 10, 3, 717), (17, 10, 4, 717),
   (17, 10, 5, 717), (17, 10, 6, 717), (17, 10, 7, 717), (17, 10, 8, 717), (17, 10, 9, 570),
   (17, 11, 0, 600), (17, 11, 1, 600), (17, 11, 2, 600), (17, 11, 3, 600), (17, 11, 4, 600),
   (17, 11, 5, 600), (17, 11, 6, 600), (17, 11, 7, 600), (17, 11, 8, 600), (17, 11, 9, 600),
   (17, 11, 10, 461), (17, 12, 0, 476), (17, 12, 1, 476), (17, 12, 2, 476), (17, 12, 3, 476),
   (17, 12, 4, 476), (17, 12, 5, 476), (17, 12, 6, 476), (17, 12, 7, 476), (17, 12, 8, 476),
   (17, 12, 9, 476), (17, 12, 10, 476), (17, 12, 11, 344), (17, 13, 0, 351), (17, 13, 1, 351),
   (17, 13, 2, 351), (17, 13, 3, 351), (17, 13, 4, 351), (17, 13, 5, 351), (17, 13, 6, 351),
   (17, 13, 7, 351), (17, 13, 8, 351), (17, 13, 9, 351), (17, 13, 10, 351), (17, 13, 11, 351),
   (17, 13, 12, 220), (17, 14, 0, 228), (17, 14, 1, 228), (17, 14, 2, 228), (17, 14, 3, 228),
   (17, 14, 4, 228), (17, 14, 5, 228), (17, 14, 6, 228), (17, 14, 7, 228), (17, 14, 8, 228),
   (17, 14, 9, 228), (17, 14, 10, 228), (17, 14, 11, 228), (17, 14, 12, 183), (17, 14, 13, 95),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 75),
   (17, 15, 10, 68), (17, 15, 11, 58), (17, 15, 12, 43), (17, 15, 13, 19)]

theorem tableRppW_17_41_16_pass :
    ∀ e ∈ tableRppW_17_41_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((41 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 21/8`, `M = 2048`. -/
def tableRppW_17_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1092), (17, 3, 1, 1092),
   (17, 3, 2, 787), (17, 4, 0, 1111), (17, 4, 1, 1111), (17, 4, 2, 1111), (17, 4, 3, 836),
   (17, 5, 0, 1104), (17, 5, 1, 1104), (17, 5, 2, 1104), (17, 5, 3, 1104), (17, 5, 4, 855),
   (17, 6, 0, 1066), (17, 6, 1, 1066), (17, 6, 2, 1066), (17, 6, 3, 1066), (17, 6, 4, 1066),
   (17, 6, 5, 848), (17, 7, 0, 1003), (17, 7, 1, 1003), (17, 7, 2, 1003), (17, 7, 3, 1003),
   (17, 7, 4, 1003), (17, 7, 5, 1003), (17, 7, 6, 810), (17, 8, 0, 921), (17, 8, 1, 921),
   (17, 8, 2, 921), (17, 8, 3, 921), (17, 8, 4, 921), (17, 8, 5, 921), (17, 8, 6, 921),
   (17, 8, 7, 747), (17, 9, 0, 824), (17, 9, 1, 824), (17, 9, 2, 824), (17, 9, 3, 824),
   (17, 9, 4, 824), (17, 9, 5, 824), (17, 9, 6, 824), (17, 9, 7, 824), (17, 9, 8, 665),
   (17, 10, 0, 715), (17, 10, 1, 715), (17, 10, 2, 715), (17, 10, 3, 715), (17, 10, 4, 715),
   (17, 10, 5, 715), (17, 10, 6, 715), (17, 10, 7, 715), (17, 10, 8, 715), (17, 10, 9, 568),
   (17, 11, 0, 598), (17, 11, 1, 598), (17, 11, 2, 598), (17, 11, 3, 598), (17, 11, 4, 598),
   (17, 11, 5, 598), (17, 11, 6, 598), (17, 11, 7, 598), (17, 11, 8, 598), (17, 11, 9, 598),
   (17, 11, 10, 459), (17, 12, 0, 474), (17, 12, 1, 474), (17, 12, 2, 474), (17, 12, 3, 474),
   (17, 12, 4, 474), (17, 12, 5, 474), (17, 12, 6, 474), (17, 12, 7, 474), (17, 12, 8, 474),
   (17, 12, 9, 474), (17, 12, 10, 474), (17, 12, 11, 342), (17, 13, 0, 349), (17, 13, 1, 349),
   (17, 13, 2, 349), (17, 13, 3, 349), (17, 13, 4, 349), (17, 13, 5, 349), (17, 13, 6, 349),
   (17, 13, 7, 349), (17, 13, 8, 349), (17, 13, 9, 349), (17, 13, 10, 349), (17, 13, 11, 349),
   (17, 13, 12, 218), (17, 14, 0, 227), (17, 14, 1, 227), (17, 14, 2, 227), (17, 14, 3, 227),
   (17, 14, 4, 227), (17, 14, 5, 227), (17, 14, 6, 227), (17, 14, 7, 227), (17, 14, 8, 227),
   (17, 14, 9, 227), (17, 14, 10, 227), (17, 14, 11, 227), (17, 14, 12, 182), (17, 14, 13, 93),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 74),
   (17, 15, 10, 67), (17, 15, 11, 57), (17, 15, 12, 42), (17, 15, 13, 18)]

theorem tableRppW_17_21_8_pass :
    ∀ e ∈ tableRppW_17_21_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 43/16`, `M = 2048`. -/
def tableRppW_17_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1091), (17, 3, 1, 1091),
   (17, 3, 2, 787), (17, 4, 0, 1109), (17, 4, 1, 1109), (17, 4, 2, 1109), (17, 4, 3, 835),
   (17, 5, 0, 1102), (17, 5, 1, 1102), (17, 5, 2, 1102), (17, 5, 3, 1102), (17, 5, 4, 853),
   (17, 6, 0, 1063), (17, 6, 1, 1063), (17, 6, 2, 1063), (17, 6, 3, 1063), (17, 6, 4, 1063),
   (17, 6, 5, 846), (17, 7, 0, 1001), (17, 7, 1, 1001), (17, 7, 2, 1001), (17, 7, 3, 1001),
   (17, 7, 4, 1001), (17, 7, 5, 1001), (17, 7, 6, 807), (17, 8, 0, 919), (17, 8, 1, 919),
   (17, 8, 2, 919), (17, 8, 3, 919), (17, 8, 4, 919), (17, 8, 5, 919), (17, 8, 6, 919),
   (17, 8, 7, 745), (17, 9, 0, 822), (17, 9, 1, 822), (17, 9, 2, 822), (17, 9, 3, 822),
   (17, 9, 4, 822), (17, 9, 5, 822), (17, 9, 6, 822), (17, 9, 7, 822), (17, 9, 8, 663),
   (17, 10, 0, 714), (17, 10, 1, 714), (17, 10, 2, 714), (17, 10, 3, 714), (17, 10, 4, 714),
   (17, 10, 5, 714), (17, 10, 6, 714), (17, 10, 7, 714), (17, 10, 8, 714), (17, 10, 9, 566),
   (17, 11, 0, 596), (17, 11, 1, 596), (17, 11, 2, 596), (17, 11, 3, 596), (17, 11, 4, 596),
   (17, 11, 5, 596), (17, 11, 6, 596), (17, 11, 7, 596), (17, 11, 8, 596), (17, 11, 9, 596),
   (17, 11, 10, 458), (17, 12, 0, 473), (17, 12, 1, 473), (17, 12, 2, 473), (17, 12, 3, 473),
   (17, 12, 4, 473), (17, 12, 5, 473), (17, 12, 6, 473), (17, 12, 7, 473), (17, 12, 8, 473),
   (17, 12, 9, 473), (17, 12, 10, 473), (17, 12, 11, 340), (17, 13, 0, 348), (17, 13, 1, 348),
   (17, 13, 2, 348), (17, 13, 3, 348), (17, 13, 4, 348), (17, 13, 5, 348), (17, 13, 6, 348),
   (17, 13, 7, 348), (17, 13, 8, 348), (17, 13, 9, 348), (17, 13, 10, 348), (17, 13, 11, 348),
   (17, 13, 12, 217), (17, 14, 0, 226), (17, 14, 1, 226), (17, 14, 2, 226), (17, 14, 3, 226),
   (17, 14, 4, 226), (17, 14, 5, 226), (17, 14, 6, 226), (17, 14, 7, 226), (17, 14, 8, 226),
   (17, 14, 9, 226), (17, 14, 10, 226), (17, 14, 11, 226), (17, 14, 12, 181), (17, 14, 13, 92),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 73),
   (17, 15, 10, 66), (17, 15, 11, 56), (17, 15, 12, 41), (17, 15, 13, 17)]

theorem tableRppW_17_43_16_pass :
    ∀ e ∈ tableRppW_17_43_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 11/4`, `M = 2048`. -/
def tableRppW_17_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1091), (17, 3, 1, 1091),
   (17, 3, 2, 787), (17, 4, 0, 1107), (17, 4, 1, 1107), (17, 4, 2, 1107), (17, 4, 3, 835),
   (17, 5, 0, 1099), (17, 5, 1, 1099), (17, 5, 2, 1099), (17, 5, 3, 1099), (17, 5, 4, 851),
   (17, 6, 0, 1061), (17, 6, 1, 1061), (17, 6, 2, 1061), (17, 6, 3, 1061), (17, 6, 4, 1061),
   (17, 6, 5, 843), (17, 7, 0, 999), (17, 7, 1, 999), (17, 7, 2, 999), (17, 7, 3, 999),
   (17, 7, 4, 999), (17, 7, 5, 999), (17, 7, 6, 805), (17, 8, 0, 917), (17, 8, 1, 917),
   (17, 8, 2, 917), (17, 8, 3, 917), (17, 8, 4, 917), (17, 8, 5, 917), (17, 8, 6, 917),
   (17, 8, 7, 743), (17, 9, 0, 820), (17, 9, 1, 820), (17, 9, 2, 820), (17, 9, 3, 820),
   (17, 9, 4, 820), (17, 9, 5, 820), (17, 9, 6, 820), (17, 9, 7, 820), (17, 9, 8, 661),
   (17, 10, 0, 712), (17, 10, 1, 712), (17, 10, 2, 712), (17, 10, 3, 712), (17, 10, 4, 712),
   (17, 10, 5, 712), (17, 10, 6, 712), (17, 10, 7, 712), (17, 10, 8, 712), (17, 10, 9, 564),
   (17, 11, 0, 594), (17, 11, 1, 594), (17, 11, 2, 594), (17, 11, 3, 594), (17, 11, 4, 594),
   (17, 11, 5, 594), (17, 11, 6, 594), (17, 11, 7, 594), (17, 11, 8, 594), (17, 11, 9, 594),
   (17, 11, 10, 456), (17, 12, 0, 471), (17, 12, 1, 471), (17, 12, 2, 471), (17, 12, 3, 471),
   (17, 12, 4, 471), (17, 12, 5, 471), (17, 12, 6, 471), (17, 12, 7, 471), (17, 12, 8, 471),
   (17, 12, 9, 471), (17, 12, 10, 471), (17, 12, 11, 338), (17, 13, 0, 346), (17, 13, 1, 346),
   (17, 13, 2, 346), (17, 13, 3, 346), (17, 13, 4, 346), (17, 13, 5, 346), (17, 13, 6, 346),
   (17, 13, 7, 346), (17, 13, 8, 346), (17, 13, 9, 346), (17, 13, 10, 346), (17, 13, 11, 346),
   (17, 13, 12, 215), (17, 14, 0, 225), (17, 14, 1, 225), (17, 14, 2, 225), (17, 14, 3, 225),
   (17, 14, 4, 225), (17, 14, 5, 225), (17, 14, 6, 225), (17, 14, 7, 225), (17, 14, 8, 225),
   (17, 14, 9, 225), (17, 14, 10, 225), (17, 14, 11, 225), (17, 14, 12, 179), (17, 14, 13, 90),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 72),
   (17, 15, 10, 65), (17, 15, 11, 55), (17, 15, 12, 40), (17, 15, 13, 16)]

theorem tableRppW_17_11_4_pass :
    ∀ e ∈ tableRppW_17_11_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 45/16`, `M = 2048`. -/
def tableRppW_17_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1091), (17, 3, 1, 1091),
   (17, 3, 2, 787), (17, 4, 0, 1105), (17, 4, 1, 1105), (17, 4, 2, 1105), (17, 4, 3, 835),
   (17, 5, 0, 1097), (17, 5, 1, 1097), (17, 5, 2, 1097), (17, 5, 3, 1097), (17, 5, 4, 849),
   (17, 6, 0, 1059), (17, 6, 1, 1059), (17, 6, 2, 1059), (17, 6, 3, 1059), (17, 6, 4, 1059),
   (17, 6, 5, 841), (17, 7, 0, 997), (17, 7, 1, 997), (17, 7, 2, 997), (17, 7, 3, 997),
   (17, 7, 4, 997), (17, 7, 5, 997), (17, 7, 6, 803), (17, 8, 0, 915), (17, 8, 1, 915),
   (17, 8, 2, 915), (17, 8, 3, 915), (17, 8, 4, 915), (17, 8, 5, 915), (17, 8, 6, 915),
   (17, 8, 7, 741), (17, 9, 0, 818), (17, 9, 1, 818), (17, 9, 2, 818), (17, 9, 3, 818),
   (17, 9, 4, 818), (17, 9, 5, 818), (17, 9, 6, 818), (17, 9, 7, 818), (17, 9, 8, 659),
   (17, 10, 0, 710), (17, 10, 1, 710), (17, 10, 2, 710), (17, 10, 3, 710), (17, 10, 4, 710),
   (17, 10, 5, 710), (17, 10, 6, 710), (17, 10, 7, 710), (17, 10, 8, 710), (17, 10, 9, 562),
   (17, 11, 0, 593), (17, 11, 1, 593), (17, 11, 2, 593), (17, 11, 3, 593), (17, 11, 4, 593),
   (17, 11, 5, 593), (17, 11, 6, 593), (17, 11, 7, 593), (17, 11, 8, 593), (17, 11, 9, 593),
   (17, 11, 10, 454), (17, 12, 0, 470), (17, 12, 1, 470), (17, 12, 2, 470), (17, 12, 3, 470),
   (17, 12, 4, 470), (17, 12, 5, 470), (17, 12, 6, 470), (17, 12, 7, 470), (17, 12, 8, 470),
   (17, 12, 9, 470), (17, 12, 10, 470), (17, 12, 11, 337), (17, 13, 0, 345), (17, 13, 1, 345),
   (17, 13, 2, 345), (17, 13, 3, 345), (17, 13, 4, 345), (17, 13, 5, 345), (17, 13, 6, 345),
   (17, 13, 7, 345), (17, 13, 8, 345), (17, 13, 9, 345), (17, 13, 10, 345), (17, 13, 11, 345),
   (17, 13, 12, 214), (17, 14, 0, 224), (17, 14, 1, 224), (17, 14, 2, 224), (17, 14, 3, 224),
   (17, 14, 4, 224), (17, 14, 5, 224), (17, 14, 6, 224), (17, 14, 7, 224), (17, 14, 8, 224),
   (17, 14, 9, 224), (17, 14, 10, 224), (17, 14, 11, 224), (17, 14, 12, 178), (17, 14, 13, 89),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 71),
   (17, 15, 10, 64), (17, 15, 11, 54), (17, 15, 12, 39), (17, 15, 13, 15)]

theorem tableRppW_17_45_16_pass :
    ∀ e ∈ tableRppW_17_45_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 23/8`, `M = 2048`. -/
def tableRppW_17_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1103), (17, 4, 1, 1103), (17, 4, 2, 1103), (17, 4, 3, 834),
   (17, 5, 0, 1095), (17, 5, 1, 1095), (17, 5, 2, 1095), (17, 5, 3, 1095), (17, 5, 4, 847),
   (17, 6, 0, 1057), (17, 6, 1, 1057), (17, 6, 2, 1057), (17, 6, 3, 1057), (17, 6, 4, 1057),
   (17, 6, 5, 839), (17, 7, 0, 995), (17, 7, 1, 995), (17, 7, 2, 995), (17, 7, 3, 995),
   (17, 7, 4, 995), (17, 7, 5, 995), (17, 7, 6, 801), (17, 8, 0, 913), (17, 8, 1, 913),
   (17, 8, 2, 913), (17, 8, 3, 913), (17, 8, 4, 913), (17, 8, 5, 913), (17, 8, 6, 913),
   (17, 8, 7, 739), (17, 9, 0, 817), (17, 9, 1, 817), (17, 9, 2, 817), (17, 9, 3, 817),
   (17, 9, 4, 817), (17, 9, 5, 817), (17, 9, 6, 817), (17, 9, 7, 817), (17, 9, 8, 657),
   (17, 10, 0, 708), (17, 10, 1, 708), (17, 10, 2, 708), (17, 10, 3, 708), (17, 10, 4, 708),
   (17, 10, 5, 708), (17, 10, 6, 708), (17, 10, 7, 708), (17, 10, 8, 708), (17, 10, 9, 561),
   (17, 11, 0, 591), (17, 11, 1, 591), (17, 11, 2, 591), (17, 11, 3, 591), (17, 11, 4, 591),
   (17, 11, 5, 591), (17, 11, 6, 591), (17, 11, 7, 591), (17, 11, 8, 591), (17, 11, 9, 591),
   (17, 11, 10, 452), (17, 12, 0, 468), (17, 12, 1, 468), (17, 12, 2, 468), (17, 12, 3, 468),
   (17, 12, 4, 468), (17, 12, 5, 468), (17, 12, 6, 468), (17, 12, 7, 468), (17, 12, 8, 468),
   (17, 12, 9, 468), (17, 12, 10, 468), (17, 12, 11, 335), (17, 13, 0, 344), (17, 13, 1, 344),
   (17, 13, 2, 344), (17, 13, 3, 344), (17, 13, 4, 344), (17, 13, 5, 344), (17, 13, 6, 344),
   (17, 13, 7, 344), (17, 13, 8, 344), (17, 13, 9, 344), (17, 13, 10, 344), (17, 13, 11, 344),
   (17, 13, 12, 212), (17, 14, 0, 223), (17, 14, 1, 223), (17, 14, 2, 223), (17, 14, 3, 223),
   (17, 14, 4, 223), (17, 14, 5, 223), (17, 14, 6, 223), (17, 14, 7, 223), (17, 14, 8, 223),
   (17, 14, 9, 223), (17, 14, 10, 223), (17, 14, 11, 223), (17, 14, 12, 177), (17, 14, 13, 88),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 70),
   (17, 15, 10, 63), (17, 15, 11, 53), (17, 15, 12, 38), (17, 15, 13, 14)]

theorem tableRppW_17_23_8_pass :
    ∀ e ∈ tableRppW_17_23_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 47/16`, `M = 2048`. -/
def tableRppW_17_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1102), (17, 4, 1, 1102), (17, 4, 2, 1102), (17, 4, 3, 834),
   (17, 5, 0, 1093), (17, 5, 1, 1093), (17, 5, 2, 1093), (17, 5, 3, 1093), (17, 5, 4, 846),
   (17, 6, 0, 1055), (17, 6, 1, 1055), (17, 6, 2, 1055), (17, 6, 3, 1055), (17, 6, 4, 1055),
   (17, 6, 5, 837), (17, 7, 0, 993), (17, 7, 1, 993), (17, 7, 2, 993), (17, 7, 3, 993),
   (17, 7, 4, 993), (17, 7, 5, 993), (17, 7, 6, 799), (17, 8, 0, 911), (17, 8, 1, 911),
   (17, 8, 2, 911), (17, 8, 3, 911), (17, 8, 4, 911), (17, 8, 5, 911), (17, 8, 6, 911),
   (17, 8, 7, 737), (17, 9, 0, 815), (17, 9, 1, 815), (17, 9, 2, 815), (17, 9, 3, 815),
   (17, 9, 4, 815), (17, 9, 5, 815), (17, 9, 6, 815), (17, 9, 7, 815), (17, 9, 8, 655),
   (17, 10, 0, 706), (17, 10, 1, 706), (17, 10, 2, 706), (17, 10, 3, 706), (17, 10, 4, 706),
   (17, 10, 5, 706), (17, 10, 6, 706), (17, 10, 7, 706), (17, 10, 8, 706), (17, 10, 9, 559),
   (17, 11, 0, 589), (17, 11, 1, 589), (17, 11, 2, 589), (17, 11, 3, 589), (17, 11, 4, 589),
   (17, 11, 5, 589), (17, 11, 6, 589), (17, 11, 7, 589), (17, 11, 8, 589), (17, 11, 9, 589),
   (17, 11, 10, 450), (17, 12, 0, 467), (17, 12, 1, 467), (17, 12, 2, 467), (17, 12, 3, 467),
   (17, 12, 4, 467), (17, 12, 5, 467), (17, 12, 6, 467), (17, 12, 7, 467), (17, 12, 8, 467),
   (17, 12, 9, 467), (17, 12, 10, 467), (17, 12, 11, 333), (17, 13, 0, 343), (17, 13, 1, 343),
   (17, 13, 2, 343), (17, 13, 3, 343), (17, 13, 4, 343), (17, 13, 5, 343), (17, 13, 6, 343),
   (17, 13, 7, 343), (17, 13, 8, 343), (17, 13, 9, 343), (17, 13, 10, 343), (17, 13, 11, 343),
   (17, 13, 12, 211), (17, 14, 0, 222), (17, 14, 1, 222), (17, 14, 2, 222), (17, 14, 3, 222),
   (17, 14, 4, 222), (17, 14, 5, 222), (17, 14, 6, 222), (17, 14, 7, 222), (17, 14, 8, 222),
   (17, 14, 9, 222), (17, 14, 10, 222), (17, 14, 11, 222), (17, 14, 12, 176), (17, 14, 13, 87),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 75), (17, 15, 9, 70),
   (17, 15, 10, 63), (17, 15, 11, 52), (17, 15, 12, 38), (17, 15, 13, 13)]

theorem tableRppW_17_47_16_pass :
    ∀ e ∈ tableRppW_17_47_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 3/1`, `M = 2048`. -/
def tableRppW_17_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1100), (17, 4, 1, 1100), (17, 4, 2, 1100), (17, 4, 3, 834),
   (17, 5, 0, 1091), (17, 5, 1, 1091), (17, 5, 2, 1091), (17, 5, 3, 1091), (17, 5, 4, 844),
   (17, 6, 0, 1053), (17, 6, 1, 1053), (17, 6, 2, 1053), (17, 6, 3, 1053), (17, 6, 4, 1053),
   (17, 6, 5, 835), (17, 7, 0, 991), (17, 7, 1, 991), (17, 7, 2, 991), (17, 7, 3, 991),
   (17, 7, 4, 991), (17, 7, 5, 991), (17, 7, 6, 797), (17, 8, 0, 909), (17, 8, 1, 909),
   (17, 8, 2, 909), (17, 8, 3, 909), (17, 8, 4, 909), (17, 8, 5, 909), (17, 8, 6, 909),
   (17, 8, 7, 735), (17, 9, 0, 813), (17, 9, 1, 813), (17, 9, 2, 813), (17, 9, 3, 813),
   (17, 9, 4, 813), (17, 9, 5, 813), (17, 9, 6, 813), (17, 9, 7, 813), (17, 9, 8, 653),
   (17, 10, 0, 705), (17, 10, 1, 705), (17, 10, 2, 705), (17, 10, 3, 705), (17, 10, 4, 705),
   (17, 10, 5, 705), (17, 10, 6, 705), (17, 10, 7, 705), (17, 10, 8, 705), (17, 10, 9, 557),
   (17, 11, 0, 588), (17, 11, 1, 588), (17, 11, 2, 588), (17, 11, 3, 588), (17, 11, 4, 588),
   (17, 11, 5, 588), (17, 11, 6, 588), (17, 11, 7, 588), (17, 11, 8, 588), (17, 11, 9, 588),
   (17, 11, 10, 449), (17, 12, 0, 465), (17, 12, 1, 465), (17, 12, 2, 465), (17, 12, 3, 465),
   (17, 12, 4, 465), (17, 12, 5, 465), (17, 12, 6, 465), (17, 12, 7, 465), (17, 12, 8, 465),
   (17, 12, 9, 465), (17, 12, 10, 465), (17, 12, 11, 332), (17, 13, 0, 342), (17, 13, 1, 342),
   (17, 13, 2, 342), (17, 13, 3, 342), (17, 13, 4, 342), (17, 13, 5, 342), (17, 13, 6, 342),
   (17, 13, 7, 342), (17, 13, 8, 342), (17, 13, 9, 342), (17, 13, 10, 342), (17, 13, 11, 342),
   (17, 13, 12, 209), (17, 14, 0, 221), (17, 14, 1, 221), (17, 14, 2, 221), (17, 14, 3, 221),
   (17, 14, 4, 221), (17, 14, 5, 221), (17, 14, 6, 221), (17, 14, 7, 221), (17, 14, 8, 221),
   (17, 14, 9, 221), (17, 14, 10, 221), (17, 14, 11, 221), (17, 14, 12, 175), (17, 14, 13, 86),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 74), (17, 15, 9, 69),
   (17, 15, 10, 62), (17, 15, 11, 52), (17, 15, 12, 37), (17, 15, 13, 13)]

theorem tableRppW_17_3_1_pass :
    ∀ e ∈ tableRppW_17_3_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((3 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 49/16`, `M = 2048`. -/
def tableRppW_17_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1099), (17, 4, 1, 1099), (17, 4, 2, 1099), (17, 4, 3, 834),
   (17, 5, 0, 1089), (17, 5, 1, 1089), (17, 5, 2, 1089), (17, 5, 3, 1089), (17, 5, 4, 843),
   (17, 6, 0, 1051), (17, 6, 1, 1051), (17, 6, 2, 1051), (17, 6, 3, 1051), (17, 6, 4, 1051),
   (17, 6, 5, 833), (17, 7, 0, 989), (17, 7, 1, 989), (17, 7, 2, 989), (17, 7, 3, 989),
   (17, 7, 4, 989), (17, 7, 5, 989), (17, 7, 6, 795), (17, 8, 0, 908), (17, 8, 1, 908),
   (17, 8, 2, 908), (17, 8, 3, 908), (17, 8, 4, 908), (17, 8, 5, 908), (17, 8, 6, 908),
   (17, 8, 7, 733), (17, 9, 0, 811), (17, 9, 1, 811), (17, 9, 2, 811), (17, 9, 3, 811),
   (17, 9, 4, 811), (17, 9, 5, 811), (17, 9, 6, 811), (17, 9, 7, 811), (17, 9, 8, 652),
   (17, 10, 0, 703), (17, 10, 1, 703), (17, 10, 2, 703), (17, 10, 3, 703), (17, 10, 4, 703),
   (17, 10, 5, 703), (17, 10, 6, 703), (17, 10, 7, 703), (17, 10, 8, 703), (17, 10, 9, 555),
   (17, 11, 0, 586), (17, 11, 1, 586), (17, 11, 2, 586), (17, 11, 3, 586), (17, 11, 4, 586),
   (17, 11, 5, 586), (17, 11, 6, 586), (17, 11, 7, 586), (17, 11, 8, 586), (17, 11, 9, 586),
   (17, 11, 10, 447), (17, 12, 0, 464), (17, 12, 1, 464), (17, 12, 2, 464), (17, 12, 3, 464),
   (17, 12, 4, 464), (17, 12, 5, 464), (17, 12, 6, 464), (17, 12, 7, 464), (17, 12, 8, 464),
   (17, 12, 9, 464), (17, 12, 10, 464), (17, 12, 11, 330), (17, 13, 0, 340), (17, 13, 1, 340),
   (17, 13, 2, 340), (17, 13, 3, 340), (17, 13, 4, 340), (17, 13, 5, 340), (17, 13, 6, 340),
   (17, 13, 7, 340), (17, 13, 8, 340), (17, 13, 9, 340), (17, 13, 10, 340), (17, 13, 11, 340),
   (17, 13, 12, 208), (17, 14, 0, 220), (17, 14, 1, 220), (17, 14, 2, 220), (17, 14, 3, 220),
   (17, 14, 4, 220), (17, 14, 5, 220), (17, 14, 6, 220), (17, 14, 7, 220), (17, 14, 8, 220),
   (17, 14, 9, 220), (17, 14, 10, 220), (17, 14, 11, 220), (17, 14, 12, 174), (17, 14, 13, 84),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 74), (17, 15, 9, 68),
   (17, 15, 10, 61), (17, 15, 11, 51), (17, 15, 12, 36), (17, 15, 13, 12)]

theorem tableRppW_17_49_16_pass :
    ∀ e ∈ tableRppW_17_49_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 25/8`, `M = 2048`. -/
def tableRppW_17_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1098), (17, 4, 1, 1098), (17, 4, 2, 1098), (17, 4, 3, 834),
   (17, 5, 0, 1087), (17, 5, 1, 1087), (17, 5, 2, 1087), (17, 5, 3, 1087), (17, 5, 4, 842),
   (17, 6, 0, 1049), (17, 6, 1, 1049), (17, 6, 2, 1049), (17, 6, 3, 1049), (17, 6, 4, 1049),
   (17, 6, 5, 831), (17, 7, 0, 987), (17, 7, 1, 987), (17, 7, 2, 987), (17, 7, 3, 987),
   (17, 7, 4, 987), (17, 7, 5, 987), (17, 7, 6, 793), (17, 8, 0, 906), (17, 8, 1, 906),
   (17, 8, 2, 906), (17, 8, 3, 906), (17, 8, 4, 906), (17, 8, 5, 906), (17, 8, 6, 906),
   (17, 8, 7, 731), (17, 9, 0, 809), (17, 9, 1, 809), (17, 9, 2, 809), (17, 9, 3, 809),
   (17, 9, 4, 809), (17, 9, 5, 809), (17, 9, 6, 809), (17, 9, 7, 809), (17, 9, 8, 650),
   (17, 10, 0, 701), (17, 10, 1, 701), (17, 10, 2, 701), (17, 10, 3, 701), (17, 10, 4, 701),
   (17, 10, 5, 701), (17, 10, 6, 701), (17, 10, 7, 701), (17, 10, 8, 701), (17, 10, 9, 553),
   (17, 11, 0, 585), (17, 11, 1, 585), (17, 11, 2, 585), (17, 11, 3, 585), (17, 11, 4, 585),
   (17, 11, 5, 585), (17, 11, 6, 585), (17, 11, 7, 585), (17, 11, 8, 585), (17, 11, 9, 585),
   (17, 11, 10, 445), (17, 12, 0, 463), (17, 12, 1, 463), (17, 12, 2, 463), (17, 12, 3, 463),
   (17, 12, 4, 463), (17, 12, 5, 463), (17, 12, 6, 463), (17, 12, 7, 463), (17, 12, 8, 463),
   (17, 12, 9, 463), (17, 12, 10, 463), (17, 12, 11, 329), (17, 13, 0, 339), (17, 13, 1, 339),
   (17, 13, 2, 339), (17, 13, 3, 339), (17, 13, 4, 339), (17, 13, 5, 339), (17, 13, 6, 339),
   (17, 13, 7, 339), (17, 13, 8, 339), (17, 13, 9, 339), (17, 13, 10, 339), (17, 13, 11, 339),
   (17, 13, 12, 207), (17, 14, 0, 219), (17, 14, 1, 219), (17, 14, 2, 219), (17, 14, 3, 219),
   (17, 14, 4, 219), (17, 14, 5, 219), (17, 14, 6, 219), (17, 14, 7, 219), (17, 14, 8, 219),
   (17, 14, 9, 219), (17, 14, 10, 219), (17, 14, 11, 219), (17, 14, 12, 173), (17, 14, 13, 83),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 73), (17, 15, 9, 68),
   (17, 15, 10, 60), (17, 15, 11, 50), (17, 15, 12, 35), (17, 15, 13, 11)]

theorem tableRppW_17_25_8_pass :
    ∀ e ∈ tableRppW_17_25_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 51/16`, `M = 2048`. -/
def tableRppW_17_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1097), (17, 4, 1, 1097), (17, 4, 2, 1097), (17, 4, 3, 834),
   (17, 5, 0, 1085), (17, 5, 1, 1085), (17, 5, 2, 1085), (17, 5, 3, 1085), (17, 5, 4, 841),
   (17, 6, 0, 1047), (17, 6, 1, 1047), (17, 6, 2, 1047), (17, 6, 3, 1047), (17, 6, 4, 1047),
   (17, 6, 5, 829), (17, 7, 0, 985), (17, 7, 1, 985), (17, 7, 2, 985), (17, 7, 3, 985),
   (17, 7, 4, 985), (17, 7, 5, 985), (17, 7, 6, 791), (17, 8, 0, 904), (17, 8, 1, 904),
   (17, 8, 2, 904), (17, 8, 3, 904), (17, 8, 4, 904), (17, 8, 5, 904), (17, 8, 6, 904),
   (17, 8, 7, 729), (17, 9, 0, 808), (17, 9, 1, 808), (17, 9, 2, 808), (17, 9, 3, 808),
   (17, 9, 4, 808), (17, 9, 5, 808), (17, 9, 6, 808), (17, 9, 7, 808), (17, 9, 8, 648),
   (17, 10, 0, 700), (17, 10, 1, 700), (17, 10, 2, 700), (17, 10, 3, 700), (17, 10, 4, 700),
   (17, 10, 5, 700), (17, 10, 6, 700), (17, 10, 7, 700), (17, 10, 8, 700), (17, 10, 9, 552),
   (17, 11, 0, 583), (17, 11, 1, 583), (17, 11, 2, 583), (17, 11, 3, 583), (17, 11, 4, 583),
   (17, 11, 5, 583), (17, 11, 6, 583), (17, 11, 7, 583), (17, 11, 8, 583), (17, 11, 9, 583),
   (17, 11, 10, 444), (17, 12, 0, 462), (17, 12, 1, 462), (17, 12, 2, 462), (17, 12, 3, 462),
   (17, 12, 4, 462), (17, 12, 5, 462), (17, 12, 6, 462), (17, 12, 7, 462), (17, 12, 8, 462),
   (17, 12, 9, 462), (17, 12, 10, 462), (17, 12, 11, 327), (17, 13, 0, 338), (17, 13, 1, 338),
   (17, 13, 2, 338), (17, 13, 3, 338), (17, 13, 4, 338), (17, 13, 5, 338), (17, 13, 6, 338),
   (17, 13, 7, 338), (17, 13, 8, 338), (17, 13, 9, 338), (17, 13, 10, 338), (17, 13, 11, 338),
   (17, 13, 12, 206), (17, 14, 0, 218), (17, 14, 1, 218), (17, 14, 2, 218), (17, 14, 3, 218),
   (17, 14, 4, 218), (17, 14, 5, 218), (17, 14, 6, 218), (17, 14, 7, 218), (17, 14, 8, 218),
   (17, 14, 9, 218), (17, 14, 10, 218), (17, 14, 11, 218), (17, 14, 12, 172), (17, 14, 13, 82),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 72), (17, 15, 9, 67),
   (17, 15, 10, 60), (17, 15, 11, 50), (17, 15, 12, 35), (17, 15, 13, 10)]

theorem tableRppW_17_51_16_pass :
    ∀ e ∈ tableRppW_17_51_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 13/4`, `M = 2048`. -/
def tableRppW_17_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1097), (17, 4, 1, 1097), (17, 4, 2, 1097), (17, 4, 3, 834),
   (17, 5, 0, 1083), (17, 5, 1, 1083), (17, 5, 2, 1083), (17, 5, 3, 1083), (17, 5, 4, 841),
   (17, 6, 0, 1045), (17, 6, 1, 1045), (17, 6, 2, 1045), (17, 6, 3, 1045), (17, 6, 4, 1045),
   (17, 6, 5, 827), (17, 7, 0, 983), (17, 7, 1, 983), (17, 7, 2, 983), (17, 7, 3, 983),
   (17, 7, 4, 983), (17, 7, 5, 983), (17, 7, 6, 789), (17, 8, 0, 902), (17, 8, 1, 902),
   (17, 8, 2, 902), (17, 8, 3, 902), (17, 8, 4, 902), (17, 8, 5, 902), (17, 8, 6, 902),
   (17, 8, 7, 727), (17, 9, 0, 806), (17, 9, 1, 806), (17, 9, 2, 806), (17, 9, 3, 806),
   (17, 9, 4, 806), (17, 9, 5, 806), (17, 9, 6, 806), (17, 9, 7, 806), (17, 9, 8, 646),
   (17, 10, 0, 698), (17, 10, 1, 698), (17, 10, 2, 698), (17, 10, 3, 698), (17, 10, 4, 698),
   (17, 10, 5, 698), (17, 10, 6, 698), (17, 10, 7, 698), (17, 10, 8, 698), (17, 10, 9, 550),
   (17, 11, 0, 582), (17, 11, 1, 582), (17, 11, 2, 582), (17, 11, 3, 582), (17, 11, 4, 582),
   (17, 11, 5, 582), (17, 11, 6, 582), (17, 11, 7, 582), (17, 11, 8, 582), (17, 11, 9, 582),
   (17, 11, 10, 442), (17, 12, 0, 460), (17, 12, 1, 460), (17, 12, 2, 460), (17, 12, 3, 460),
   (17, 12, 4, 460), (17, 12, 5, 460), (17, 12, 6, 460), (17, 12, 7, 460), (17, 12, 8, 460),
   (17, 12, 9, 460), (17, 12, 10, 460), (17, 12, 11, 326), (17, 13, 0, 337), (17, 13, 1, 337),
   (17, 13, 2, 337), (17, 13, 3, 337), (17, 13, 4, 337), (17, 13, 5, 337), (17, 13, 6, 337),
   (17, 13, 7, 337), (17, 13, 8, 337), (17, 13, 9, 337), (17, 13, 10, 337), (17, 13, 11, 337),
   (17, 13, 12, 204), (17, 14, 0, 218), (17, 14, 1, 218), (17, 14, 2, 218), (17, 14, 3, 218),
   (17, 14, 4, 218), (17, 14, 5, 218), (17, 14, 6, 218), (17, 14, 7, 218), (17, 14, 8, 218),
   (17, 14, 9, 218), (17, 14, 10, 218), (17, 14, 11, 218), (17, 14, 12, 171), (17, 14, 13, 81),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 72), (17, 15, 9, 66),
   (17, 15, 10, 59), (17, 15, 11, 49), (17, 15, 12, 34), (17, 15, 13, 9)]

theorem tableRppW_17_13_4_pass :
    ∀ e ∈ tableRppW_17_13_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 53/16`, `M = 2048`. -/
def tableRppW_17_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1096), (17, 4, 1, 1096), (17, 4, 2, 1096), (17, 4, 3, 834),
   (17, 5, 0, 1082), (17, 5, 1, 1082), (17, 5, 2, 1082), (17, 5, 3, 1082), (17, 5, 4, 840),
   (17, 6, 0, 1043), (17, 6, 1, 1043), (17, 6, 2, 1043), (17, 6, 3, 1043), (17, 6, 4, 1043),
   (17, 6, 5, 826), (17, 7, 0, 981), (17, 7, 1, 981), (17, 7, 2, 981), (17, 7, 3, 981),
   (17, 7, 4, 981), (17, 7, 5, 981), (17, 7, 6, 787), (17, 8, 0, 900), (17, 8, 1, 900),
   (17, 8, 2, 900), (17, 8, 3, 900), (17, 8, 4, 900), (17, 8, 5, 900), (17, 8, 6, 900),
   (17, 8, 7, 725), (17, 9, 0, 804), (17, 9, 1, 804), (17, 9, 2, 804), (17, 9, 3, 804),
   (17, 9, 4, 804), (17, 9, 5, 804), (17, 9, 6, 804), (17, 9, 7, 804), (17, 9, 8, 644),
   (17, 10, 0, 697), (17, 10, 1, 697), (17, 10, 2, 697), (17, 10, 3, 697), (17, 10, 4, 697),
   (17, 10, 5, 697), (17, 10, 6, 697), (17, 10, 7, 697), (17, 10, 8, 697), (17, 10, 9, 548),
   (17, 11, 0, 580), (17, 11, 1, 580), (17, 11, 2, 580), (17, 11, 3, 580), (17, 11, 4, 580),
   (17, 11, 5, 580), (17, 11, 6, 580), (17, 11, 7, 580), (17, 11, 8, 580), (17, 11, 9, 580),
   (17, 11, 10, 441), (17, 12, 0, 459), (17, 12, 1, 459), (17, 12, 2, 459), (17, 12, 3, 459),
   (17, 12, 4, 459), (17, 12, 5, 459), (17, 12, 6, 459), (17, 12, 7, 459), (17, 12, 8, 459),
   (17, 12, 9, 459), (17, 12, 10, 459), (17, 12, 11, 324), (17, 13, 0, 336), (17, 13, 1, 336),
   (17, 13, 2, 336), (17, 13, 3, 336), (17, 13, 4, 336), (17, 13, 5, 336), (17, 13, 6, 336),
   (17, 13, 7, 336), (17, 13, 8, 336), (17, 13, 9, 336), (17, 13, 10, 336), (17, 13, 11, 336),
   (17, 13, 12, 203), (17, 14, 0, 217), (17, 14, 1, 217), (17, 14, 2, 217), (17, 14, 3, 217),
   (17, 14, 4, 217), (17, 14, 5, 217), (17, 14, 6, 217), (17, 14, 7, 217), (17, 14, 8, 217),
   (17, 14, 9, 217), (17, 14, 10, 217), (17, 14, 11, 217), (17, 14, 12, 170), (17, 14, 13, 80),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 71), (17, 15, 9, 66),
   (17, 15, 10, 58), (17, 15, 11, 48), (17, 15, 12, 33), (17, 15, 13, 9)]

theorem tableRppW_17_53_16_pass :
    ∀ e ∈ tableRppW_17_53_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 27/8`, `M = 2048`. -/
def tableRppW_17_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1095), (17, 4, 1, 1095), (17, 4, 2, 1095), (17, 4, 3, 834),
   (17, 5, 0, 1080), (17, 5, 1, 1080), (17, 5, 2, 1080), (17, 5, 3, 1080), (17, 5, 4, 839),
   (17, 6, 0, 1042), (17, 6, 1, 1042), (17, 6, 2, 1042), (17, 6, 3, 1042), (17, 6, 4, 1042),
   (17, 6, 5, 824), (17, 7, 0, 980), (17, 7, 1, 980), (17, 7, 2, 980), (17, 7, 3, 980),
   (17, 7, 4, 980), (17, 7, 5, 980), (17, 7, 6, 786), (17, 8, 0, 899), (17, 8, 1, 899),
   (17, 8, 2, 899), (17, 8, 3, 899), (17, 8, 4, 899), (17, 8, 5, 899), (17, 8, 6, 899),
   (17, 8, 7, 724), (17, 9, 0, 803), (17, 9, 1, 803), (17, 9, 2, 803), (17, 9, 3, 803),
   (17, 9, 4, 803), (17, 9, 5, 803), (17, 9, 6, 803), (17, 9, 7, 803), (17, 9, 8, 643),
   (17, 10, 0, 695), (17, 10, 1, 695), (17, 10, 2, 695), (17, 10, 3, 695), (17, 10, 4, 695),
   (17, 10, 5, 695), (17, 10, 6, 695), (17, 10, 7, 695), (17, 10, 8, 695), (17, 10, 9, 547),
   (17, 11, 0, 579), (17, 11, 1, 579), (17, 11, 2, 579), (17, 11, 3, 579), (17, 11, 4, 579),
   (17, 11, 5, 579), (17, 11, 6, 579), (17, 11, 7, 579), (17, 11, 8, 579), (17, 11, 9, 579),
   (17, 11, 10, 439), (17, 12, 0, 458), (17, 12, 1, 458), (17, 12, 2, 458), (17, 12, 3, 458),
   (17, 12, 4, 458), (17, 12, 5, 458), (17, 12, 6, 458), (17, 12, 7, 458), (17, 12, 8, 458),
   (17, 12, 9, 458), (17, 12, 10, 458), (17, 12, 11, 323), (17, 13, 0, 335), (17, 13, 1, 335),
   (17, 13, 2, 335), (17, 13, 3, 335), (17, 13, 4, 335), (17, 13, 5, 335), (17, 13, 6, 335),
   (17, 13, 7, 335), (17, 13, 8, 335), (17, 13, 9, 335), (17, 13, 10, 335), (17, 13, 11, 335),
   (17, 13, 12, 202), (17, 14, 0, 216), (17, 14, 1, 216), (17, 14, 2, 216), (17, 14, 3, 216),
   (17, 14, 4, 216), (17, 14, 5, 216), (17, 14, 6, 216), (17, 14, 7, 216), (17, 14, 8, 216),
   (17, 14, 9, 216), (17, 14, 10, 216), (17, 14, 11, 216), (17, 14, 12, 170), (17, 14, 13, 79),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 75), (17, 15, 8, 71), (17, 15, 9, 65),
   (17, 15, 10, 58), (17, 15, 11, 48), (17, 15, 12, 33), (17, 15, 13, 8)]

theorem tableRppW_17_27_8_pass :
    ∀ e ∈ tableRppW_17_27_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 55/16`, `M = 2048`. -/
def tableRppW_17_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1095), (17, 4, 1, 1095), (17, 4, 2, 1095), (17, 4, 3, 834),
   (17, 5, 0, 1078), (17, 5, 1, 1078), (17, 5, 2, 1078), (17, 5, 3, 1078), (17, 5, 4, 839),
   (17, 6, 0, 1040), (17, 6, 1, 1040), (17, 6, 2, 1040), (17, 6, 3, 1040), (17, 6, 4, 1040),
   (17, 6, 5, 822), (17, 7, 0, 978), (17, 7, 1, 978), (17, 7, 2, 978), (17, 7, 3, 978),
   (17, 7, 4, 978), (17, 7, 5, 978), (17, 7, 6, 784), (17, 8, 0, 897), (17, 8, 1, 897),
   (17, 8, 2, 897), (17, 8, 3, 897), (17, 8, 4, 897), (17, 8, 5, 897), (17, 8, 6, 897),
   (17, 8, 7, 722), (17, 9, 0, 801), (17, 9, 1, 801), (17, 9, 2, 801), (17, 9, 3, 801),
   (17, 9, 4, 801), (17, 9, 5, 801), (17, 9, 6, 801), (17, 9, 7, 801), (17, 9, 8, 641),
   (17, 10, 0, 694), (17, 10, 1, 694), (17, 10, 2, 694), (17, 10, 3, 694), (17, 10, 4, 694),
   (17, 10, 5, 694), (17, 10, 6, 694), (17, 10, 7, 694), (17, 10, 8, 694), (17, 10, 9, 545),
   (17, 11, 0, 578), (17, 11, 1, 578), (17, 11, 2, 578), (17, 11, 3, 578), (17, 11, 4, 578),
   (17, 11, 5, 578), (17, 11, 6, 578), (17, 11, 7, 578), (17, 11, 8, 578), (17, 11, 9, 578),
   (17, 11, 10, 438), (17, 12, 0, 457), (17, 12, 1, 457), (17, 12, 2, 457), (17, 12, 3, 457),
   (17, 12, 4, 457), (17, 12, 5, 457), (17, 12, 6, 457), (17, 12, 7, 457), (17, 12, 8, 457),
   (17, 12, 9, 457), (17, 12, 10, 457), (17, 12, 11, 322), (17, 13, 0, 334), (17, 13, 1, 334),
   (17, 13, 2, 334), (17, 13, 3, 334), (17, 13, 4, 334), (17, 13, 5, 334), (17, 13, 6, 334),
   (17, 13, 7, 334), (17, 13, 8, 334), (17, 13, 9, 334), (17, 13, 10, 334), (17, 13, 11, 334),
   (17, 13, 12, 201), (17, 14, 0, 215), (17, 14, 1, 215), (17, 14, 2, 215), (17, 14, 3, 215),
   (17, 14, 4, 215), (17, 14, 5, 215), (17, 14, 6, 215), (17, 14, 7, 215), (17, 14, 8, 215),
   (17, 14, 9, 215), (17, 14, 10, 215), (17, 14, 11, 215), (17, 14, 12, 169), (17, 14, 13, 78),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 74), (17, 15, 8, 70), (17, 15, 9, 64),
   (17, 15, 10, 57), (17, 15, 11, 47), (17, 15, 12, 32), (17, 15, 13, 7)]

theorem tableRppW_17_55_16_pass :
    ∀ e ∈ tableRppW_17_55_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 7/2`, `M = 2048`. -/
def tableRppW_17_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1095), (17, 4, 1, 1095), (17, 4, 2, 1095), (17, 4, 3, 834),
   (17, 5, 0, 1076), (17, 5, 1, 1076), (17, 5, 2, 1076), (17, 5, 3, 1076), (17, 5, 4, 839),
   (17, 6, 0, 1038), (17, 6, 1, 1038), (17, 6, 2, 1038), (17, 6, 3, 1038), (17, 6, 4, 1038),
   (17, 6, 5, 820), (17, 7, 0, 976), (17, 7, 1, 976), (17, 7, 2, 976), (17, 7, 3, 976),
   (17, 7, 4, 976), (17, 7, 5, 976), (17, 7, 6, 782), (17, 8, 0, 895), (17, 8, 1, 895),
   (17, 8, 2, 895), (17, 8, 3, 895), (17, 8, 4, 895), (17, 8, 5, 895), (17, 8, 6, 895),
   (17, 8, 7, 720), (17, 9, 0, 800), (17, 9, 1, 800), (17, 9, 2, 800), (17, 9, 3, 800),
   (17, 9, 4, 800), (17, 9, 5, 800), (17, 9, 6, 800), (17, 9, 7, 800), (17, 9, 8, 639),
   (17, 10, 0, 692), (17, 10, 1, 692), (17, 10, 2, 692), (17, 10, 3, 692), (17, 10, 4, 692),
   (17, 10, 5, 692), (17, 10, 6, 692), (17, 10, 7, 692), (17, 10, 8, 692), (17, 10, 9, 544),
   (17, 11, 0, 576), (17, 11, 1, 576), (17, 11, 2, 576), (17, 11, 3, 576), (17, 11, 4, 576),
   (17, 11, 5, 576), (17, 11, 6, 576), (17, 11, 7, 576), (17, 11, 8, 576), (17, 11, 9, 576),
   (17, 11, 10, 436), (17, 12, 0, 456), (17, 12, 1, 456), (17, 12, 2, 456), (17, 12, 3, 456),
   (17, 12, 4, 456), (17, 12, 5, 456), (17, 12, 6, 456), (17, 12, 7, 456), (17, 12, 8, 456),
   (17, 12, 9, 456), (17, 12, 10, 456), (17, 12, 11, 320), (17, 13, 0, 333), (17, 13, 1, 333),
   (17, 13, 2, 333), (17, 13, 3, 333), (17, 13, 4, 333), (17, 13, 5, 333), (17, 13, 6, 333),
   (17, 13, 7, 333), (17, 13, 8, 333), (17, 13, 9, 333), (17, 13, 10, 333), (17, 13, 11, 333),
   (17, 13, 12, 200), (17, 14, 0, 215), (17, 14, 1, 215), (17, 14, 2, 215), (17, 14, 3, 215),
   (17, 14, 4, 215), (17, 14, 5, 215), (17, 14, 6, 215), (17, 14, 7, 215), (17, 14, 8, 215),
   (17, 14, 9, 215), (17, 14, 10, 215), (17, 14, 11, 215), (17, 14, 12, 168), (17, 14, 13, 77),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 74), (17, 15, 8, 69), (17, 15, 9, 64),
   (17, 15, 10, 57), (17, 15, 11, 46), (17, 15, 12, 31), (17, 15, 13, 7)]

theorem tableRppW_17_7_2_pass :
    ∀ e ∈ tableRppW_17_7_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 57/16`, `M = 2048`. -/
def tableRppW_17_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1094), (17, 4, 1, 1094), (17, 4, 2, 1094), (17, 4, 3, 834),
   (17, 5, 0, 1074), (17, 5, 1, 1074), (17, 5, 2, 1074), (17, 5, 3, 1074), (17, 5, 4, 838),
   (17, 6, 0, 1036), (17, 6, 1, 1036), (17, 6, 2, 1036), (17, 6, 3, 1036), (17, 6, 4, 1036),
   (17, 6, 5, 818), (17, 7, 0, 975), (17, 7, 1, 975), (17, 7, 2, 975), (17, 7, 3, 975),
   (17, 7, 4, 975), (17, 7, 5, 975), (17, 7, 6, 780), (17, 8, 0, 894), (17, 8, 1, 894),
   (17, 8, 2, 894), (17, 8, 3, 894), (17, 8, 4, 894), (17, 8, 5, 894), (17, 8, 6, 894),
   (17, 8, 7, 719), (17, 9, 0, 798), (17, 9, 1, 798), (17, 9, 2, 798), (17, 9, 3, 798),
   (17, 9, 4, 798), (17, 9, 5, 798), (17, 9, 6, 798), (17, 9, 7, 798), (17, 9, 8, 638),
   (17, 10, 0, 691), (17, 10, 1, 691), (17, 10, 2, 691), (17, 10, 3, 691), (17, 10, 4, 691),
   (17, 10, 5, 691), (17, 10, 6, 691), (17, 10, 7, 691), (17, 10, 8, 691), (17, 10, 9, 542),
   (17, 11, 0, 575), (17, 11, 1, 575), (17, 11, 2, 575), (17, 11, 3, 575), (17, 11, 4, 575),
   (17, 11, 5, 575), (17, 11, 6, 575), (17, 11, 7, 575), (17, 11, 8, 575), (17, 11, 9, 575),
   (17, 11, 10, 435), (17, 12, 0, 454), (17, 12, 1, 454), (17, 12, 2, 454), (17, 12, 3, 454),
   (17, 12, 4, 454), (17, 12, 5, 454), (17, 12, 6, 454), (17, 12, 7, 454), (17, 12, 8, 454),
   (17, 12, 9, 454), (17, 12, 10, 454), (17, 12, 11, 319), (17, 13, 0, 332), (17, 13, 1, 332),
   (17, 13, 2, 332), (17, 13, 3, 332), (17, 13, 4, 332), (17, 13, 5, 332), (17, 13, 6, 332),
   (17, 13, 7, 332), (17, 13, 8, 332), (17, 13, 9, 332), (17, 13, 10, 332), (17, 13, 11, 332),
   (17, 13, 12, 198), (17, 14, 0, 214), (17, 14, 1, 214), (17, 14, 2, 214), (17, 14, 3, 214),
   (17, 14, 4, 214), (17, 14, 5, 214), (17, 14, 6, 214), (17, 14, 7, 214), (17, 14, 8, 214),
   (17, 14, 9, 214), (17, 14, 10, 214), (17, 14, 11, 214), (17, 14, 12, 167), (17, 14, 13, 76),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 73), (17, 15, 8, 69), (17, 15, 9, 63),
   (17, 15, 10, 56), (17, 15, 11, 46), (17, 15, 12, 31), (17, 15, 13, 6)]

theorem tableRppW_17_57_16_pass :
    ∀ e ∈ tableRppW_17_57_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 59/16`, `M = 2048`. -/
def tableRppW_17_59_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1094), (17, 4, 1, 1094), (17, 4, 2, 1094), (17, 4, 3, 834),
   (17, 5, 0, 1072), (17, 5, 1, 1072), (17, 5, 2, 1072), (17, 5, 3, 1072), (17, 5, 4, 838),
   (17, 6, 0, 1033), (17, 6, 1, 1033), (17, 6, 2, 1033), (17, 6, 3, 1033), (17, 6, 4, 1033),
   (17, 6, 5, 816), (17, 7, 0, 971), (17, 7, 1, 971), (17, 7, 2, 971), (17, 7, 3, 971),
   (17, 7, 4, 971), (17, 7, 5, 971), (17, 7, 6, 777), (17, 8, 0, 891), (17, 8, 1, 891),
   (17, 8, 2, 891), (17, 8, 3, 891), (17, 8, 4, 891), (17, 8, 5, 891), (17, 8, 6, 891),
   (17, 8, 7, 715), (17, 9, 0, 795), (17, 9, 1, 795), (17, 9, 2, 795), (17, 9, 3, 795),
   (17, 9, 4, 795), (17, 9, 5, 795), (17, 9, 6, 795), (17, 9, 7, 795), (17, 9, 8, 635),
   (17, 10, 0, 688), (17, 10, 1, 688), (17, 10, 2, 688), (17, 10, 3, 688), (17, 10, 4, 688),
   (17, 10, 5, 688), (17, 10, 6, 688), (17, 10, 7, 688), (17, 10, 8, 688), (17, 10, 9, 539),
   (17, 11, 0, 573), (17, 11, 1, 573), (17, 11, 2, 573), (17, 11, 3, 573), (17, 11, 4, 573),
   (17, 11, 5, 573), (17, 11, 6, 573), (17, 11, 7, 573), (17, 11, 8, 573), (17, 11, 9, 573),
   (17, 11, 10, 432), (17, 12, 0, 452), (17, 12, 1, 452), (17, 12, 2, 452), (17, 12, 3, 452),
   (17, 12, 4, 452), (17, 12, 5, 452), (17, 12, 6, 452), (17, 12, 7, 452), (17, 12, 8, 452),
   (17, 12, 9, 452), (17, 12, 10, 452), (17, 12, 11, 317), (17, 13, 0, 330), (17, 13, 1, 330),
   (17, 13, 2, 330), (17, 13, 3, 330), (17, 13, 4, 330), (17, 13, 5, 330), (17, 13, 6, 330),
   (17, 13, 7, 330), (17, 13, 8, 330), (17, 13, 9, 330), (17, 13, 10, 330), (17, 13, 11, 330),
   (17, 13, 12, 196), (17, 14, 0, 212), (17, 14, 1, 212), (17, 14, 2, 212), (17, 14, 3, 212),
   (17, 14, 4, 212), (17, 14, 5, 212), (17, 14, 6, 212), (17, 14, 7, 212), (17, 14, 8, 212),
   (17, 14, 9, 212), (17, 14, 10, 212), (17, 14, 11, 212), (17, 14, 12, 166), (17, 14, 13, 74),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 72), (17, 15, 8, 68), (17, 15, 9, 62),
   (17, 15, 10, 55), (17, 15, 11, 45), (17, 15, 12, 30), (17, 15, 13, 5)]

theorem tableRppW_17_59_16_pass :
    ∀ e ∈ tableRppW_17_59_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((59 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 61/16`, `M = 2048`. -/
def tableRppW_17_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1093), (17, 4, 1, 1093), (17, 4, 2, 1093), (17, 4, 3, 834),
   (17, 5, 0, 1069), (17, 5, 1, 1069), (17, 5, 2, 1069), (17, 5, 3, 1069), (17, 5, 4, 837),
   (17, 6, 0, 1030), (17, 6, 1, 1030), (17, 6, 2, 1030), (17, 6, 3, 1030), (17, 6, 4, 1030),
   (17, 6, 5, 813), (17, 7, 0, 968), (17, 7, 1, 968), (17, 7, 2, 968), (17, 7, 3, 968),
   (17, 7, 4, 968), (17, 7, 5, 968), (17, 7, 6, 774), (17, 8, 0, 888), (17, 8, 1, 888),
   (17, 8, 2, 888), (17, 8, 3, 888), (17, 8, 4, 888), (17, 8, 5, 888), (17, 8, 6, 888),
   (17, 8, 7, 712), (17, 9, 0, 792), (17, 9, 1, 792), (17, 9, 2, 792), (17, 9, 3, 792),
   (17, 9, 4, 792), (17, 9, 5, 792), (17, 9, 6, 792), (17, 9, 7, 792), (17, 9, 8, 632),
   (17, 10, 0, 685), (17, 10, 1, 685), (17, 10, 2, 685), (17, 10, 3, 685), (17, 10, 4, 685),
   (17, 10, 5, 685), (17, 10, 6, 685), (17, 10, 7, 685), (17, 10, 8, 685), (17, 10, 9, 536),
   (17, 11, 0, 570), (17, 11, 1, 570), (17, 11, 2, 570), (17, 11, 3, 570), (17, 11, 4, 570),
   (17, 11, 5, 570), (17, 11, 6, 570), (17, 11, 7, 570), (17, 11, 8, 570), (17, 11, 9, 570),
   (17, 11, 10, 429), (17, 12, 0, 450), (17, 12, 1, 450), (17, 12, 2, 450), (17, 12, 3, 450),
   (17, 12, 4, 450), (17, 12, 5, 450), (17, 12, 6, 450), (17, 12, 7, 450), (17, 12, 8, 450),
   (17, 12, 9, 450), (17, 12, 10, 450), (17, 12, 11, 314), (17, 13, 0, 329), (17, 13, 1, 329),
   (17, 13, 2, 329), (17, 13, 3, 329), (17, 13, 4, 329), (17, 13, 5, 329), (17, 13, 6, 329),
   (17, 13, 7, 329), (17, 13, 8, 329), (17, 13, 9, 329), (17, 13, 10, 329), (17, 13, 11, 329),
   (17, 13, 12, 194), (17, 14, 0, 211), (17, 14, 1, 211), (17, 14, 2, 211), (17, 14, 3, 211),
   (17, 14, 4, 211), (17, 14, 5, 211), (17, 14, 6, 211), (17, 14, 7, 211), (17, 14, 8, 211),
   (17, 14, 9, 211), (17, 14, 10, 211), (17, 14, 11, 211), (17, 14, 12, 164), (17, 14, 13, 73),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 75), (17, 15, 7, 71), (17, 15, 8, 67), (17, 15, 9, 61),
   (17, 15, 10, 54), (17, 15, 11, 44), (17, 15, 12, 28), (17, 15, 13, 4)]

theorem tableRppW_17_61_16_pass :
    ∀ e ∈ tableRppW_17_61_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 65/16`, `M = 2048`. -/
def tableRppW_17_65_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1093), (17, 4, 1, 1093), (17, 4, 2, 1093), (17, 4, 3, 834),
   (17, 5, 0, 1067), (17, 5, 1, 1067), (17, 5, 2, 1067), (17, 5, 3, 1067), (17, 5, 4, 837),
   (17, 6, 0, 1024), (17, 6, 1, 1024), (17, 6, 2, 1024), (17, 6, 3, 1024), (17, 6, 4, 1024),
   (17, 6, 5, 811), (17, 7, 0, 962), (17, 7, 1, 962), (17, 7, 2, 962), (17, 7, 3, 962),
   (17, 7, 4, 962), (17, 7, 5, 962), (17, 7, 6, 768), (17, 8, 0, 882), (17, 8, 1, 882),
   (17, 8, 2, 882), (17, 8, 3, 882), (17, 8, 4, 882), (17, 8, 5, 882), (17, 8, 6, 882),
   (17, 8, 7, 706), (17, 9, 0, 787), (17, 9, 1, 787), (17, 9, 2, 787), (17, 9, 3, 787),
   (17, 9, 4, 787), (17, 9, 5, 787), (17, 9, 6, 787), (17, 9, 7, 787), (17, 9, 8, 626),
   (17, 10, 0, 680), (17, 10, 1, 680), (17, 10, 2, 680), (17, 10, 3, 680), (17, 10, 4, 680),
   (17, 10, 5, 680), (17, 10, 6, 680), (17, 10, 7, 680), (17, 10, 8, 680), (17, 10, 9, 531),
   (17, 11, 0, 566), (17, 11, 1, 566), (17, 11, 2, 566), (17, 11, 3, 566), (17, 11, 4, 566),
   (17, 11, 5, 566), (17, 11, 6, 566), (17, 11, 7, 566), (17, 11, 8, 566), (17, 11, 9, 566),
   (17, 11, 10, 424), (17, 12, 0, 446), (17, 12, 1, 446), (17, 12, 2, 446), (17, 12, 3, 446),
   (17, 12, 4, 446), (17, 12, 5, 446), (17, 12, 6, 446), (17, 12, 7, 446), (17, 12, 8, 446),
   (17, 12, 9, 446), (17, 12, 10, 446), (17, 12, 11, 310), (17, 13, 0, 325), (17, 13, 1, 325),
   (17, 13, 2, 325), (17, 13, 3, 325), (17, 13, 4, 325), (17, 13, 5, 325), (17, 13, 6, 325),
   (17, 13, 7, 325), (17, 13, 8, 325), (17, 13, 9, 325), (17, 13, 10, 325), (17, 13, 11, 325),
   (17, 13, 12, 190), (17, 14, 0, 209), (17, 14, 1, 209), (17, 14, 2, 209), (17, 14, 3, 209),
   (17, 14, 4, 209), (17, 14, 5, 209), (17, 14, 6, 209), (17, 14, 7, 209), (17, 14, 8, 209),
   (17, 14, 9, 209), (17, 14, 10, 209), (17, 14, 11, 209), (17, 14, 12, 161), (17, 14, 13, 69),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 73), (17, 15, 7, 69), (17, 15, 8, 65), (17, 15, 9, 59),
   (17, 15, 10, 52), (17, 15, 11, 42), (17, 15, 12, 26), (17, 15, 13, 1)]

theorem tableRppW_17_65_16_pass :
    ∀ e ∈ tableRppW_17_65_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((65 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 67/16`, `M = 2048`. -/
def tableRppW_17_67_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1093), (17, 4, 1, 1093), (17, 4, 2, 1093), (17, 4, 3, 834),
   (17, 5, 0, 1066), (17, 5, 1, 1066), (17, 5, 2, 1066), (17, 5, 3, 1066), (17, 5, 4, 837),
   (17, 6, 0, 1021), (17, 6, 1, 1021), (17, 6, 2, 1021), (17, 6, 3, 1021), (17, 6, 4, 1021),
   (17, 6, 5, 810), (17, 7, 0, 959), (17, 7, 1, 959), (17, 7, 2, 959), (17, 7, 3, 959),
   (17, 7, 4, 959), (17, 7, 5, 959), (17, 7, 6, 765), (17, 8, 0, 879), (17, 8, 1, 879),
   (17, 8, 2, 879), (17, 8, 3, 879), (17, 8, 4, 879), (17, 8, 5, 879), (17, 8, 6, 879),
   (17, 8, 7, 703), (17, 9, 0, 784), (17, 9, 1, 784), (17, 9, 2, 784), (17, 9, 3, 784),
   (17, 9, 4, 784), (17, 9, 5, 784), (17, 9, 6, 784), (17, 9, 7, 784), (17, 9, 8, 623),
   (17, 10, 0, 678), (17, 10, 1, 678), (17, 10, 2, 678), (17, 10, 3, 678), (17, 10, 4, 678),
   (17, 10, 5, 678), (17, 10, 6, 678), (17, 10, 7, 678), (17, 10, 8, 678), (17, 10, 9, 528),
   (17, 11, 0, 564), (17, 11, 1, 564), (17, 11, 2, 564), (17, 11, 3, 564), (17, 11, 4, 564),
   (17, 11, 5, 564), (17, 11, 6, 564), (17, 11, 7, 564), (17, 11, 8, 564), (17, 11, 9, 564),
   (17, 11, 10, 422), (17, 12, 0, 444), (17, 12, 1, 444), (17, 12, 2, 444), (17, 12, 3, 444),
   (17, 12, 4, 444), (17, 12, 5, 444), (17, 12, 6, 444), (17, 12, 7, 444), (17, 12, 8, 444),
   (17, 12, 9, 444), (17, 12, 10, 444), (17, 12, 11, 308), (17, 13, 0, 324), (17, 13, 1, 324),
   (17, 13, 2, 324), (17, 13, 3, 324), (17, 13, 4, 324), (17, 13, 5, 324), (17, 13, 6, 324),
   (17, 13, 7, 324), (17, 13, 8, 324), (17, 13, 9, 324), (17, 13, 10, 324), (17, 13, 11, 324),
   (17, 13, 12, 188), (17, 14, 0, 208), (17, 14, 1, 208), (17, 14, 2, 208), (17, 14, 3, 208),
   (17, 14, 4, 208), (17, 14, 5, 208), (17, 14, 6, 208), (17, 14, 7, 208), (17, 14, 8, 208),
   (17, 14, 9, 208), (17, 14, 10, 208), (17, 14, 11, 208), (17, 14, 12, 160), (17, 14, 13, 68),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 75),
   (17, 15, 5, 75), (17, 15, 6, 72), (17, 15, 7, 69), (17, 15, 8, 64), (17, 15, 9, 59),
   (17, 15, 10, 51), (17, 15, 11, 41), (17, 15, 12, 25), (17, 15, 13, 0)]

theorem tableRppW_17_67_16_pass :
    ∀ e ∈ tableRppW_17_67_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 5/1`, `M = 2048`. -/
def tableRppW_17_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1093), (17, 4, 1, 1093), (17, 4, 2, 1093), (17, 4, 3, 834),
   (17, 5, 0, 1065), (17, 5, 1, 1065), (17, 5, 2, 1065), (17, 5, 3, 1065), (17, 5, 4, 837),
   (17, 6, 0, 1011), (17, 6, 1, 1011), (17, 6, 2, 1011), (17, 6, 3, 1011), (17, 6, 4, 1011),
   (17, 6, 5, 809), (17, 7, 0, 943), (17, 7, 1, 943), (17, 7, 2, 943), (17, 7, 3, 943),
   (17, 7, 4, 943), (17, 7, 5, 943), (17, 7, 6, 755), (17, 8, 0, 863), (17, 8, 1, 863),
   (17, 8, 2, 863), (17, 8, 3, 863), (17, 8, 4, 863), (17, 8, 5, 863), (17, 8, 6, 863),
   (17, 8, 7, 687), (17, 9, 0, 770), (17, 9, 1, 770), (17, 9, 2, 770), (17, 9, 3, 770),
   (17, 9, 4, 770), (17, 9, 5, 770), (17, 9, 6, 770), (17, 9, 7, 770), (17, 9, 8, 607),
   (17, 10, 0, 665), (17, 10, 1, 665), (17, 10, 2, 665), (17, 10, 3, 665), (17, 10, 4, 665),
   (17, 10, 5, 665), (17, 10, 6, 665), (17, 10, 7, 665), (17, 10, 8, 665), (17, 10, 9, 514),
   (17, 11, 0, 552), (17, 11, 1, 552), (17, 11, 2, 552), (17, 11, 3, 552), (17, 11, 4, 552),
   (17, 11, 5, 552), (17, 11, 6, 552), (17, 11, 7, 552), (17, 11, 8, 552), (17, 11, 9, 552),
   (17, 11, 10, 409), (17, 12, 0, 434), (17, 12, 1, 434), (17, 12, 2, 434), (17, 12, 3, 434),
   (17, 12, 4, 434), (17, 12, 5, 434), (17, 12, 6, 434), (17, 12, 7, 434), (17, 12, 8, 434),
   (17, 12, 9, 434), (17, 12, 10, 434), (17, 12, 11, 296), (17, 13, 0, 316), (17, 13, 1, 316),
   (17, 13, 2, 316), (17, 13, 3, 316), (17, 13, 4, 316), (17, 13, 5, 316), (17, 13, 6, 316),
   (17, 13, 7, 316), (17, 13, 8, 316), (17, 13, 9, 316), (17, 13, 10, 316), (17, 13, 11, 316),
   (17, 13, 12, 178), (17, 14, 0, 201), (17, 14, 1, 201), (17, 14, 2, 201), (17, 14, 3, 201),
   (17, 14, 4, 201), (17, 14, 5, 201), (17, 14, 6, 201), (17, 14, 7, 201), (17, 14, 8, 201),
   (17, 14, 9, 201), (17, 14, 10, 201), (17, 14, 11, 201), (17, 14, 12, 153), (17, 14, 13, 60),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 75), (17, 15, 4, 73),
   (17, 15, 5, 71), (17, 15, 6, 68), (17, 15, 7, 64), (17, 15, 8, 60), (17, 15, 9, 54),
   (17, 15, 10, 46), (17, 15, 11, 36), (17, 15, 12, 20)]

theorem tableRppW_17_5_1_pass :
    ∀ e ∈ tableRppW_17_5_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 11/2`, `M = 2048`. -/
def tableRppW_17_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1093), (17, 4, 1, 1093), (17, 4, 2, 1093), (17, 4, 3, 834),
   (17, 5, 0, 1065), (17, 5, 1, 1065), (17, 5, 2, 1065), (17, 5, 3, 1065), (17, 5, 4, 837),
   (17, 6, 0, 1011), (17, 6, 1, 1011), (17, 6, 2, 1011), (17, 6, 3, 1011), (17, 6, 4, 1011),
   (17, 6, 5, 809), (17, 7, 0, 939), (17, 7, 1, 939), (17, 7, 2, 939), (17, 7, 3, 939),
   (17, 7, 4, 939), (17, 7, 5, 939), (17, 7, 6, 755), (17, 8, 0, 855), (17, 8, 1, 855),
   (17, 8, 2, 855), (17, 8, 3, 855), (17, 8, 4, 855), (17, 8, 5, 855), (17, 8, 6, 855),
   (17, 8, 7, 683), (17, 9, 0, 762), (17, 9, 1, 762), (17, 9, 2, 762), (17, 9, 3, 762),
   (17, 9, 4, 762), (17, 9, 5, 762), (17, 9, 6, 762), (17, 9, 7, 762), (17, 9, 8, 599),
   (17, 10, 0, 658), (17, 10, 1, 658), (17, 10, 2, 658), (17, 10, 3, 658), (17, 10, 4, 658),
   (17, 10, 5, 658), (17, 10, 6, 658), (17, 10, 7, 658), (17, 10, 8, 658), (17, 10, 9, 506),
   (17, 11, 0, 546), (17, 11, 1, 546), (17, 11, 2, 546), (17, 11, 3, 546), (17, 11, 4, 546),
   (17, 11, 5, 546), (17, 11, 6, 546), (17, 11, 7, 546), (17, 11, 8, 546), (17, 11, 9, 546),
   (17, 11, 10, 402), (17, 12, 0, 429), (17, 12, 1, 429), (17, 12, 2, 429), (17, 12, 3, 429),
   (17, 12, 4, 429), (17, 12, 5, 429), (17, 12, 6, 429), (17, 12, 7, 429), (17, 12, 8, 429),
   (17, 12, 9, 429), (17, 12, 10, 429), (17, 12, 11, 290), (17, 13, 0, 311), (17, 13, 1, 311),
   (17, 13, 2, 311), (17, 13, 3, 311), (17, 13, 4, 311), (17, 13, 5, 311), (17, 13, 6, 311),
   (17, 13, 7, 311), (17, 13, 8, 311), (17, 13, 9, 311), (17, 13, 10, 311), (17, 13, 11, 311),
   (17, 13, 12, 173), (17, 14, 0, 198), (17, 14, 1, 198), (17, 14, 2, 198), (17, 14, 3, 198),
   (17, 14, 4, 198), (17, 14, 5, 198), (17, 14, 6, 198), (17, 14, 7, 198), (17, 14, 8, 198),
   (17, 14, 9, 198), (17, 14, 10, 198), (17, 14, 11, 198), (17, 14, 12, 150), (17, 14, 13, 55),
   (17, 15, 0, 72), (17, 15, 1, 75), (17, 15, 2, 75), (17, 15, 3, 73), (17, 15, 4, 71),
   (17, 15, 5, 68), (17, 15, 6, 65), (17, 15, 7, 62), (17, 15, 8, 57), (17, 15, 9, 52),
   (17, 15, 10, 44), (17, 15, 11, 33), (17, 15, 12, 18)]

theorem tableRppW_17_11_2_pass :
    ∀ e ∈ tableRppW_17_11_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 17`, `W_hi = 9/1`, `M = 2048`. -/
def tableRppW_17_9_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 418), (17, 2, 0, 1043), (17, 2, 1, 662), (17, 3, 0, 1090), (17, 3, 1, 1090),
   (17, 3, 2, 787), (17, 4, 0, 1093), (17, 4, 1, 1093), (17, 4, 2, 1093), (17, 4, 3, 834),
   (17, 5, 0, 1065), (17, 5, 1, 1065), (17, 5, 2, 1065), (17, 5, 3, 1065), (17, 5, 4, 837),
   (17, 6, 0, 1011), (17, 6, 1, 1011), (17, 6, 2, 1011), (17, 6, 3, 1011), (17, 6, 4, 1011),
   (17, 6, 5, 809), (17, 7, 0, 939), (17, 7, 1, 939), (17, 7, 2, 939), (17, 7, 3, 939),
   (17, 7, 4, 939), (17, 7, 5, 939), (17, 7, 6, 755), (17, 8, 0, 851), (17, 8, 1, 851),
   (17, 8, 2, 851), (17, 8, 3, 851), (17, 8, 4, 851), (17, 8, 5, 851), (17, 8, 6, 851),
   (17, 8, 7, 683), (17, 9, 0, 752), (17, 9, 1, 752), (17, 9, 2, 752), (17, 9, 3, 752),
   (17, 9, 4, 752), (17, 9, 5, 752), (17, 9, 6, 752), (17, 9, 7, 752), (17, 9, 8, 595),
   (17, 10, 0, 644), (17, 10, 1, 644), (17, 10, 2, 644), (17, 10, 3, 644), (17, 10, 4, 644),
   (17, 10, 5, 644), (17, 10, 6, 644), (17, 10, 7, 644), (17, 10, 8, 644), (17, 10, 9, 496),
   (17, 11, 0, 530), (17, 11, 1, 530), (17, 11, 2, 530), (17, 11, 3, 530), (17, 11, 4, 530),
   (17, 11, 5, 530), (17, 11, 6, 530), (17, 11, 7, 530), (17, 11, 8, 530), (17, 11, 9, 530),
   (17, 11, 10, 388), (17, 12, 0, 414), (17, 12, 1, 414), (17, 12, 2, 414), (17, 12, 3, 414),
   (17, 12, 4, 414), (17, 12, 5, 414), (17, 12, 6, 414), (17, 12, 7, 414), (17, 12, 8, 414),
   (17, 12, 9, 414), (17, 12, 10, 414), (17, 12, 11, 274), (17, 13, 0, 298), (17, 13, 1, 298),
   (17, 13, 2, 298), (17, 13, 3, 298), (17, 13, 4, 298), (17, 13, 5, 298), (17, 13, 6, 298),
   (17, 13, 7, 298), (17, 13, 8, 298), (17, 13, 9, 298), (17, 13, 10, 298), (17, 13, 11, 298),
   (17, 13, 12, 158), (17, 14, 0, 187), (17, 14, 1, 187), (17, 14, 2, 187), (17, 14, 3, 187),
   (17, 14, 4, 187), (17, 14, 5, 187), (17, 14, 6, 187), (17, 14, 7, 187), (17, 14, 8, 187),
   (17, 14, 9, 187), (17, 14, 10, 187), (17, 14, 11, 187), (17, 14, 12, 138), (17, 14, 13, 42),
   (17, 15, 0, 72), (17, 15, 1, 70), (17, 15, 2, 69), (17, 15, 3, 67), (17, 15, 4, 65),
   (17, 15, 5, 62), (17, 15, 6, 59), (17, 15, 7, 55), (17, 15, 8, 50), (17, 15, 9, 44),
   (17, 15, 10, 36), (17, 15, 11, 25), (17, 15, 12, 9)]

theorem tableRppW_17_9_1_pass :
    ∀ e ∈ tableRppW_17_9_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((9 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 17..17`, `M = 2048`). -/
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
  (17, (51 : ℚ) / 16, tableRppW_17_51_16),
  (17, (13 : ℚ) / 4, tableRppW_17_13_4),
  (17, (53 : ℚ) / 16, tableRppW_17_53_16),
  (17, (27 : ℚ) / 8, tableRppW_17_27_8),
  (17, (55 : ℚ) / 16, tableRppW_17_55_16),
  (17, (7 : ℚ) / 2, tableRppW_17_7_2),
  (17, (57 : ℚ) / 16, tableRppW_17_57_16),
  (17, (59 : ℚ) / 16, tableRppW_17_59_16),
  (17, (61 : ℚ) / 16, tableRppW_17_61_16),
  (17, (65 : ℚ) / 16, tableRppW_17_65_16),
  (17, (67 : ℚ) / 16, tableRppW_17_67_16),
  (17, (5 : ℚ), tableRppW_17_5_1),
  (17, (11 : ℚ) / 2, tableRppW_17_11_2),
  (17, (9 : ℚ), tableRppW_17_9_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 256 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact tableRppW_17_51_16_pass e he
  · exact tableRppW_17_13_4_pass e he
  · exact tableRppW_17_53_16_pass e he
  · exact tableRppW_17_27_8_pass e he
  · exact tableRppW_17_55_16_pass e he
  · exact tableRppW_17_7_2_pass e he
  · exact tableRppW_17_57_16_pass e he
  · exact tableRppW_17_59_16_pass e he
  · exact tableRppW_17_61_16_pass e he
  · exact tableRppW_17_65_16_pass e he
  · exact tableRppW_17_67_16_pass e he
  · exact tableRppW_17_5_1_pass e he
  · exact tableRppW_17_11_2_pass e he
  · exact tableRppW_17_9_1_pass e he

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

end LonelyRunner.BudgetTablesW17
