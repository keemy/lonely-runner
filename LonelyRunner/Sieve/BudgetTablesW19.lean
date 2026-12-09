module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 19..19`, `Q = 256`, `ρmin = 2`, `M = 2048`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 256 2 n j s a 2048 W_hi` shifts across `n = 19..19` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQD` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW19

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 19`) -/

def certRowsW_19_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1233), (19, 3, 1, 1233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c0_pass :
    ∀ e ∈ certRowsW_19_37_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1284), (19, 4, 1, 1284), (19, 4, 2, 1284), (19, 4, 3, 977)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c1_pass :
    ∀ e ∈ certRowsW_19_37_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1298), (19, 5, 1, 1298), (19, 5, 2, 1298), (19, 5, 3, 1298), (19, 5, 4, 1028)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c2_pass :
    ∀ e ∈ certRowsW_19_37_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1279), (19, 6, 1, 1279), (19, 6, 2, 1279), (19, 6, 3, 1279), (19, 6, 4, 1279),
   (19, 6, 5, 1042)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c3_pass :
    ∀ e ∈ certRowsW_19_37_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1233), (19, 7, 1, 1233), (19, 7, 2, 1233), (19, 7, 3, 1233), (19, 7, 4, 1233),
   (19, 7, 5, 1233), (19, 7, 6, 1023)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c4_pass :
    ∀ e ∈ certRowsW_19_37_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1165), (19, 8, 1, 1165), (19, 8, 2, 1165), (19, 8, 3, 1165), (19, 8, 4, 1165),
   (19, 8, 5, 1165), (19, 8, 6, 1165), (19, 8, 7, 977)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c5_pass :
    ∀ e ∈ certRowsW_19_37_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1079), (19, 9, 1, 1079), (19, 9, 2, 1079), (19, 9, 3, 1079), (19, 9, 4, 1079),
   (19, 9, 5, 1079), (19, 9, 6, 1079), (19, 9, 7, 1079), (19, 9, 8, 909)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c6_pass :
    ∀ e ∈ certRowsW_19_37_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 979), (19, 10, 1, 979), (19, 10, 2, 979), (19, 10, 3, 979), (19, 10, 4, 979),
   (19, 10, 5, 979), (19, 10, 6, 979), (19, 10, 7, 979), (19, 10, 8, 979), (19, 10, 9, 823)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c7_pass :
    ∀ e ∈ certRowsW_19_37_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 868), (19, 11, 1, 868), (19, 11, 2, 868), (19, 11, 3, 868), (19, 11, 4, 868),
   (19, 11, 5, 868), (19, 11, 6, 868), (19, 11, 7, 868), (19, 11, 8, 868), (19, 11, 9, 868),
   (19, 11, 10, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c8_pass :
    ∀ e ∈ certRowsW_19_37_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c8 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 747), (19, 12, 1, 747), (19, 12, 2, 747), (19, 12, 3, 747), (19, 12, 4, 747),
   (19, 12, 5, 747), (19, 12, 6, 747), (19, 12, 7, 747), (19, 12, 8, 747), (19, 12, 9, 747),
   (19, 12, 10, 747), (19, 12, 11, 612)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c9_pass :
    ∀ e ∈ certRowsW_19_37_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c9 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 621), (19, 13, 1, 621), (19, 13, 2, 621), (19, 13, 3, 621), (19, 13, 4, 621),
   (19, 13, 5, 621), (19, 13, 6, 621), (19, 13, 7, 621), (19, 13, 8, 621), (19, 13, 9, 621),
   (19, 13, 10, 621), (19, 13, 11, 621)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c10_pass :
    ∀ e ∈ certRowsW_19_37_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c10 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 491)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c11_pass :
    ∀ e ∈ certRowsW_19_37_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c11 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 490), (19, 14, 1, 490), (19, 14, 2, 490), (19, 14, 3, 490), (19, 14, 4, 490),
   (19, 14, 5, 490), (19, 14, 6, 490), (19, 14, 7, 490), (19, 14, 8, 490), (19, 14, 9, 490),
   (19, 14, 10, 490), (19, 14, 11, 490)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c12_pass :
    ∀ e ∈ certRowsW_19_37_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c12 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 490), (19, 14, 13, 365)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c13_pass :
    ∀ e ∈ certRowsW_19_37_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c13 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 359), (19, 15, 1, 359), (19, 15, 2, 359), (19, 15, 3, 359), (19, 15, 4, 359),
   (19, 15, 5, 359), (19, 15, 6, 359), (19, 15, 7, 359), (19, 15, 8, 359), (19, 15, 9, 359),
   (19, 15, 10, 359), (19, 15, 11, 359)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c14_pass :
    ∀ e ∈ certRowsW_19_37_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c14 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 359), (19, 15, 13, 359), (19, 15, 14, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c15_pass :
    ∀ e ∈ certRowsW_19_37_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c15 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 233), (19, 16, 1, 233), (19, 16, 2, 233), (19, 16, 3, 233), (19, 16, 4, 233),
   (19, 16, 5, 233), (19, 16, 6, 233), (19, 16, 7, 233), (19, 16, 8, 233), (19, 16, 9, 233),
   (19, 16, 10, 233), (19, 16, 11, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c16_pass :
    ∀ e ∈ certRowsW_19_37_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c16 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 233), (19, 16, 13, 233), (19, 16, 14, 189), (19, 16, 15, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c17_pass :
    ∀ e ∈ certRowsW_19_37_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c17 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_37_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 70), (19, 17, 13, 60), (19, 17, 14, 46), (19, 17, 15, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_37_16_c18_pass :
    ∀ e ∈ certRowsW_19_37_16_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_37_16_c18 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_19_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1232), (19, 3, 1, 1232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c0_pass :
    ∀ e ∈ certRowsW_19_19_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1281), (19, 4, 1, 1281), (19, 4, 2, 1281), (19, 4, 3, 976)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c1_pass :
    ∀ e ∈ certRowsW_19_19_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1296), (19, 5, 1, 1296), (19, 5, 2, 1296), (19, 5, 3, 1296), (19, 5, 4, 1025)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c2_pass :
    ∀ e ∈ certRowsW_19_19_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1276), (19, 6, 1, 1276), (19, 6, 2, 1276), (19, 6, 3, 1276), (19, 6, 4, 1276),
   (19, 6, 5, 1040)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c3_pass :
    ∀ e ∈ certRowsW_19_19_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1230), (19, 7, 1, 1230), (19, 7, 2, 1230), (19, 7, 3, 1230), (19, 7, 4, 1230),
   (19, 7, 5, 1230), (19, 7, 6, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c4_pass :
    ∀ e ∈ certRowsW_19_19_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1162), (19, 8, 1, 1162), (19, 8, 2, 1162), (19, 8, 3, 1162), (19, 8, 4, 1162),
   (19, 8, 5, 1162), (19, 8, 6, 1162), (19, 8, 7, 974)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c5_pass :
    ∀ e ∈ certRowsW_19_19_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1077), (19, 9, 1, 1077), (19, 9, 2, 1077), (19, 9, 3, 1077), (19, 9, 4, 1077),
   (19, 9, 5, 1077), (19, 9, 6, 1077), (19, 9, 7, 1077), (19, 9, 8, 906)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c6_pass :
    ∀ e ∈ certRowsW_19_19_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 977), (19, 10, 1, 977), (19, 10, 2, 977), (19, 10, 3, 977), (19, 10, 4, 977),
   (19, 10, 5, 977), (19, 10, 6, 977), (19, 10, 7, 977), (19, 10, 8, 977), (19, 10, 9, 821)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c7_pass :
    ∀ e ∈ certRowsW_19_19_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 865), (19, 11, 1, 865), (19, 11, 2, 865), (19, 11, 3, 865), (19, 11, 4, 865),
   (19, 11, 5, 865), (19, 11, 6, 865), (19, 11, 7, 865), (19, 11, 8, 865), (19, 11, 9, 865),
   (19, 11, 10, 721)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c8_pass :
    ∀ e ∈ certRowsW_19_19_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 745), (19, 12, 1, 745), (19, 12, 2, 745), (19, 12, 3, 745), (19, 12, 4, 745),
   (19, 12, 5, 745), (19, 12, 6, 745), (19, 12, 7, 745), (19, 12, 8, 745), (19, 12, 9, 745),
   (19, 12, 10, 745), (19, 12, 11, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c9_pass :
    ∀ e ∈ certRowsW_19_19_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 619), (19, 13, 1, 619), (19, 13, 2, 619), (19, 13, 3, 619), (19, 13, 4, 619),
   (19, 13, 5, 619), (19, 13, 6, 619), (19, 13, 7, 619), (19, 13, 8, 619), (19, 13, 9, 619),
   (19, 13, 10, 619), (19, 13, 11, 619)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c10_pass :
    ∀ e ∈ certRowsW_19_19_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c11_pass :
    ∀ e ∈ certRowsW_19_19_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 488), (19, 14, 1, 488), (19, 14, 2, 488), (19, 14, 3, 488), (19, 14, 4, 488),
   (19, 14, 5, 488), (19, 14, 6, 488), (19, 14, 7, 488), (19, 14, 8, 488), (19, 14, 9, 488),
   (19, 14, 10, 488), (19, 14, 11, 488)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c12_pass :
    ∀ e ∈ certRowsW_19_19_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 488), (19, 14, 13, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c13_pass :
    ∀ e ∈ certRowsW_19_19_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 358), (19, 15, 1, 358), (19, 15, 2, 358), (19, 15, 3, 358), (19, 15, 4, 358),
   (19, 15, 5, 358), (19, 15, 6, 358), (19, 15, 7, 358), (19, 15, 8, 358), (19, 15, 9, 358),
   (19, 15, 10, 358), (19, 15, 11, 358)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c14_pass :
    ∀ e ∈ certRowsW_19_19_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c14 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 358), (19, 15, 13, 358), (19, 15, 14, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c15_pass :
    ∀ e ∈ certRowsW_19_19_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c15 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 231), (19, 16, 1, 231), (19, 16, 2, 231), (19, 16, 3, 231), (19, 16, 4, 231),
   (19, 16, 5, 231), (19, 16, 6, 231), (19, 16, 7, 231), (19, 16, 8, 231), (19, 16, 9, 231),
   (19, 16, 10, 231), (19, 16, 11, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c16_pass :
    ∀ e ∈ certRowsW_19_19_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c16 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 231), (19, 16, 13, 231), (19, 16, 14, 187), (19, 16, 15, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c17_pass :
    ∀ e ∈ certRowsW_19_19_8_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c17 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_19_8_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 11, 72), (19, 17, 12, 69), (19, 17, 13, 59), (19, 17, 14, 45), (19, 17, 15, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_8_c18_pass :
    ∀ e ∈ certRowsW_19_19_8_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_8_c18 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_19_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1230), (19, 3, 1, 1230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c0_pass :
    ∀ e ∈ certRowsW_19_43_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1270), (19, 4, 1, 1270), (19, 4, 2, 1270), (19, 4, 3, 974)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c1_pass :
    ∀ e ∈ certRowsW_19_43_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1283), (19, 5, 1, 1283), (19, 5, 2, 1283), (19, 5, 3, 1283), (19, 5, 4, 1014)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c2_pass :
    ∀ e ∈ certRowsW_19_43_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1264), (19, 6, 1, 1264), (19, 6, 2, 1264), (19, 6, 3, 1264), (19, 6, 4, 1264),
   (19, 6, 5, 1027)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c3_pass :
    ∀ e ∈ certRowsW_19_43_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1218), (19, 7, 1, 1218), (19, 7, 2, 1218), (19, 7, 3, 1218), (19, 7, 4, 1218),
   (19, 7, 5, 1218), (19, 7, 6, 1008)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c4_pass :
    ∀ e ∈ certRowsW_19_43_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1150), (19, 8, 1, 1150), (19, 8, 2, 1150), (19, 8, 3, 1150), (19, 8, 4, 1150),
   (19, 8, 5, 1150), (19, 8, 6, 1150), (19, 8, 7, 962)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c5_pass :
    ∀ e ∈ certRowsW_19_43_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1065), (19, 9, 1, 1065), (19, 9, 2, 1065), (19, 9, 3, 1065), (19, 9, 4, 1065),
   (19, 9, 5, 1065), (19, 9, 6, 1065), (19, 9, 7, 1065), (19, 9, 8, 894)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c6_pass :
    ∀ e ∈ certRowsW_19_43_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 965), (19, 10, 1, 965), (19, 10, 2, 965), (19, 10, 3, 965), (19, 10, 4, 965),
   (19, 10, 5, 965), (19, 10, 6, 965), (19, 10, 7, 965), (19, 10, 8, 965), (19, 10, 9, 809)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c7_pass :
    ∀ e ∈ certRowsW_19_43_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 854), (19, 11, 1, 854), (19, 11, 2, 854), (19, 11, 3, 854), (19, 11, 4, 854),
   (19, 11, 5, 854), (19, 11, 6, 854), (19, 11, 7, 854), (19, 11, 8, 854), (19, 11, 9, 854),
   (19, 11, 10, 709)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c8_pass :
    ∀ e ∈ certRowsW_19_43_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c8 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 735), (19, 12, 1, 735), (19, 12, 2, 735), (19, 12, 3, 735), (19, 12, 4, 735),
   (19, 12, 5, 735), (19, 12, 6, 735), (19, 12, 7, 735), (19, 12, 8, 735), (19, 12, 9, 735),
   (19, 12, 10, 735), (19, 12, 11, 598)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c9_pass :
    ∀ e ∈ certRowsW_19_43_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c9 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 609), (19, 13, 1, 609), (19, 13, 2, 609), (19, 13, 3, 609), (19, 13, 4, 609),
   (19, 13, 5, 609), (19, 13, 6, 609), (19, 13, 7, 609), (19, 13, 8, 609), (19, 13, 9, 609),
   (19, 13, 10, 609), (19, 13, 11, 609)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c10_pass :
    ∀ e ∈ certRowsW_19_43_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c10 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 479)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c11_pass :
    ∀ e ∈ certRowsW_19_43_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c11 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 480), (19, 14, 1, 480), (19, 14, 2, 480), (19, 14, 3, 480), (19, 14, 4, 480),
   (19, 14, 5, 480), (19, 14, 6, 480), (19, 14, 7, 480), (19, 14, 8, 480), (19, 14, 9, 480),
   (19, 14, 10, 480), (19, 14, 11, 480)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c12_pass :
    ∀ e ∈ certRowsW_19_43_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c12 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 480), (19, 14, 13, 353)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c13_pass :
    ∀ e ∈ certRowsW_19_43_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c13 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 350), (19, 15, 1, 350), (19, 15, 2, 350), (19, 15, 3, 350), (19, 15, 4, 350),
   (19, 15, 5, 350), (19, 15, 6, 350), (19, 15, 7, 350), (19, 15, 8, 350), (19, 15, 9, 350),
   (19, 15, 10, 350), (19, 15, 11, 350)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c14_pass :
    ∀ e ∈ certRowsW_19_43_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c14 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 350), (19, 15, 13, 350), (19, 15, 14, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c15_pass :
    ∀ e ∈ certRowsW_19_43_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c15 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 225), (19, 16, 1, 225), (19, 16, 2, 225), (19, 16, 3, 225), (19, 16, 4, 225),
   (19, 16, 5, 225), (19, 16, 6, 225), (19, 16, 7, 225), (19, 16, 8, 225), (19, 16, 9, 225),
   (19, 16, 10, 225), (19, 16, 11, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c16_pass :
    ∀ e ∈ certRowsW_19_43_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c16 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 225), (19, 16, 13, 225), (19, 16, 14, 181), (19, 16, 15, 94)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c17_pass :
    ∀ e ∈ certRowsW_19_43_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c17 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_43_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 11, 71), (19, 17, 12, 64), (19, 17, 13, 54), (19, 17, 14, 40), (19, 17, 15, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_43_16_c18_pass :
    ∀ e ∈ certRowsW_19_43_16_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c18 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1264), (19, 4, 1, 1264), (19, 4, 2, 1264)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c0_pass :
    ∀ e ∈ certRowsW_19_23_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1277), (19, 5, 1, 1277), (19, 5, 2, 1277), (19, 5, 3, 1277), (19, 5, 4, 1008)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c1_pass :
    ∀ e ∈ certRowsW_19_23_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1257), (19, 6, 1, 1257), (19, 6, 2, 1257), (19, 6, 3, 1257), (19, 6, 4, 1257),
   (19, 6, 5, 1021)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c2_pass :
    ∀ e ∈ certRowsW_19_23_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1211), (19, 7, 1, 1211), (19, 7, 2, 1211), (19, 7, 3, 1211), (19, 7, 4, 1211),
   (19, 7, 5, 1211), (19, 7, 6, 1001)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c3_pass :
    ∀ e ∈ certRowsW_19_23_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1143), (19, 8, 1, 1143), (19, 8, 2, 1143), (19, 8, 3, 1143), (19, 8, 4, 1143),
   (19, 8, 5, 1143), (19, 8, 6, 1143), (19, 8, 7, 955)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c4_pass :
    ∀ e ∈ certRowsW_19_23_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1058), (19, 9, 1, 1058), (19, 9, 2, 1058), (19, 9, 3, 1058), (19, 9, 4, 1058),
   (19, 9, 5, 1058), (19, 9, 6, 1058), (19, 9, 7, 1058), (19, 9, 8, 887)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c5_pass :
    ∀ e ∈ certRowsW_19_23_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 959), (19, 10, 1, 959), (19, 10, 2, 959), (19, 10, 3, 959), (19, 10, 4, 959),
   (19, 10, 5, 959), (19, 10, 6, 959), (19, 10, 7, 959), (19, 10, 8, 959), (19, 10, 9, 802)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c6_pass :
    ∀ e ∈ certRowsW_19_23_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 848), (19, 11, 1, 848), (19, 11, 2, 848), (19, 11, 3, 848), (19, 11, 4, 848),
   (19, 11, 5, 848), (19, 11, 6, 848), (19, 11, 7, 848), (19, 11, 8, 848), (19, 11, 9, 848),
   (19, 11, 10, 703)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c7_pass :
    ∀ e ∈ certRowsW_19_23_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 729), (19, 12, 1, 729), (19, 12, 2, 729), (19, 12, 3, 729), (19, 12, 4, 729),
   (19, 12, 5, 729), (19, 12, 6, 729), (19, 12, 7, 729), (19, 12, 8, 729), (19, 12, 9, 729),
   (19, 12, 10, 729), (19, 12, 11, 592)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c8_pass :
    ∀ e ∈ certRowsW_19_23_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 604), (19, 13, 1, 604), (19, 13, 2, 604), (19, 13, 3, 604), (19, 13, 4, 604),
   (19, 13, 5, 604), (19, 13, 6, 604), (19, 13, 7, 604), (19, 13, 8, 604), (19, 13, 9, 604),
   (19, 13, 10, 604), (19, 13, 11, 604)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c9_pass :
    ∀ e ∈ certRowsW_19_23_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c9 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c10_pass :
    ∀ e ∈ certRowsW_19_23_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c10 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 475), (19, 14, 1, 475), (19, 14, 2, 475), (19, 14, 3, 475), (19, 14, 4, 475),
   (19, 14, 5, 475), (19, 14, 6, 475), (19, 14, 7, 475), (19, 14, 8, 475), (19, 14, 9, 475),
   (19, 14, 10, 475), (19, 14, 11, 475)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c11_pass :
    ∀ e ∈ certRowsW_19_23_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c11 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 475), (19, 14, 13, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c12_pass :
    ∀ e ∈ certRowsW_19_23_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c12 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 346), (19, 15, 1, 346), (19, 15, 2, 346), (19, 15, 3, 346), (19, 15, 4, 346),
   (19, 15, 5, 346), (19, 15, 6, 346), (19, 15, 7, 346), (19, 15, 8, 346), (19, 15, 9, 346),
   (19, 15, 10, 346), (19, 15, 11, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c13_pass :
    ∀ e ∈ certRowsW_19_23_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c13 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 346), (19, 15, 13, 346), (19, 15, 14, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c14_pass :
    ∀ e ∈ certRowsW_19_23_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c14 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 222), (19, 16, 1, 222), (19, 16, 2, 222), (19, 16, 3, 222), (19, 16, 4, 222),
   (19, 16, 5, 222), (19, 16, 6, 222), (19, 16, 7, 222), (19, 16, 8, 222), (19, 16, 9, 222),
   (19, 16, 10, 222), (19, 16, 11, 222)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c15_pass :
    ∀ e ∈ certRowsW_19_23_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c15 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 222), (19, 16, 13, 222), (19, 16, 14, 177), (19, 16, 15, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c16_pass :
    ∀ e ∈ certRowsW_19_23_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c16 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_23_8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 11, 69), (19, 17, 12, 61), (19, 17, 13, 51), (19, 17, 14, 37), (19, 17, 15, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_23_8_c17_pass :
    ∀ e ∈ certRowsW_19_23_8_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_23_8_c17 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_19_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1260), (19, 4, 1, 1260), (19, 4, 2, 1260)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c0_pass :
    ∀ e ∈ certRowsW_19_49_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1270), (19, 5, 1, 1270), (19, 5, 2, 1270), (19, 5, 3, 1270), (19, 5, 4, 1004)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c1_pass :
    ∀ e ∈ certRowsW_19_49_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1250), (19, 6, 1, 1250), (19, 6, 2, 1250), (19, 6, 3, 1250), (19, 6, 4, 1250),
   (19, 6, 5, 1014)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c2_pass :
    ∀ e ∈ certRowsW_19_49_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1204), (19, 7, 1, 1204), (19, 7, 2, 1204), (19, 7, 3, 1204), (19, 7, 4, 1204),
   (19, 7, 5, 1204), (19, 7, 6, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c3_pass :
    ∀ e ∈ certRowsW_19_49_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1137), (19, 8, 1, 1137), (19, 8, 2, 1137), (19, 8, 3, 1137), (19, 8, 4, 1137),
   (19, 8, 5, 1137), (19, 8, 6, 1137), (19, 8, 7, 948)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c4_pass :
    ∀ e ∈ certRowsW_19_49_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1052), (19, 9, 1, 1052), (19, 9, 2, 1052), (19, 9, 3, 1052), (19, 9, 4, 1052),
   (19, 9, 5, 1052), (19, 9, 6, 1052), (19, 9, 7, 1052), (19, 9, 8, 881)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c5_pass :
    ∀ e ∈ certRowsW_19_49_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 953), (19, 10, 1, 953), (19, 10, 2, 953), (19, 10, 3, 953), (19, 10, 4, 953),
   (19, 10, 5, 953), (19, 10, 6, 953), (19, 10, 7, 953), (19, 10, 8, 953), (19, 10, 9, 796)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c6_pass :
    ∀ e ∈ certRowsW_19_49_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 843), (19, 11, 1, 843), (19, 11, 2, 843), (19, 11, 3, 843), (19, 11, 4, 843),
   (19, 11, 5, 843), (19, 11, 6, 843), (19, 11, 7, 843), (19, 11, 8, 843), (19, 11, 9, 843),
   (19, 11, 10, 697)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c7_pass :
    ∀ e ∈ certRowsW_19_49_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 724), (19, 12, 1, 724), (19, 12, 2, 724), (19, 12, 3, 724), (19, 12, 4, 724),
   (19, 12, 5, 724), (19, 12, 6, 724), (19, 12, 7, 724), (19, 12, 8, 724), (19, 12, 9, 724),
   (19, 12, 10, 724), (19, 12, 11, 587)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c8_pass :
    ∀ e ∈ certRowsW_19_49_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 599), (19, 13, 1, 599), (19, 13, 2, 599), (19, 13, 3, 599), (19, 13, 4, 599),
   (19, 13, 5, 599), (19, 13, 6, 599), (19, 13, 7, 599), (19, 13, 8, 599), (19, 13, 9, 599),
   (19, 13, 10, 599), (19, 13, 11, 599)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c9_pass :
    ∀ e ∈ certRowsW_19_49_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c10_pass :
    ∀ e ∈ certRowsW_19_49_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c10 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 471), (19, 14, 1, 471), (19, 14, 2, 471), (19, 14, 3, 471), (19, 14, 4, 471),
   (19, 14, 5, 471), (19, 14, 6, 471), (19, 14, 7, 471), (19, 14, 8, 471), (19, 14, 9, 471),
   (19, 14, 10, 471), (19, 14, 11, 471)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c11_pass :
    ∀ e ∈ certRowsW_19_49_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c11 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 471), (19, 14, 13, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c12_pass :
    ∀ e ∈ certRowsW_19_49_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c12 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 343), (19, 15, 1, 343), (19, 15, 2, 343), (19, 15, 3, 343), (19, 15, 4, 343),
   (19, 15, 5, 343), (19, 15, 6, 343), (19, 15, 7, 343), (19, 15, 8, 343), (19, 15, 9, 343),
   (19, 15, 10, 343), (19, 15, 11, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c13_pass :
    ∀ e ∈ certRowsW_19_49_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c13 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 343), (19, 15, 13, 343), (19, 15, 14, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c14_pass :
    ∀ e ∈ certRowsW_19_49_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c14 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 219), (19, 16, 1, 219), (19, 16, 2, 219), (19, 16, 3, 219), (19, 16, 4, 219),
   (19, 16, 5, 219), (19, 16, 6, 219), (19, 16, 7, 219), (19, 16, 8, 219), (19, 16, 9, 219),
   (19, 16, 10, 219), (19, 16, 11, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c15_pass :
    ∀ e ∈ certRowsW_19_49_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c15 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 219), (19, 16, 13, 219), (19, 16, 14, 174), (19, 16, 15, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c16_pass :
    ∀ e ∈ certRowsW_19_49_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c16 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_49_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 10, 72), (19, 17, 11, 66), (19, 17, 12, 59), (19, 17, 13, 49), (19, 17, 14, 34),
   (19, 17, 15, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_49_16_c17_pass :
    ∀ e ∈ certRowsW_19_49_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_49_16_c17 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1258), (19, 4, 1, 1258), (19, 4, 2, 1258)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c0_pass :
    ∀ e ∈ certRowsW_19_51_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c0 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1266), (19, 5, 1, 1266), (19, 5, 2, 1266), (19, 5, 3, 1266), (19, 5, 4, 1002)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c1_pass :
    ∀ e ∈ certRowsW_19_51_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c1 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1246), (19, 6, 1, 1246), (19, 6, 2, 1246), (19, 6, 3, 1246), (19, 6, 4, 1246),
   (19, 6, 5, 1010)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c2_pass :
    ∀ e ∈ certRowsW_19_51_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c2 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1200), (19, 7, 1, 1200), (19, 7, 2, 1200), (19, 7, 3, 1200), (19, 7, 4, 1200),
   (19, 7, 5, 1200), (19, 7, 6, 990)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c3_pass :
    ∀ e ∈ certRowsW_19_51_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c3 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1133), (19, 8, 1, 1133), (19, 8, 2, 1133), (19, 8, 3, 1133), (19, 8, 4, 1133),
   (19, 8, 5, 1133), (19, 8, 6, 1133), (19, 8, 7, 944)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c4_pass :
    ∀ e ∈ certRowsW_19_51_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c4 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1048), (19, 9, 1, 1048), (19, 9, 2, 1048), (19, 9, 3, 1048), (19, 9, 4, 1048),
   (19, 9, 5, 1048), (19, 9, 6, 1048), (19, 9, 7, 1048), (19, 9, 8, 877)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c5_pass :
    ∀ e ∈ certRowsW_19_51_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c5 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 949), (19, 10, 1, 949), (19, 10, 2, 949), (19, 10, 3, 949), (19, 10, 4, 949),
   (19, 10, 5, 949), (19, 10, 6, 949), (19, 10, 7, 949), (19, 10, 8, 949), (19, 10, 9, 792)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c6_pass :
    ∀ e ∈ certRowsW_19_51_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c6 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 839), (19, 11, 1, 839), (19, 11, 2, 839), (19, 11, 3, 839), (19, 11, 4, 839),
   (19, 11, 5, 839), (19, 11, 6, 839), (19, 11, 7, 839), (19, 11, 8, 839), (19, 11, 9, 839),
   (19, 11, 10, 693)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c7_pass :
    ∀ e ∈ certRowsW_19_51_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c7 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 721), (19, 12, 1, 721), (19, 12, 2, 721), (19, 12, 3, 721), (19, 12, 4, 721),
   (19, 12, 5, 721), (19, 12, 6, 721), (19, 12, 7, 721), (19, 12, 8, 721), (19, 12, 9, 721),
   (19, 12, 10, 721), (19, 12, 11, 583)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c8_pass :
    ∀ e ∈ certRowsW_19_51_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c8 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 596), (19, 13, 1, 596), (19, 13, 2, 596), (19, 13, 3, 596), (19, 13, 4, 596),
   (19, 13, 5, 596), (19, 13, 6, 596), (19, 13, 7, 596), (19, 13, 8, 596), (19, 13, 9, 596),
   (19, 13, 10, 596), (19, 13, 11, 596)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c9_pass :
    ∀ e ∈ certRowsW_19_51_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c9 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c10_pass :
    ∀ e ∈ certRowsW_19_51_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c10 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 468), (19, 14, 1, 468), (19, 14, 2, 468), (19, 14, 3, 468), (19, 14, 4, 468),
   (19, 14, 5, 468), (19, 14, 6, 468), (19, 14, 7, 468), (19, 14, 8, 468), (19, 14, 9, 468),
   (19, 14, 10, 468), (19, 14, 11, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c11_pass :
    ∀ e ∈ certRowsW_19_51_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c11 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 468), (19, 14, 13, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c12_pass :
    ∀ e ∈ certRowsW_19_51_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c12 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 340), (19, 15, 1, 340), (19, 15, 2, 340), (19, 15, 3, 340), (19, 15, 4, 340),
   (19, 15, 5, 340), (19, 15, 6, 340), (19, 15, 7, 340), (19, 15, 8, 340), (19, 15, 9, 340),
   (19, 15, 10, 340), (19, 15, 11, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c13_pass :
    ∀ e ∈ certRowsW_19_51_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c13 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 340), (19, 15, 13, 340), (19, 15, 14, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c14_pass :
    ∀ e ∈ certRowsW_19_51_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c14 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 218), (19, 16, 1, 218), (19, 16, 2, 218), (19, 16, 3, 218), (19, 16, 4, 218),
   (19, 16, 5, 218), (19, 16, 6, 218), (19, 16, 7, 218), (19, 16, 8, 218), (19, 16, 9, 218),
   (19, 16, 10, 218), (19, 16, 11, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c15_pass :
    ∀ e ∈ certRowsW_19_51_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c15 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 218), (19, 16, 13, 218), (19, 16, 14, 172), (19, 16, 15, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c16_pass :
    ∀ e ∈ certRowsW_19_51_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c16 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_51_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 10, 70), (19, 17, 11, 65), (19, 17, 12, 58), (19, 17, 13, 48), (19, 17, 14, 33),
   (19, 17, 15, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_51_16_c17_pass :
    ∀ e ∈ certRowsW_19_51_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_51_16_c17 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1262), (19, 5, 1, 1262), (19, 5, 2, 1262), (19, 5, 3, 1262)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c0_pass :
    ∀ e ∈ certRowsW_19_53_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c0 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1242), (19, 6, 1, 1242), (19, 6, 2, 1242), (19, 6, 3, 1242), (19, 6, 4, 1242),
   (19, 6, 5, 1006)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c1_pass :
    ∀ e ∈ certRowsW_19_53_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c1 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1196), (19, 7, 1, 1196), (19, 7, 2, 1196), (19, 7, 3, 1196), (19, 7, 4, 1196),
   (19, 7, 5, 1196), (19, 7, 6, 986)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c2_pass :
    ∀ e ∈ certRowsW_19_53_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c2 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1129), (19, 8, 1, 1129), (19, 8, 2, 1129), (19, 8, 3, 1129), (19, 8, 4, 1129),
   (19, 8, 5, 1129), (19, 8, 6, 1129), (19, 8, 7, 940)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c3_pass :
    ∀ e ∈ certRowsW_19_53_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c3 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1044), (19, 9, 1, 1044), (19, 9, 2, 1044), (19, 9, 3, 1044), (19, 9, 4, 1044),
   (19, 9, 5, 1044), (19, 9, 6, 1044), (19, 9, 7, 1044), (19, 9, 8, 873)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c4_pass :
    ∀ e ∈ certRowsW_19_53_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c4 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 946), (19, 10, 1, 946), (19, 10, 2, 946), (19, 10, 3, 946), (19, 10, 4, 946),
   (19, 10, 5, 946), (19, 10, 6, 946), (19, 10, 7, 946), (19, 10, 8, 946), (19, 10, 9, 788)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c5_pass :
    ∀ e ∈ certRowsW_19_53_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c5 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 836), (19, 11, 1, 836), (19, 11, 2, 836), (19, 11, 3, 836), (19, 11, 4, 836),
   (19, 11, 5, 836), (19, 11, 6, 836), (19, 11, 7, 836), (19, 11, 8, 836), (19, 11, 9, 836),
   (19, 11, 10, 690)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c6_pass :
    ∀ e ∈ certRowsW_19_53_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c6 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 717), (19, 12, 1, 717), (19, 12, 2, 717), (19, 12, 3, 717), (19, 12, 4, 717),
   (19, 12, 5, 717), (19, 12, 6, 717), (19, 12, 7, 717), (19, 12, 8, 717), (19, 12, 9, 717),
   (19, 12, 10, 717), (19, 12, 11, 580)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c7_pass :
    ∀ e ∈ certRowsW_19_53_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c7 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 593), (19, 13, 1, 593), (19, 13, 2, 593), (19, 13, 3, 593), (19, 13, 4, 593),
   (19, 13, 5, 593), (19, 13, 6, 593), (19, 13, 7, 593), (19, 13, 8, 593), (19, 13, 9, 593),
   (19, 13, 10, 593), (19, 13, 11, 593)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c8_pass :
    ∀ e ∈ certRowsW_19_53_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c8 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c9_pass :
    ∀ e ∈ certRowsW_19_53_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c9 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 466), (19, 14, 1, 466), (19, 14, 2, 466), (19, 14, 3, 466), (19, 14, 4, 466),
   (19, 14, 5, 466), (19, 14, 6, 466), (19, 14, 7, 466), (19, 14, 8, 466), (19, 14, 9, 466),
   (19, 14, 10, 466), (19, 14, 11, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c10_pass :
    ∀ e ∈ certRowsW_19_53_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c10 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 466), (19, 14, 13, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c11_pass :
    ∀ e ∈ certRowsW_19_53_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c11 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 338), (19, 15, 1, 338), (19, 15, 2, 338), (19, 15, 3, 338), (19, 15, 4, 338),
   (19, 15, 5, 338), (19, 15, 6, 338), (19, 15, 7, 338), (19, 15, 8, 338), (19, 15, 9, 338),
   (19, 15, 10, 338), (19, 15, 11, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c12_pass :
    ∀ e ∈ certRowsW_19_53_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c12 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 338), (19, 15, 13, 338), (19, 15, 14, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c13_pass :
    ∀ e ∈ certRowsW_19_53_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c13 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 216), (19, 16, 1, 216), (19, 16, 2, 216), (19, 16, 3, 216), (19, 16, 4, 216),
   (19, 16, 5, 216), (19, 16, 6, 216), (19, 16, 7, 216), (19, 16, 8, 216), (19, 16, 9, 216),
   (19, 16, 10, 216), (19, 16, 11, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c14_pass :
    ∀ e ∈ certRowsW_19_53_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c14 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 216), (19, 16, 13, 216), (19, 16, 15, 82)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c15_pass :
    ∀ e ∈ certRowsW_19_53_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c15 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_53_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 11, 64), (19, 17, 14, 32), (19, 17, 15, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_53_16_c16_pass :
    ∀ e ∈ certRowsW_19_53_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_53_16_c16 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_19_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1256), (19, 4, 1, 1256), (19, 4, 2, 1256)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c0_pass :
    ∀ e ∈ certRowsW_19_27_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1260), (19, 5, 1, 1260), (19, 5, 2, 1260), (19, 5, 3, 1260), (19, 5, 4, 1000)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c1_pass :
    ∀ e ∈ certRowsW_19_27_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1240), (19, 6, 1, 1240), (19, 6, 2, 1240), (19, 6, 3, 1240), (19, 6, 4, 1240),
   (19, 6, 5, 1004)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c2_pass :
    ∀ e ∈ certRowsW_19_27_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1194), (19, 7, 1, 1194), (19, 7, 2, 1194), (19, 7, 3, 1194), (19, 7, 4, 1194),
   (19, 7, 5, 1194), (19, 7, 6, 984)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c3_pass :
    ∀ e ∈ certRowsW_19_27_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1127), (19, 8, 1, 1127), (19, 8, 2, 1127), (19, 8, 3, 1127), (19, 8, 4, 1127),
   (19, 8, 5, 1127), (19, 8, 6, 1127), (19, 8, 7, 938)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c4_pass :
    ∀ e ∈ certRowsW_19_27_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1042), (19, 9, 1, 1042), (19, 9, 2, 1042), (19, 9, 3, 1042), (19, 9, 4, 1042),
   (19, 9, 5, 1042), (19, 9, 6, 1042), (19, 9, 7, 1042), (19, 9, 8, 871)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c5_pass :
    ∀ e ∈ certRowsW_19_27_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 944), (19, 10, 1, 944), (19, 10, 2, 944), (19, 10, 3, 944), (19, 10, 4, 944),
   (19, 10, 5, 944), (19, 10, 6, 944), (19, 10, 7, 944), (19, 10, 8, 944), (19, 10, 9, 786)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c6_pass :
    ∀ e ∈ certRowsW_19_27_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 834), (19, 11, 1, 834), (19, 11, 2, 834), (19, 11, 3, 834), (19, 11, 4, 834),
   (19, 11, 5, 834), (19, 11, 6, 834), (19, 11, 7, 834), (19, 11, 8, 834), (19, 11, 9, 834),
   (19, 11, 10, 688)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c7_pass :
    ∀ e ∈ certRowsW_19_27_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 716), (19, 12, 1, 716), (19, 12, 2, 716), (19, 12, 3, 716), (19, 12, 4, 716),
   (19, 12, 5, 716), (19, 12, 6, 716), (19, 12, 7, 716), (19, 12, 8, 716), (19, 12, 9, 716),
   (19, 12, 10, 716), (19, 12, 11, 578)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c8_pass :
    ∀ e ∈ certRowsW_19_27_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 592), (19, 13, 1, 592), (19, 13, 2, 592), (19, 13, 3, 592), (19, 13, 4, 592),
   (19, 13, 5, 592), (19, 13, 6, 592), (19, 13, 7, 592), (19, 13, 8, 592), (19, 13, 9, 592),
   (19, 13, 10, 592), (19, 13, 11, 592)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c9_pass :
    ∀ e ∈ certRowsW_19_27_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c10_pass :
    ∀ e ∈ certRowsW_19_27_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 464), (19, 14, 1, 464), (19, 14, 2, 464), (19, 14, 3, 464), (19, 14, 4, 464),
   (19, 14, 5, 464), (19, 14, 6, 464), (19, 14, 7, 464), (19, 14, 8, 464), (19, 14, 9, 464),
   (19, 14, 10, 464), (19, 14, 11, 464)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c11_pass :
    ∀ e ∈ certRowsW_19_27_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 464), (19, 14, 13, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c12_pass :
    ∀ e ∈ certRowsW_19_27_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 337), (19, 15, 1, 337), (19, 15, 2, 337), (19, 15, 3, 337), (19, 15, 4, 337),
   (19, 15, 5, 337), (19, 15, 6, 337), (19, 15, 7, 337), (19, 15, 8, 337), (19, 15, 9, 337),
   (19, 15, 10, 337), (19, 15, 11, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c13_pass :
    ∀ e ∈ certRowsW_19_27_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 337), (19, 15, 13, 337), (19, 15, 14, 208)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c14_pass :
    ∀ e ∈ certRowsW_19_27_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 215), (19, 16, 1, 215), (19, 16, 2, 215), (19, 16, 3, 215), (19, 16, 4, 215),
   (19, 16, 5, 215), (19, 16, 6, 215), (19, 16, 7, 215), (19, 16, 8, 215), (19, 16, 9, 215),
   (19, 16, 10, 215), (19, 16, 11, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c15_pass :
    ∀ e ∈ certRowsW_19_27_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 215), (19, 16, 13, 215), (19, 16, 14, 170), (19, 16, 15, 81)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c16_pass :
    ∀ e ∈ certRowsW_19_27_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_27_8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 10, 69), (19, 17, 11, 63), (19, 17, 12, 56), (19, 17, 13, 46), (19, 17, 14, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_27_8_c17_pass :
    ∀ e ∈ certRowsW_19_27_8_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c17 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_55_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1258), (19, 5, 1, 1258), (19, 5, 2, 1258), (19, 5, 3, 1258)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c0_pass :
    ∀ e ∈ certRowsW_19_55_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c0 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1238), (19, 6, 1, 1238), (19, 6, 2, 1238), (19, 6, 3, 1238), (19, 6, 4, 1238),
   (19, 6, 5, 1002)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c1_pass :
    ∀ e ∈ certRowsW_19_55_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c1 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1192), (19, 7, 1, 1192), (19, 7, 2, 1192), (19, 7, 3, 1192), (19, 7, 4, 1192),
   (19, 7, 5, 1192), (19, 7, 6, 982)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c2_pass :
    ∀ e ∈ certRowsW_19_55_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c2 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1125), (19, 8, 1, 1125), (19, 8, 2, 1125), (19, 8, 3, 1125), (19, 8, 4, 1125),
   (19, 8, 5, 1125), (19, 8, 6, 1125), (19, 8, 7, 936)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c3_pass :
    ∀ e ∈ certRowsW_19_55_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c3 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1041), (19, 9, 1, 1041), (19, 9, 2, 1041), (19, 9, 3, 1041), (19, 9, 4, 1041),
   (19, 9, 5, 1041), (19, 9, 6, 1041), (19, 9, 7, 1041), (19, 9, 8, 869)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c4_pass :
    ∀ e ∈ certRowsW_19_55_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c4 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 942), (19, 10, 1, 942), (19, 10, 2, 942), (19, 10, 3, 942), (19, 10, 4, 942),
   (19, 10, 5, 942), (19, 10, 6, 942), (19, 10, 7, 942), (19, 10, 8, 942), (19, 10, 9, 785)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c5_pass :
    ∀ e ∈ certRowsW_19_55_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c5 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 832), (19, 11, 1, 832), (19, 11, 2, 832), (19, 11, 3, 832), (19, 11, 4, 832),
   (19, 11, 5, 832), (19, 11, 6, 832), (19, 11, 7, 832), (19, 11, 8, 832), (19, 11, 9, 832),
   (19, 11, 10, 686)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c6_pass :
    ∀ e ∈ certRowsW_19_55_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c6 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 714), (19, 12, 1, 714), (19, 12, 2, 714), (19, 12, 3, 714), (19, 12, 4, 714),
   (19, 12, 5, 714), (19, 12, 6, 714), (19, 12, 7, 714), (19, 12, 8, 714), (19, 12, 9, 714),
   (19, 12, 10, 714), (19, 12, 11, 576)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c7_pass :
    ∀ e ∈ certRowsW_19_55_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c7 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 590), (19, 13, 1, 590), (19, 13, 2, 590), (19, 13, 3, 590), (19, 13, 4, 590),
   (19, 13, 5, 590), (19, 13, 6, 590), (19, 13, 7, 590), (19, 13, 8, 590), (19, 13, 9, 590),
   (19, 13, 10, 590), (19, 13, 11, 590)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c8_pass :
    ∀ e ∈ certRowsW_19_55_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c8 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c9_pass :
    ∀ e ∈ certRowsW_19_55_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c9 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 463), (19, 14, 1, 463), (19, 14, 2, 463), (19, 14, 3, 463), (19, 14, 4, 463),
   (19, 14, 5, 463), (19, 14, 6, 463), (19, 14, 7, 463), (19, 14, 8, 463), (19, 14, 9, 463),
   (19, 14, 10, 463), (19, 14, 11, 463)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c10_pass :
    ∀ e ∈ certRowsW_19_55_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c10 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 463), (19, 14, 13, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c11_pass :
    ∀ e ∈ certRowsW_19_55_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c11 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 336), (19, 15, 1, 336), (19, 15, 2, 336), (19, 15, 3, 336), (19, 15, 4, 336),
   (19, 15, 5, 336), (19, 15, 6, 336), (19, 15, 7, 336), (19, 15, 8, 336), (19, 15, 9, 336),
   (19, 15, 10, 336), (19, 15, 11, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c12_pass :
    ∀ e ∈ certRowsW_19_55_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c12 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 336), (19, 15, 13, 336), (19, 15, 14, 207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c13_pass :
    ∀ e ∈ certRowsW_19_55_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c13 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 14, 169), (19, 16, 15, 80)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c14_pass :
    ∀ e ∈ certRowsW_19_55_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c14 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_55_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 10, 68), (19, 17, 13, 45), (19, 17, 15, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_55_16_c15_pass :
    ∀ e ∈ certRowsW_19_55_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_55_16_c15 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_19_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1255), (19, 4, 1, 1255), (19, 4, 2, 1255)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c0_pass :
    ∀ e ∈ certRowsW_19_7_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1256), (19, 5, 1, 1256), (19, 5, 2, 1256), (19, 5, 3, 1256), (19, 5, 4, 999)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c1_pass :
    ∀ e ∈ certRowsW_19_7_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1236), (19, 6, 1, 1236), (19, 6, 2, 1236), (19, 6, 3, 1236), (19, 6, 4, 1236),
   (19, 6, 5, 1000)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c2_pass :
    ∀ e ∈ certRowsW_19_7_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1190), (19, 7, 1, 1190), (19, 7, 2, 1190), (19, 7, 3, 1190), (19, 7, 4, 1190),
   (19, 7, 5, 1190), (19, 7, 6, 980)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c3_pass :
    ∀ e ∈ certRowsW_19_7_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1123), (19, 8, 1, 1123), (19, 8, 2, 1123), (19, 8, 3, 1123), (19, 8, 4, 1123),
   (19, 8, 5, 1123), (19, 8, 6, 1123), (19, 8, 7, 934)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c4_pass :
    ∀ e ∈ certRowsW_19_7_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1039), (19, 9, 1, 1039), (19, 9, 2, 1039), (19, 9, 3, 1039), (19, 9, 4, 1039),
   (19, 9, 5, 1039), (19, 9, 6, 1039), (19, 9, 7, 1039), (19, 9, 8, 867)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c5_pass :
    ∀ e ∈ certRowsW_19_7_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 940), (19, 10, 1, 940), (19, 10, 2, 940), (19, 10, 3, 940), (19, 10, 4, 940),
   (19, 10, 5, 940), (19, 10, 6, 940), (19, 10, 7, 940), (19, 10, 8, 940), (19, 10, 9, 783)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c6_pass :
    ∀ e ∈ certRowsW_19_7_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 831), (19, 11, 1, 831), (19, 11, 2, 831), (19, 11, 3, 831), (19, 11, 4, 831),
   (19, 11, 5, 831), (19, 11, 6, 831), (19, 11, 7, 831), (19, 11, 8, 831), (19, 11, 9, 831),
   (19, 11, 10, 684)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c7_pass :
    ∀ e ∈ certRowsW_19_7_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 713), (19, 12, 1, 713), (19, 12, 2, 713), (19, 12, 3, 713), (19, 12, 4, 713),
   (19, 12, 5, 713), (19, 12, 6, 713), (19, 12, 7, 713), (19, 12, 8, 713), (19, 12, 9, 713),
   (19, 12, 10, 713), (19, 12, 11, 575)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c8_pass :
    ∀ e ∈ certRowsW_19_7_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 589), (19, 13, 1, 589), (19, 13, 2, 589), (19, 13, 3, 589), (19, 13, 4, 589),
   (19, 13, 5, 589), (19, 13, 6, 589), (19, 13, 7, 589), (19, 13, 8, 589), (19, 13, 9, 589),
   (19, 13, 10, 589), (19, 13, 11, 589)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c9_pass :
    ∀ e ∈ certRowsW_19_7_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 457)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c10_pass :
    ∀ e ∈ certRowsW_19_7_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 462), (19, 14, 1, 462), (19, 14, 2, 462), (19, 14, 3, 462), (19, 14, 4, 462),
   (19, 14, 5, 462), (19, 14, 6, 462), (19, 14, 7, 462), (19, 14, 8, 462), (19, 14, 9, 462),
   (19, 14, 10, 462), (19, 14, 11, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c11_pass :
    ∀ e ∈ certRowsW_19_7_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 462), (19, 14, 13, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c12_pass :
    ∀ e ∈ certRowsW_19_7_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 335), (19, 15, 1, 335), (19, 15, 2, 335), (19, 15, 3, 335), (19, 15, 4, 335),
   (19, 15, 5, 335), (19, 15, 6, 335), (19, 15, 7, 335), (19, 15, 8, 335), (19, 15, 9, 335),
   (19, 15, 10, 335), (19, 15, 11, 335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c13_pass :
    ∀ e ∈ certRowsW_19_7_2_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 335), (19, 15, 13, 335), (19, 15, 14, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c14_pass :
    ∀ e ∈ certRowsW_19_7_2_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 214), (19, 16, 1, 214), (19, 16, 2, 214), (19, 16, 3, 214), (19, 16, 4, 214),
   (19, 16, 5, 214), (19, 16, 6, 214), (19, 16, 7, 214), (19, 16, 8, 214), (19, 16, 9, 214),
   (19, 16, 10, 214), (19, 16, 11, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c15_pass :
    ∀ e ∈ certRowsW_19_7_2_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 214), (19, 16, 13, 214), (19, 16, 14, 168), (19, 16, 15, 79)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c16_pass :
    ∀ e ∈ certRowsW_19_7_2_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_7_2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 9, 72), (19, 17, 10, 67), (19, 17, 11, 62), (19, 17, 12, 55), (19, 17, 13, 44),
   (19, 17, 14, 30), (19, 17, 15, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_7_2_c17_pass :
    ∀ e ∈ certRowsW_19_7_2_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_29_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1254), (19, 4, 1, 1254), (19, 4, 2, 1254)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c0_pass :
    ∀ e ∈ certRowsW_19_29_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1253), (19, 5, 1, 1253), (19, 5, 2, 1253), (19, 5, 3, 1253), (19, 5, 4, 998)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c1_pass :
    ∀ e ∈ certRowsW_19_29_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1233), (19, 6, 1, 1233), (19, 6, 2, 1233), (19, 6, 3, 1233), (19, 6, 4, 1233),
   (19, 6, 5, 997)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c2_pass :
    ∀ e ∈ certRowsW_19_29_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1187), (19, 7, 1, 1187), (19, 7, 2, 1187), (19, 7, 3, 1187), (19, 7, 4, 1187),
   (19, 7, 5, 1187), (19, 7, 6, 977)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c3_pass :
    ∀ e ∈ certRowsW_19_29_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1120), (19, 8, 1, 1120), (19, 8, 2, 1120), (19, 8, 3, 1120), (19, 8, 4, 1120),
   (19, 8, 5, 1120), (19, 8, 6, 1120), (19, 8, 7, 931)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c4_pass :
    ∀ e ∈ certRowsW_19_29_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1035), (19, 9, 1, 1035), (19, 9, 2, 1035), (19, 9, 3, 1035), (19, 9, 4, 1035),
   (19, 9, 5, 1035), (19, 9, 6, 1035), (19, 9, 7, 1035), (19, 9, 8, 864)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c5_pass :
    ∀ e ∈ certRowsW_19_29_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 937), (19, 10, 1, 937), (19, 10, 2, 937), (19, 10, 3, 937), (19, 10, 4, 937),
   (19, 10, 5, 937), (19, 10, 6, 937), (19, 10, 7, 937), (19, 10, 8, 937), (19, 10, 9, 779)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c6_pass :
    ∀ e ∈ certRowsW_19_29_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 828), (19, 11, 1, 828), (19, 11, 2, 828), (19, 11, 3, 828), (19, 11, 4, 828),
   (19, 11, 5, 828), (19, 11, 6, 828), (19, 11, 7, 828), (19, 11, 8, 828), (19, 11, 9, 828),
   (19, 11, 10, 681)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c7_pass :
    ∀ e ∈ certRowsW_19_29_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 710), (19, 12, 1, 710), (19, 12, 2, 710), (19, 12, 3, 710), (19, 12, 4, 710),
   (19, 12, 5, 710), (19, 12, 6, 710), (19, 12, 7, 710), (19, 12, 8, 710), (19, 12, 9, 710),
   (19, 12, 10, 710), (19, 12, 11, 572)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c8_pass :
    ∀ e ∈ certRowsW_19_29_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 586), (19, 13, 1, 586), (19, 13, 2, 586), (19, 13, 3, 586), (19, 13, 4, 586),
   (19, 13, 5, 586), (19, 13, 6, 586), (19, 13, 7, 586), (19, 13, 8, 586), (19, 13, 9, 586),
   (19, 13, 10, 586), (19, 13, 11, 586)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c9_pass :
    ∀ e ∈ certRowsW_19_29_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 454)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c10_pass :
    ∀ e ∈ certRowsW_19_29_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 460), (19, 14, 1, 460), (19, 14, 2, 460), (19, 14, 3, 460), (19, 14, 4, 460),
   (19, 14, 5, 460), (19, 14, 6, 460), (19, 14, 7, 460), (19, 14, 8, 460), (19, 14, 9, 460),
   (19, 14, 10, 460), (19, 14, 11, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c11_pass :
    ∀ e ∈ certRowsW_19_29_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 460), (19, 14, 13, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c12_pass :
    ∀ e ∈ certRowsW_19_29_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 333), (19, 15, 1, 333), (19, 15, 2, 333), (19, 15, 3, 333), (19, 15, 4, 333),
   (19, 15, 5, 333), (19, 15, 6, 333), (19, 15, 7, 333), (19, 15, 8, 333), (19, 15, 9, 333),
   (19, 15, 10, 333), (19, 15, 11, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c13_pass :
    ∀ e ∈ certRowsW_19_29_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 333), (19, 15, 13, 333), (19, 15, 14, 204)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c14_pass :
    ∀ e ∈ certRowsW_19_29_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 212), (19, 16, 1, 212), (19, 16, 2, 212), (19, 16, 3, 212), (19, 16, 4, 212),
   (19, 16, 5, 212), (19, 16, 6, 212), (19, 16, 7, 212), (19, 16, 8, 212), (19, 16, 9, 212),
   (19, 16, 10, 212), (19, 16, 11, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c15_pass :
    ∀ e ∈ certRowsW_19_29_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 212), (19, 16, 13, 212), (19, 16, 14, 166), (19, 16, 15, 77)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c16_pass :
    ∀ e ∈ certRowsW_19_29_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_29_8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 9, 71), (19, 17, 10, 66), (19, 17, 11, 61), (19, 17, 12, 53), (19, 17, 13, 43),
   (19, 17, 14, 28), (19, 17, 15, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_29_8_c17_pass :
    ∀ e ∈ certRowsW_19_29_8_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_29_8_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1248), (19, 5, 1, 1248), (19, 5, 2, 1248), (19, 5, 3, 1248)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c0_pass :
    ∀ e ∈ certRowsW_19_31_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1225), (19, 6, 1, 1225), (19, 6, 2, 1225), (19, 6, 3, 1225), (19, 6, 4, 1225),
   (19, 6, 5, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c1_pass :
    ∀ e ∈ certRowsW_19_31_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1180), (19, 7, 1, 1180), (19, 7, 2, 1180), (19, 7, 3, 1180), (19, 7, 4, 1180),
   (19, 7, 5, 1180), (19, 7, 6, 969)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c2_pass :
    ∀ e ∈ certRowsW_19_31_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1113), (19, 8, 1, 1113), (19, 8, 2, 1113), (19, 8, 3, 1113), (19, 8, 4, 1113),
   (19, 8, 5, 1113), (19, 8, 6, 1113), (19, 8, 7, 924)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c3_pass :
    ∀ e ∈ certRowsW_19_31_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1029), (19, 9, 1, 1029), (19, 9, 2, 1029), (19, 9, 3, 1029), (19, 9, 4, 1029),
   (19, 9, 5, 1029), (19, 9, 6, 1029), (19, 9, 7, 1029), (19, 9, 8, 857)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c4_pass :
    ∀ e ∈ certRowsW_19_31_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 931), (19, 10, 1, 931), (19, 10, 2, 931), (19, 10, 3, 931), (19, 10, 4, 931),
   (19, 10, 5, 931), (19, 10, 6, 931), (19, 10, 7, 931), (19, 10, 8, 931), (19, 10, 9, 773)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c5_pass :
    ∀ e ∈ certRowsW_19_31_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 822), (19, 11, 1, 822), (19, 11, 2, 822), (19, 11, 3, 822), (19, 11, 4, 822),
   (19, 11, 5, 822), (19, 11, 6, 822), (19, 11, 7, 822), (19, 11, 8, 822), (19, 11, 9, 822),
   (19, 11, 10, 675)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c6_pass :
    ∀ e ∈ certRowsW_19_31_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 705), (19, 12, 1, 705), (19, 12, 2, 705), (19, 12, 3, 705), (19, 12, 4, 705),
   (19, 12, 5, 705), (19, 12, 6, 705), (19, 12, 7, 705), (19, 12, 8, 705), (19, 12, 9, 705),
   (19, 12, 10, 705), (19, 12, 11, 566)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c7_pass :
    ∀ e ∈ certRowsW_19_31_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 582), (19, 13, 1, 582), (19, 13, 2, 582), (19, 13, 3, 582), (19, 13, 4, 582),
   (19, 13, 5, 582), (19, 13, 6, 582), (19, 13, 7, 582), (19, 13, 8, 582), (19, 13, 9, 582),
   (19, 13, 10, 582), (19, 13, 11, 582)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c8_pass :
    ∀ e ∈ certRowsW_19_31_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 449)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c9_pass :
    ∀ e ∈ certRowsW_19_31_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 455), (19, 14, 1, 455), (19, 14, 2, 455), (19, 14, 3, 455), (19, 14, 4, 455),
   (19, 14, 5, 455), (19, 14, 6, 455), (19, 14, 7, 455), (19, 14, 8, 455), (19, 14, 9, 455),
   (19, 14, 10, 455), (19, 14, 11, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c10_pass :
    ∀ e ∈ certRowsW_19_31_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 455), (19, 14, 13, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c11_pass :
    ∀ e ∈ certRowsW_19_31_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 330), (19, 15, 1, 330), (19, 15, 2, 330), (19, 15, 3, 330), (19, 15, 4, 330),
   (19, 15, 5, 330), (19, 15, 6, 330), (19, 15, 7, 330), (19, 15, 8, 330), (19, 15, 9, 330),
   (19, 15, 10, 330), (19, 15, 11, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c12_pass :
    ∀ e ∈ certRowsW_19_31_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 330), (19, 15, 13, 330), (19, 15, 14, 199)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c13_pass :
    ∀ e ∈ certRowsW_19_31_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 210), (19, 16, 1, 210), (19, 16, 2, 210), (19, 16, 3, 210), (19, 16, 4, 210),
   (19, 16, 5, 210), (19, 16, 6, 210), (19, 16, 7, 210), (19, 16, 8, 210), (19, 16, 9, 210),
   (19, 16, 10, 210), (19, 16, 11, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c14_pass :
    ∀ e ∈ certRowsW_19_31_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 210), (19, 16, 13, 210), (19, 16, 14, 163), (19, 16, 15, 74)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c15_pass :
    ∀ e ∈ certRowsW_19_31_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c15 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 8, 72), (19, 17, 9, 69), (19, 17, 10, 64), (19, 17, 11, 59), (19, 17, 12, 51),
   (19, 17, 13, 41), (19, 17, 14, 26), (19, 17, 15, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_31_8_c16_pass :
    ∀ e ∈ certRowsW_19_31_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c16 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1212), (19, 6, 1, 1212), (19, 6, 2, 1212), (19, 6, 3, 1212), (19, 6, 4, 1212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c0_pass :
    ∀ e ∈ certRowsW_19_35_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c0 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1167), (19, 7, 1, 1167), (19, 7, 2, 1167), (19, 7, 3, 1167), (19, 7, 4, 1167),
   (19, 7, 5, 1167), (19, 7, 6, 956)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c1_pass :
    ∀ e ∈ certRowsW_19_35_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c1 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1100), (19, 8, 1, 1100), (19, 8, 2, 1100), (19, 8, 3, 1100), (19, 8, 4, 1100),
   (19, 8, 5, 1100), (19, 8, 6, 1100), (19, 8, 7, 911)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c2_pass :
    ∀ e ∈ certRowsW_19_35_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c2 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1017), (19, 9, 1, 1017), (19, 9, 2, 1017), (19, 9, 3, 1017), (19, 9, 4, 1017),
   (19, 9, 5, 1017), (19, 9, 6, 1017), (19, 9, 7, 1017), (19, 9, 8, 844)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c3_pass :
    ∀ e ∈ certRowsW_19_35_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c3 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 919), (19, 10, 1, 919), (19, 10, 2, 919), (19, 10, 3, 919), (19, 10, 4, 919),
   (19, 10, 5, 919), (19, 10, 6, 919), (19, 10, 7, 919), (19, 10, 8, 919), (19, 10, 9, 761)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c4_pass :
    ∀ e ∈ certRowsW_19_35_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c4 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 811), (19, 11, 1, 811), (19, 11, 2, 811), (19, 11, 3, 811), (19, 11, 4, 811),
   (19, 11, 5, 811), (19, 11, 6, 811), (19, 11, 7, 811), (19, 11, 8, 811), (19, 11, 9, 811),
   (19, 11, 10, 663)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c5_pass :
    ∀ e ∈ certRowsW_19_35_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c5 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 695), (19, 12, 1, 695), (19, 12, 2, 695), (19, 12, 3, 695), (19, 12, 4, 695),
   (19, 12, 5, 695), (19, 12, 6, 695), (19, 12, 7, 695), (19, 12, 8, 695), (19, 12, 9, 695),
   (19, 12, 10, 695), (19, 12, 11, 555)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c6_pass :
    ∀ e ∈ certRowsW_19_35_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c6 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 573), (19, 13, 1, 573), (19, 13, 2, 573), (19, 13, 3, 573), (19, 13, 4, 573),
   (19, 13, 5, 573), (19, 13, 6, 573), (19, 13, 7, 573), (19, 13, 8, 573), (19, 13, 9, 573),
   (19, 13, 10, 573), (19, 13, 11, 573)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c7_pass :
    ∀ e ∈ certRowsW_19_35_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c7 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 439)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c8_pass :
    ∀ e ∈ certRowsW_19_35_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c8 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 448), (19, 14, 1, 448), (19, 14, 2, 448), (19, 14, 3, 448), (19, 14, 4, 448),
   (19, 14, 5, 448), (19, 14, 6, 448), (19, 14, 7, 448), (19, 14, 8, 448), (19, 14, 9, 448),
   (19, 14, 10, 448), (19, 14, 11, 448)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c9_pass :
    ∀ e ∈ certRowsW_19_35_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c9 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 448), (19, 14, 13, 317)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c10_pass :
    ∀ e ∈ certRowsW_19_35_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c10 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 324), (19, 15, 1, 324), (19, 15, 2, 324), (19, 15, 3, 324), (19, 15, 4, 324),
   (19, 15, 5, 324), (19, 15, 6, 324), (19, 15, 7, 324), (19, 15, 8, 324), (19, 15, 9, 324),
   (19, 15, 10, 324), (19, 15, 11, 324)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c11_pass :
    ∀ e ∈ certRowsW_19_35_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c11 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 324), (19, 15, 13, 324), (19, 15, 14, 192)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c12_pass :
    ∀ e ∈ certRowsW_19_35_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c12 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 205), (19, 16, 1, 205), (19, 16, 2, 205), (19, 16, 3, 205), (19, 16, 4, 205),
   (19, 16, 5, 205), (19, 16, 6, 205), (19, 16, 7, 205), (19, 16, 8, 205), (19, 16, 9, 205),
   (19, 16, 10, 205), (19, 16, 11, 205)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c13_pass :
    ∀ e ∈ certRowsW_19_35_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c13 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 205), (19, 16, 13, 205), (19, 16, 14, 158), (19, 16, 15, 68)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c14_pass :
    ∀ e ∈ certRowsW_19_35_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c14 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_35_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 7, 72), (19, 17, 8, 69), (19, 17, 9, 65), (19, 17, 10, 61), (19, 17, 11, 55),
   (19, 17, 12, 48), (19, 17, 13, 37), (19, 17, 14, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_35_8_c15_pass :
    ∀ e ∈ certRowsW_19_35_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 35 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_35_8_c15 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((35 : ℚ) / 8) by norm_num] at h

def certRowsW_19_77_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1207), (19, 6, 1, 1207), (19, 6, 2, 1207), (19, 6, 3, 1207), (19, 6, 4, 1207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c0_pass :
    ∀ e ∈ certRowsW_19_77_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c0 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1156), (19, 7, 1, 1156), (19, 7, 2, 1156), (19, 7, 3, 1156), (19, 7, 4, 1156),
   (19, 7, 5, 1156), (19, 7, 6, 951)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c1_pass :
    ∀ e ∈ certRowsW_19_77_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c1 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1090), (19, 8, 1, 1090), (19, 8, 2, 1090), (19, 8, 3, 1090), (19, 8, 4, 1090),
   (19, 8, 5, 1090), (19, 8, 6, 1090), (19, 8, 7, 900)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c2_pass :
    ∀ e ∈ certRowsW_19_77_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c2 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1007), (19, 9, 1, 1007), (19, 9, 2, 1007), (19, 9, 3, 1007), (19, 9, 4, 1007),
   (19, 9, 5, 1007), (19, 9, 6, 1007), (19, 9, 7, 1007), (19, 9, 8, 834)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c3_pass :
    ∀ e ∈ certRowsW_19_77_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c3 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 911), (19, 10, 1, 911), (19, 10, 2, 911), (19, 10, 3, 911), (19, 10, 4, 911),
   (19, 10, 5, 911), (19, 10, 6, 911), (19, 10, 7, 911), (19, 10, 8, 911), (19, 10, 9, 751)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c4_pass :
    ∀ e ∈ certRowsW_19_77_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c4 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 803), (19, 11, 1, 803), (19, 11, 2, 803), (19, 11, 3, 803), (19, 11, 4, 803),
   (19, 11, 5, 803), (19, 11, 6, 803), (19, 11, 7, 803), (19, 11, 8, 803), (19, 11, 9, 803),
   (19, 11, 10, 655)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c5_pass :
    ∀ e ∈ certRowsW_19_77_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c5 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 687), (19, 12, 1, 687), (19, 12, 2, 687), (19, 12, 3, 687), (19, 12, 4, 687),
   (19, 12, 5, 687), (19, 12, 6, 687), (19, 12, 7, 687), (19, 12, 8, 687), (19, 12, 9, 687),
   (19, 12, 10, 687), (19, 12, 11, 547)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c6_pass :
    ∀ e ∈ certRowsW_19_77_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c6 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 566), (19, 13, 1, 566), (19, 13, 2, 566), (19, 13, 3, 566), (19, 13, 4, 566),
   (19, 13, 5, 566), (19, 13, 6, 566), (19, 13, 7, 566), (19, 13, 8, 566), (19, 13, 9, 566),
   (19, 13, 10, 566), (19, 13, 11, 566)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c7_pass :
    ∀ e ∈ certRowsW_19_77_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c7 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 431)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c8_pass :
    ∀ e ∈ certRowsW_19_77_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c8 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 442), (19, 14, 1, 442), (19, 14, 2, 442), (19, 14, 3, 442), (19, 14, 4, 442),
   (19, 14, 5, 442), (19, 14, 6, 442), (19, 14, 7, 442), (19, 14, 8, 442), (19, 14, 9, 442),
   (19, 14, 10, 442), (19, 14, 11, 442)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c9_pass :
    ∀ e ∈ certRowsW_19_77_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c9 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 442), (19, 14, 13, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c10_pass :
    ∀ e ∈ certRowsW_19_77_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c10 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 319), (19, 15, 1, 319), (19, 15, 2, 319), (19, 15, 3, 319), (19, 15, 4, 319),
   (19, 15, 5, 319), (19, 15, 6, 319), (19, 15, 7, 319), (19, 15, 8, 319), (19, 15, 9, 319),
   (19, 15, 10, 319), (19, 15, 11, 319)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c11_pass :
    ∀ e ∈ certRowsW_19_77_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c11 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 319), (19, 15, 13, 319), (19, 15, 14, 186)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c12_pass :
    ∀ e ∈ certRowsW_19_77_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c12 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 201), (19, 16, 1, 201), (19, 16, 2, 201), (19, 16, 3, 201), (19, 16, 4, 201),
   (19, 16, 5, 201), (19, 16, 6, 201), (19, 16, 7, 201), (19, 16, 8, 201), (19, 16, 9, 201),
   (19, 16, 10, 201), (19, 16, 11, 201)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c13_pass :
    ∀ e ∈ certRowsW_19_77_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c13 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 201), (19, 16, 13, 201), (19, 16, 14, 154), (19, 16, 15, 63)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c14_pass :
    ∀ e ∈ certRowsW_19_77_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c14 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_77_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 6, 72), (19, 17, 7, 69), (19, 17, 8, 66), (19, 17, 9, 63), (19, 17, 10, 58),
   (19, 17, 11, 53), (19, 17, 12, 45), (19, 17, 13, 35), (19, 17, 14, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_77_16_c15_pass :
    ∀ e ∈ certRowsW_19_77_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 77 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_77_16_c15 (by decide +kernel)
  rwa [show (((77 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((77 : ℚ) / 16) by norm_num] at h

def certRowsW_19_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1152), (19, 7, 1, 1152), (19, 7, 2, 1152), (19, 7, 3, 1152), (19, 7, 4, 1152),
   (19, 7, 5, 1152)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c0_pass :
    ∀ e ∈ certRowsW_19_5_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1086), (19, 8, 1, 1086), (19, 8, 2, 1086), (19, 8, 3, 1086), (19, 8, 4, 1086),
   (19, 8, 5, 1086), (19, 8, 6, 1086), (19, 8, 7, 896)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c1_pass :
    ∀ e ∈ certRowsW_19_5_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 1003), (19, 9, 1, 1003), (19, 9, 2, 1003), (19, 9, 3, 1003), (19, 9, 4, 1003),
   (19, 9, 5, 1003), (19, 9, 6, 1003), (19, 9, 7, 1003), (19, 9, 8, 830)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c2_pass :
    ∀ e ∈ certRowsW_19_5_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 907), (19, 10, 1, 907), (19, 10, 2, 907), (19, 10, 3, 907), (19, 10, 4, 907),
   (19, 10, 5, 907), (19, 10, 6, 907), (19, 10, 7, 907), (19, 10, 8, 907), (19, 10, 9, 747)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c3_pass :
    ∀ e ∈ certRowsW_19_5_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 800), (19, 11, 1, 800), (19, 11, 2, 800), (19, 11, 3, 800), (19, 11, 4, 800),
   (19, 11, 5, 800), (19, 11, 6, 800), (19, 11, 7, 800), (19, 11, 8, 800), (19, 11, 9, 800),
   (19, 11, 10, 651)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c4_pass :
    ∀ e ∈ certRowsW_19_5_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 685), (19, 12, 1, 685), (19, 12, 2, 685), (19, 12, 3, 685), (19, 12, 4, 685),
   (19, 12, 5, 685), (19, 12, 6, 685), (19, 12, 7, 685), (19, 12, 8, 685), (19, 12, 9, 685),
   (19, 12, 10, 685), (19, 12, 11, 544)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c5_pass :
    ∀ e ∈ certRowsW_19_5_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 564), (19, 13, 1, 564), (19, 13, 2, 564), (19, 13, 3, 564), (19, 13, 4, 564),
   (19, 13, 5, 564), (19, 13, 6, 564), (19, 13, 7, 564), (19, 13, 8, 564), (19, 13, 9, 564),
   (19, 13, 10, 564), (19, 13, 11, 564)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c6_pass :
    ∀ e ∈ certRowsW_19_5_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c7_pass :
    ∀ e ∈ certRowsW_19_5_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 440), (19, 14, 1, 440), (19, 14, 2, 440), (19, 14, 3, 440), (19, 14, 4, 440),
   (19, 14, 5, 440), (19, 14, 6, 440), (19, 14, 7, 440), (19, 14, 8, 440), (19, 14, 9, 440),
   (19, 14, 10, 440), (19, 14, 11, 440)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c8_pass :
    ∀ e ∈ certRowsW_19_5_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c8 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 440), (19, 14, 13, 308)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c9_pass :
    ∀ e ∈ certRowsW_19_5_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c9 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 317), (19, 15, 1, 317), (19, 15, 2, 317), (19, 15, 3, 317), (19, 15, 4, 317),
   (19, 15, 5, 317), (19, 15, 6, 317), (19, 15, 7, 317), (19, 15, 8, 317), (19, 15, 9, 317),
   (19, 15, 10, 317), (19, 15, 11, 317)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c10_pass :
    ∀ e ∈ certRowsW_19_5_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c10 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 317), (19, 15, 13, 317), (19, 15, 14, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c11_pass :
    ∀ e ∈ certRowsW_19_5_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c11 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 200), (19, 16, 1, 200), (19, 16, 2, 200), (19, 16, 3, 200), (19, 16, 4, 200),
   (19, 16, 5, 200), (19, 16, 6, 200), (19, 16, 7, 200), (19, 16, 8, 200), (19, 16, 9, 200),
   (19, 16, 10, 200), (19, 16, 11, 200)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c12_pass :
    ∀ e ∈ certRowsW_19_5_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c12 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 200), (19, 16, 13, 200), (19, 16, 14, 153), (19, 16, 15, 61)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c13_pass :
    ∀ e ∈ certRowsW_19_5_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c13 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_5_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 5, 72), (19, 17, 6, 71), (19, 17, 7, 68), (19, 17, 8, 65), (19, 17, 9, 62),
   (19, 17, 10, 57), (19, 17, 11, 52), (19, 17, 12, 44), (19, 17, 13, 34), (19, 17, 14, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_5_1_c14_pass :
    ∀ e ∈ certRowsW_19_5_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c14 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1146), (19, 7, 1, 1146), (19, 7, 2, 1146), (19, 7, 3, 1146), (19, 7, 4, 1146),
   (19, 7, 5, 1146)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c0_pass :
    ∀ e ∈ certRowsW_19_11_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1077), (19, 8, 1, 1077), (19, 8, 2, 1077), (19, 8, 3, 1077), (19, 8, 4, 1077),
   (19, 8, 5, 1077), (19, 8, 6, 1077), (19, 8, 7, 890)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c1_pass :
    ∀ e ∈ certRowsW_19_11_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 994), (19, 9, 1, 994), (19, 9, 2, 994), (19, 9, 3, 994), (19, 9, 4, 994),
   (19, 9, 5, 994), (19, 9, 6, 994), (19, 9, 7, 994), (19, 9, 8, 821)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c2_pass :
    ∀ e ∈ certRowsW_19_11_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 898), (19, 10, 1, 898), (19, 10, 2, 898), (19, 10, 3, 898), (19, 10, 4, 898),
   (19, 10, 5, 898), (19, 10, 6, 898), (19, 10, 7, 898), (19, 10, 8, 898), (19, 10, 9, 738)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c3_pass :
    ∀ e ∈ certRowsW_19_11_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 792), (19, 11, 1, 792), (19, 11, 2, 792), (19, 11, 3, 792), (19, 11, 4, 792),
   (19, 11, 5, 792), (19, 11, 6, 792), (19, 11, 7, 792), (19, 11, 8, 792), (19, 11, 9, 792),
   (19, 11, 10, 642)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c4_pass :
    ∀ e ∈ certRowsW_19_11_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 677), (19, 12, 1, 677), (19, 12, 2, 677), (19, 12, 3, 677), (19, 12, 4, 677),
   (19, 12, 5, 677), (19, 12, 6, 677), (19, 12, 7, 677), (19, 12, 8, 677), (19, 12, 9, 677),
   (19, 12, 10, 677), (19, 12, 11, 536)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c5_pass :
    ∀ e ∈ certRowsW_19_11_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 557), (19, 13, 1, 557), (19, 13, 2, 557), (19, 13, 3, 557), (19, 13, 4, 557),
   (19, 13, 5, 557), (19, 13, 6, 557), (19, 13, 7, 557), (19, 13, 8, 557), (19, 13, 9, 557),
   (19, 13, 10, 557), (19, 13, 11, 557)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c6_pass :
    ∀ e ∈ certRowsW_19_11_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 421)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c7_pass :
    ∀ e ∈ certRowsW_19_11_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 435), (19, 14, 1, 435), (19, 14, 2, 435), (19, 14, 3, 435), (19, 14, 4, 435),
   (19, 14, 5, 435), (19, 14, 6, 435), (19, 14, 7, 435), (19, 14, 8, 435), (19, 14, 9, 435),
   (19, 14, 10, 435), (19, 14, 11, 435)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c8_pass :
    ∀ e ∈ certRowsW_19_11_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 435), (19, 14, 13, 301)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c9_pass :
    ∀ e ∈ certRowsW_19_11_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 313), (19, 15, 1, 313), (19, 15, 2, 313), (19, 15, 3, 313), (19, 15, 4, 313),
   (19, 15, 5, 313), (19, 15, 6, 313), (19, 15, 7, 313), (19, 15, 8, 313), (19, 15, 9, 313),
   (19, 15, 10, 313), (19, 15, 11, 313)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c10_pass :
    ∀ e ∈ certRowsW_19_11_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 313), (19, 15, 13, 313), (19, 15, 14, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c11_pass :
    ∀ e ∈ certRowsW_19_11_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 197), (19, 16, 1, 197), (19, 16, 2, 197), (19, 16, 3, 197), (19, 16, 4, 197),
   (19, 16, 5, 197), (19, 16, 6, 197), (19, 16, 7, 197), (19, 16, 8, 197), (19, 16, 9, 197),
   (19, 16, 10, 197), (19, 16, 11, 197)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c12_pass :
    ∀ e ∈ certRowsW_19_11_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 197), (19, 16, 13, 197), (19, 16, 14, 149), (19, 16, 15, 57)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c13_pass :
    ∀ e ∈ certRowsW_19_11_2_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72), (19, 17, 4, 72), (19, 17, 5, 70),
   (19, 17, 6, 68), (19, 17, 7, 66), (19, 17, 8, 63), (19, 17, 9, 59), (19, 17, 10, 55),
   (19, 17, 11, 49), (19, 17, 12, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c14_pass :
    ∀ e ∈ certRowsW_19_11_2_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 13, 31), (19, 17, 14, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_11_2_c15_pass :
    ∀ e ∈ certRowsW_19_11_2_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c0_pass :
    ∀ e ∈ certRowsW_19_19_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 1155), (19, 2, 1, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c1_pass :
    ∀ e ∈ certRowsW_19_19_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 1229), (19, 3, 1, 1229), (19, 3, 2, 899)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c2_pass :
    ∀ e ∈ certRowsW_19_19_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 1253), (19, 4, 1, 1253), (19, 4, 2, 1253), (19, 4, 3, 973)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c3_pass :
    ∀ e ∈ certRowsW_19_19_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 1243), (19, 5, 1, 1243), (19, 5, 2, 1243), (19, 5, 3, 1243), (19, 5, 4, 997)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c4_pass :
    ∀ e ∈ certRowsW_19_19_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 1205), (19, 6, 1, 1205), (19, 6, 2, 1205), (19, 6, 3, 1205), (19, 6, 4, 1205),
   (19, 6, 5, 987)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c5_pass :
    ∀ e ∈ certRowsW_19_19_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 1145), (19, 7, 1, 1145), (19, 7, 2, 1145), (19, 7, 3, 1145), (19, 7, 4, 1145),
   (19, 7, 5, 1145), (19, 7, 6, 949)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c6_pass :
    ∀ e ∈ certRowsW_19_19_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 1069), (19, 8, 1, 1069), (19, 8, 2, 1069), (19, 8, 3, 1069), (19, 8, 4, 1069),
   (19, 8, 5, 1069), (19, 8, 6, 1069), (19, 8, 7, 889)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c7_pass :
    ∀ e ∈ certRowsW_19_19_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 979), (19, 9, 1, 979), (19, 9, 2, 979), (19, 9, 3, 979), (19, 9, 4, 979),
   (19, 9, 5, 979), (19, 9, 6, 979), (19, 9, 7, 979), (19, 9, 8, 813)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c8_pass :
    ∀ e ∈ certRowsW_19_19_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 878), (19, 10, 1, 878), (19, 10, 2, 878), (19, 10, 3, 878), (19, 10, 4, 878),
   (19, 10, 5, 878), (19, 10, 6, 878), (19, 10, 7, 878), (19, 10, 8, 878), (19, 10, 9, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c9_pass :
    ∀ e ∈ certRowsW_19_19_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 768), (19, 11, 1, 768), (19, 11, 2, 768), (19, 11, 3, 768), (19, 11, 4, 768),
   (19, 11, 5, 768), (19, 11, 6, 768), (19, 11, 7, 768), (19, 11, 8, 768), (19, 11, 9, 768),
   (19, 11, 10, 622)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c10_pass :
    ∀ e ∈ certRowsW_19_19_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c10 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 653), (19, 12, 1, 653), (19, 12, 2, 653), (19, 12, 3, 653), (19, 12, 4, 653),
   (19, 12, 5, 653), (19, 12, 6, 653), (19, 12, 7, 653), (19, 12, 8, 653), (19, 12, 9, 653),
   (19, 12, 10, 653), (19, 12, 11, 512)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c11_pass :
    ∀ e ∈ certRowsW_19_19_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c11 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 533), (19, 13, 1, 533), (19, 13, 2, 533), (19, 13, 3, 533), (19, 13, 4, 533),
   (19, 13, 5, 533), (19, 13, 6, 533), (19, 13, 7, 533), (19, 13, 8, 533), (19, 13, 9, 533),
   (19, 13, 10, 533), (19, 13, 11, 533)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c12_pass :
    ∀ e ∈ certRowsW_19_19_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c12 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 397)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c13_pass :
    ∀ e ∈ certRowsW_19_19_2_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c13 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 413), (19, 14, 1, 413), (19, 14, 2, 413), (19, 14, 3, 413), (19, 14, 4, 413),
   (19, 14, 5, 413), (19, 14, 6, 413), (19, 14, 7, 413), (19, 14, 8, 413), (19, 14, 9, 413),
   (19, 14, 10, 413), (19, 14, 11, 413)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c14_pass :
    ∀ e ∈ certRowsW_19_19_2_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c14 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 12, 413), (19, 14, 13, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c15_pass :
    ∀ e ∈ certRowsW_19_19_2_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c15 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 294), (19, 15, 1, 294), (19, 15, 2, 294), (19, 15, 3, 294), (19, 15, 4, 294),
   (19, 15, 5, 294), (19, 15, 6, 294), (19, 15, 7, 294), (19, 15, 8, 294), (19, 15, 9, 294),
   (19, 15, 10, 294), (19, 15, 11, 294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c16_pass :
    ∀ e ∈ certRowsW_19_19_2_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c16 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 12, 294), (19, 15, 13, 294), (19, 15, 14, 157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c17_pass :
    ∀ e ∈ certRowsW_19_19_2_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c17 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 183), (19, 16, 1, 183), (19, 16, 2, 183), (19, 16, 3, 183), (19, 16, 4, 183),
   (19, 16, 5, 183), (19, 16, 6, 183), (19, 16, 7, 183), (19, 16, 8, 183), (19, 16, 9, 183),
   (19, 16, 10, 183), (19, 16, 11, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c18_pass :
    ∀ e ∈ certRowsW_19_19_2_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c18 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 12, 183), (19, 16, 13, 183), (19, 16, 14, 134), (19, 16, 15, 38)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c19_pass :
    ∀ e ∈ certRowsW_19_19_2_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c19 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 69), (19, 17, 1, 68), (19, 17, 2, 67), (19, 17, 3, 66), (19, 17, 4, 64),
   (19, 17, 5, 62), (19, 17, 6, 60), (19, 17, 7, 57), (19, 17, 8, 54), (19, 17, 9, 50),
   (19, 17, 10, 46), (19, 17, 11, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c20_pass :
    ∀ e ∈ certRowsW_19_19_2_c20, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c20 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 12, 32), (19, 17, 13, 21), (19, 17, 14, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_19_19_2_c21_pass :
    ∀ e ∈ certRowsW_19_19_2_c21, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c21 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certTableW_19_g0 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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
  ((19 : ℚ) / 8, certRowsW_19_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c1),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c2),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c3),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c4),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c5),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c6),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c7),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c8),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c9),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c10),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c11),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c12)
]

theorem certTableW_19_g0_pass :
    ∀ p ∈ certTableW_19_g0, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_37_16_c0_pass e he
  · exact certRowsW_19_37_16_c1_pass e he
  · exact certRowsW_19_37_16_c2_pass e he
  · exact certRowsW_19_37_16_c3_pass e he
  · exact certRowsW_19_37_16_c4_pass e he
  · exact certRowsW_19_37_16_c5_pass e he
  · exact certRowsW_19_37_16_c6_pass e he
  · exact certRowsW_19_37_16_c7_pass e he
  · exact certRowsW_19_37_16_c8_pass e he
  · exact certRowsW_19_37_16_c9_pass e he
  · exact certRowsW_19_37_16_c10_pass e he
  · exact certRowsW_19_37_16_c11_pass e he
  · exact certRowsW_19_37_16_c12_pass e he
  · exact certRowsW_19_37_16_c13_pass e he
  · exact certRowsW_19_37_16_c14_pass e he
  · exact certRowsW_19_37_16_c15_pass e he
  · exact certRowsW_19_37_16_c16_pass e he
  · exact certRowsW_19_37_16_c17_pass e he
  · exact certRowsW_19_37_16_c18_pass e he
  · exact certRowsW_19_19_8_c0_pass e he
  · exact certRowsW_19_19_8_c1_pass e he
  · exact certRowsW_19_19_8_c2_pass e he
  · exact certRowsW_19_19_8_c3_pass e he
  · exact certRowsW_19_19_8_c4_pass e he
  · exact certRowsW_19_19_8_c5_pass e he
  · exact certRowsW_19_19_8_c6_pass e he
  · exact certRowsW_19_19_8_c7_pass e he
  · exact certRowsW_19_19_8_c8_pass e he
  · exact certRowsW_19_19_8_c9_pass e he
  · exact certRowsW_19_19_8_c10_pass e he
  · exact certRowsW_19_19_8_c11_pass e he
  · exact certRowsW_19_19_8_c12_pass e he

def certTableW_19_g1 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((19 : ℚ) / 8, certRowsW_19_19_8_c13),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c14),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c15),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c16),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c17),
  ((19 : ℚ) / 8, certRowsW_19_19_8_c18),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c3),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c4),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c5),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c6),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c7),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c8),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c9),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c10),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c11),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c12),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c13),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c14),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c15),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c16),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c17),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c18),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c1),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c2),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c3),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c4),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c5),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c6)
]

theorem certTableW_19_g1_pass :
    ∀ p ∈ certTableW_19_g1, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_19_8_c13_pass e he
  · exact certRowsW_19_19_8_c14_pass e he
  · exact certRowsW_19_19_8_c15_pass e he
  · exact certRowsW_19_19_8_c16_pass e he
  · exact certRowsW_19_19_8_c17_pass e he
  · exact certRowsW_19_19_8_c18_pass e he
  · exact certRowsW_19_43_16_c0_pass e he
  · exact certRowsW_19_43_16_c1_pass e he
  · exact certRowsW_19_43_16_c2_pass e he
  · exact certRowsW_19_43_16_c3_pass e he
  · exact certRowsW_19_43_16_c4_pass e he
  · exact certRowsW_19_43_16_c5_pass e he
  · exact certRowsW_19_43_16_c6_pass e he
  · exact certRowsW_19_43_16_c7_pass e he
  · exact certRowsW_19_43_16_c8_pass e he
  · exact certRowsW_19_43_16_c9_pass e he
  · exact certRowsW_19_43_16_c10_pass e he
  · exact certRowsW_19_43_16_c11_pass e he
  · exact certRowsW_19_43_16_c12_pass e he
  · exact certRowsW_19_43_16_c13_pass e he
  · exact certRowsW_19_43_16_c14_pass e he
  · exact certRowsW_19_43_16_c15_pass e he
  · exact certRowsW_19_43_16_c16_pass e he
  · exact certRowsW_19_43_16_c17_pass e he
  · exact certRowsW_19_43_16_c18_pass e he
  · exact certRowsW_19_23_8_c0_pass e he
  · exact certRowsW_19_23_8_c1_pass e he
  · exact certRowsW_19_23_8_c2_pass e he
  · exact certRowsW_19_23_8_c3_pass e he
  · exact certRowsW_19_23_8_c4_pass e he
  · exact certRowsW_19_23_8_c5_pass e he
  · exact certRowsW_19_23_8_c6_pass e he

def certTableW_19_g2 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((23 : ℚ) / 8, certRowsW_19_23_8_c7),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c8),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c9),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c10),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c11),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c12),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c13),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c14),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c15),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c16),
  ((23 : ℚ) / 8, certRowsW_19_23_8_c17),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c0),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c1),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c2),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c3),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c4),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c5),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c6),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c7),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c8),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c9),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c10),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c11),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c12),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c13),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c14),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c15),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c16),
  ((49 : ℚ) / 16, certRowsW_19_49_16_c17),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c0),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c1),
  ((51 : ℚ) / 16, certRowsW_19_51_16_c2)
]

theorem certTableW_19_g2_pass :
    ∀ p ∈ certTableW_19_g2, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_23_8_c7_pass e he
  · exact certRowsW_19_23_8_c8_pass e he
  · exact certRowsW_19_23_8_c9_pass e he
  · exact certRowsW_19_23_8_c10_pass e he
  · exact certRowsW_19_23_8_c11_pass e he
  · exact certRowsW_19_23_8_c12_pass e he
  · exact certRowsW_19_23_8_c13_pass e he
  · exact certRowsW_19_23_8_c14_pass e he
  · exact certRowsW_19_23_8_c15_pass e he
  · exact certRowsW_19_23_8_c16_pass e he
  · exact certRowsW_19_23_8_c17_pass e he
  · exact certRowsW_19_49_16_c0_pass e he
  · exact certRowsW_19_49_16_c1_pass e he
  · exact certRowsW_19_49_16_c2_pass e he
  · exact certRowsW_19_49_16_c3_pass e he
  · exact certRowsW_19_49_16_c4_pass e he
  · exact certRowsW_19_49_16_c5_pass e he
  · exact certRowsW_19_49_16_c6_pass e he
  · exact certRowsW_19_49_16_c7_pass e he
  · exact certRowsW_19_49_16_c8_pass e he
  · exact certRowsW_19_49_16_c9_pass e he
  · exact certRowsW_19_49_16_c10_pass e he
  · exact certRowsW_19_49_16_c11_pass e he
  · exact certRowsW_19_49_16_c12_pass e he
  · exact certRowsW_19_49_16_c13_pass e he
  · exact certRowsW_19_49_16_c14_pass e he
  · exact certRowsW_19_49_16_c15_pass e he
  · exact certRowsW_19_49_16_c16_pass e he
  · exact certRowsW_19_49_16_c17_pass e he
  · exact certRowsW_19_51_16_c0_pass e he
  · exact certRowsW_19_51_16_c1_pass e he
  · exact certRowsW_19_51_16_c2_pass e he

def certTableW_19_g3 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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
  ((51 : ℚ) / 16, certRowsW_19_51_16_c17),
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
  ((53 : ℚ) / 16, certRowsW_19_53_16_c15),
  ((53 : ℚ) / 16, certRowsW_19_53_16_c16)
]

theorem certTableW_19_g3_pass :
    ∀ p ∈ certTableW_19_g3, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_51_16_c3_pass e he
  · exact certRowsW_19_51_16_c4_pass e he
  · exact certRowsW_19_51_16_c5_pass e he
  · exact certRowsW_19_51_16_c6_pass e he
  · exact certRowsW_19_51_16_c7_pass e he
  · exact certRowsW_19_51_16_c8_pass e he
  · exact certRowsW_19_51_16_c9_pass e he
  · exact certRowsW_19_51_16_c10_pass e he
  · exact certRowsW_19_51_16_c11_pass e he
  · exact certRowsW_19_51_16_c12_pass e he
  · exact certRowsW_19_51_16_c13_pass e he
  · exact certRowsW_19_51_16_c14_pass e he
  · exact certRowsW_19_51_16_c15_pass e he
  · exact certRowsW_19_51_16_c16_pass e he
  · exact certRowsW_19_51_16_c17_pass e he
  · exact certRowsW_19_53_16_c0_pass e he
  · exact certRowsW_19_53_16_c1_pass e he
  · exact certRowsW_19_53_16_c2_pass e he
  · exact certRowsW_19_53_16_c3_pass e he
  · exact certRowsW_19_53_16_c4_pass e he
  · exact certRowsW_19_53_16_c5_pass e he
  · exact certRowsW_19_53_16_c6_pass e he
  · exact certRowsW_19_53_16_c7_pass e he
  · exact certRowsW_19_53_16_c8_pass e he
  · exact certRowsW_19_53_16_c9_pass e he
  · exact certRowsW_19_53_16_c10_pass e he
  · exact certRowsW_19_53_16_c11_pass e he
  · exact certRowsW_19_53_16_c12_pass e he
  · exact certRowsW_19_53_16_c13_pass e he
  · exact certRowsW_19_53_16_c14_pass e he
  · exact certRowsW_19_53_16_c15_pass e he
  · exact certRowsW_19_53_16_c16_pass e he

def certTableW_19_g4 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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
  ((27 : ℚ) / 8, certRowsW_19_27_8_c13),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c14),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c15),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c16),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c17),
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
  ((55 : ℚ) / 16, certRowsW_19_55_16_c13)
]

theorem certTableW_19_g4_pass :
    ∀ p ∈ certTableW_19_g4, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_27_8_c0_pass e he
  · exact certRowsW_19_27_8_c1_pass e he
  · exact certRowsW_19_27_8_c2_pass e he
  · exact certRowsW_19_27_8_c3_pass e he
  · exact certRowsW_19_27_8_c4_pass e he
  · exact certRowsW_19_27_8_c5_pass e he
  · exact certRowsW_19_27_8_c6_pass e he
  · exact certRowsW_19_27_8_c7_pass e he
  · exact certRowsW_19_27_8_c8_pass e he
  · exact certRowsW_19_27_8_c9_pass e he
  · exact certRowsW_19_27_8_c10_pass e he
  · exact certRowsW_19_27_8_c11_pass e he
  · exact certRowsW_19_27_8_c12_pass e he
  · exact certRowsW_19_27_8_c13_pass e he
  · exact certRowsW_19_27_8_c14_pass e he
  · exact certRowsW_19_27_8_c15_pass e he
  · exact certRowsW_19_27_8_c16_pass e he
  · exact certRowsW_19_27_8_c17_pass e he
  · exact certRowsW_19_55_16_c0_pass e he
  · exact certRowsW_19_55_16_c1_pass e he
  · exact certRowsW_19_55_16_c2_pass e he
  · exact certRowsW_19_55_16_c3_pass e he
  · exact certRowsW_19_55_16_c4_pass e he
  · exact certRowsW_19_55_16_c5_pass e he
  · exact certRowsW_19_55_16_c6_pass e he
  · exact certRowsW_19_55_16_c7_pass e he
  · exact certRowsW_19_55_16_c8_pass e he
  · exact certRowsW_19_55_16_c9_pass e he
  · exact certRowsW_19_55_16_c10_pass e he
  · exact certRowsW_19_55_16_c11_pass e he
  · exact certRowsW_19_55_16_c12_pass e he
  · exact certRowsW_19_55_16_c13_pass e he

def certTableW_19_g5 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((55 : ℚ) / 16, certRowsW_19_55_16_c14),
  ((55 : ℚ) / 16, certRowsW_19_55_16_c15),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c0),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c1),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c2),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c3),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c4),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c5),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c6),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c7),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c8),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c9),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c10),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c11),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c12),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c13),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c14),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c15),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c16),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c17),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c0),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c1),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c2),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c3),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c4),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c5),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c6),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c7),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c8),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c9),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c10),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c11)
]

theorem certTableW_19_g5_pass :
    ∀ p ∈ certTableW_19_g5, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_55_16_c14_pass e he
  · exact certRowsW_19_55_16_c15_pass e he
  · exact certRowsW_19_7_2_c0_pass e he
  · exact certRowsW_19_7_2_c1_pass e he
  · exact certRowsW_19_7_2_c2_pass e he
  · exact certRowsW_19_7_2_c3_pass e he
  · exact certRowsW_19_7_2_c4_pass e he
  · exact certRowsW_19_7_2_c5_pass e he
  · exact certRowsW_19_7_2_c6_pass e he
  · exact certRowsW_19_7_2_c7_pass e he
  · exact certRowsW_19_7_2_c8_pass e he
  · exact certRowsW_19_7_2_c9_pass e he
  · exact certRowsW_19_7_2_c10_pass e he
  · exact certRowsW_19_7_2_c11_pass e he
  · exact certRowsW_19_7_2_c12_pass e he
  · exact certRowsW_19_7_2_c13_pass e he
  · exact certRowsW_19_7_2_c14_pass e he
  · exact certRowsW_19_7_2_c15_pass e he
  · exact certRowsW_19_7_2_c16_pass e he
  · exact certRowsW_19_7_2_c17_pass e he
  · exact certRowsW_19_29_8_c0_pass e he
  · exact certRowsW_19_29_8_c1_pass e he
  · exact certRowsW_19_29_8_c2_pass e he
  · exact certRowsW_19_29_8_c3_pass e he
  · exact certRowsW_19_29_8_c4_pass e he
  · exact certRowsW_19_29_8_c5_pass e he
  · exact certRowsW_19_29_8_c6_pass e he
  · exact certRowsW_19_29_8_c7_pass e he
  · exact certRowsW_19_29_8_c8_pass e he
  · exact certRowsW_19_29_8_c9_pass e he
  · exact certRowsW_19_29_8_c10_pass e he
  · exact certRowsW_19_29_8_c11_pass e he

def certTableW_19_g6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((29 : ℚ) / 8, certRowsW_19_29_8_c12),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c13),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c14),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c15),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c16),
  ((29 : ℚ) / 8, certRowsW_19_29_8_c17),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c0),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c1),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c2),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c3),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c4),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c5),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c6),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c7),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c8),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c9),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c10),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c11),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c12),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c13),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c14),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c15),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c16),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c0),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c1),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c2),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c3),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c4),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c5),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c6),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c7),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c8)
]

theorem certTableW_19_g6_pass :
    ∀ p ∈ certTableW_19_g6, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_29_8_c12_pass e he
  · exact certRowsW_19_29_8_c13_pass e he
  · exact certRowsW_19_29_8_c14_pass e he
  · exact certRowsW_19_29_8_c15_pass e he
  · exact certRowsW_19_29_8_c16_pass e he
  · exact certRowsW_19_29_8_c17_pass e he
  · exact certRowsW_19_31_8_c0_pass e he
  · exact certRowsW_19_31_8_c1_pass e he
  · exact certRowsW_19_31_8_c2_pass e he
  · exact certRowsW_19_31_8_c3_pass e he
  · exact certRowsW_19_31_8_c4_pass e he
  · exact certRowsW_19_31_8_c5_pass e he
  · exact certRowsW_19_31_8_c6_pass e he
  · exact certRowsW_19_31_8_c7_pass e he
  · exact certRowsW_19_31_8_c8_pass e he
  · exact certRowsW_19_31_8_c9_pass e he
  · exact certRowsW_19_31_8_c10_pass e he
  · exact certRowsW_19_31_8_c11_pass e he
  · exact certRowsW_19_31_8_c12_pass e he
  · exact certRowsW_19_31_8_c13_pass e he
  · exact certRowsW_19_31_8_c14_pass e he
  · exact certRowsW_19_31_8_c15_pass e he
  · exact certRowsW_19_31_8_c16_pass e he
  · exact certRowsW_19_35_8_c0_pass e he
  · exact certRowsW_19_35_8_c1_pass e he
  · exact certRowsW_19_35_8_c2_pass e he
  · exact certRowsW_19_35_8_c3_pass e he
  · exact certRowsW_19_35_8_c4_pass e he
  · exact certRowsW_19_35_8_c5_pass e he
  · exact certRowsW_19_35_8_c6_pass e he
  · exact certRowsW_19_35_8_c7_pass e he
  · exact certRowsW_19_35_8_c8_pass e he

def certTableW_19_g7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((35 : ℚ) / 8, certRowsW_19_35_8_c9),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c10),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c11),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c12),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c13),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c14),
  ((35 : ℚ) / 8, certRowsW_19_35_8_c15),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c0),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c1),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c2),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c3),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c4),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c5),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c6),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c7),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c8),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c9),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c10),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c11),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c12),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c13),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c14),
  ((77 : ℚ) / 16, certRowsW_19_77_16_c15),
  ((5 : ℚ), certRowsW_19_5_1_c0),
  ((5 : ℚ), certRowsW_19_5_1_c1),
  ((5 : ℚ), certRowsW_19_5_1_c2),
  ((5 : ℚ), certRowsW_19_5_1_c3),
  ((5 : ℚ), certRowsW_19_5_1_c4),
  ((5 : ℚ), certRowsW_19_5_1_c5),
  ((5 : ℚ), certRowsW_19_5_1_c6),
  ((5 : ℚ), certRowsW_19_5_1_c7),
  ((5 : ℚ), certRowsW_19_5_1_c8)
]

theorem certTableW_19_g7_pass :
    ∀ p ∈ certTableW_19_g7, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_35_8_c9_pass e he
  · exact certRowsW_19_35_8_c10_pass e he
  · exact certRowsW_19_35_8_c11_pass e he
  · exact certRowsW_19_35_8_c12_pass e he
  · exact certRowsW_19_35_8_c13_pass e he
  · exact certRowsW_19_35_8_c14_pass e he
  · exact certRowsW_19_35_8_c15_pass e he
  · exact certRowsW_19_77_16_c0_pass e he
  · exact certRowsW_19_77_16_c1_pass e he
  · exact certRowsW_19_77_16_c2_pass e he
  · exact certRowsW_19_77_16_c3_pass e he
  · exact certRowsW_19_77_16_c4_pass e he
  · exact certRowsW_19_77_16_c5_pass e he
  · exact certRowsW_19_77_16_c6_pass e he
  · exact certRowsW_19_77_16_c7_pass e he
  · exact certRowsW_19_77_16_c8_pass e he
  · exact certRowsW_19_77_16_c9_pass e he
  · exact certRowsW_19_77_16_c10_pass e he
  · exact certRowsW_19_77_16_c11_pass e he
  · exact certRowsW_19_77_16_c12_pass e he
  · exact certRowsW_19_77_16_c13_pass e he
  · exact certRowsW_19_77_16_c14_pass e he
  · exact certRowsW_19_77_16_c15_pass e he
  · exact certRowsW_19_5_1_c0_pass e he
  · exact certRowsW_19_5_1_c1_pass e he
  · exact certRowsW_19_5_1_c2_pass e he
  · exact certRowsW_19_5_1_c3_pass e he
  · exact certRowsW_19_5_1_c4_pass e he
  · exact certRowsW_19_5_1_c5_pass e he
  · exact certRowsW_19_5_1_c6_pass e he
  · exact certRowsW_19_5_1_c7_pass e he
  · exact certRowsW_19_5_1_c8_pass e he

def certTableW_19_g8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ), certRowsW_19_5_1_c9),
  ((5 : ℚ), certRowsW_19_5_1_c10),
  ((5 : ℚ), certRowsW_19_5_1_c11),
  ((5 : ℚ), certRowsW_19_5_1_c12),
  ((5 : ℚ), certRowsW_19_5_1_c13),
  ((5 : ℚ), certRowsW_19_5_1_c14),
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
  ((11 : ℚ) / 2, certRowsW_19_11_2_c15),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c0),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c1),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c2),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c3),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c4),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c5),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c6),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c7),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c8),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c9)
]

theorem certTableW_19_g8_pass :
    ∀ p ∈ certTableW_19_g8, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_5_1_c9_pass e he
  · exact certRowsW_19_5_1_c10_pass e he
  · exact certRowsW_19_5_1_c11_pass e he
  · exact certRowsW_19_5_1_c12_pass e he
  · exact certRowsW_19_5_1_c13_pass e he
  · exact certRowsW_19_5_1_c14_pass e he
  · exact certRowsW_19_11_2_c0_pass e he
  · exact certRowsW_19_11_2_c1_pass e he
  · exact certRowsW_19_11_2_c2_pass e he
  · exact certRowsW_19_11_2_c3_pass e he
  · exact certRowsW_19_11_2_c4_pass e he
  · exact certRowsW_19_11_2_c5_pass e he
  · exact certRowsW_19_11_2_c6_pass e he
  · exact certRowsW_19_11_2_c7_pass e he
  · exact certRowsW_19_11_2_c8_pass e he
  · exact certRowsW_19_11_2_c9_pass e he
  · exact certRowsW_19_11_2_c10_pass e he
  · exact certRowsW_19_11_2_c11_pass e he
  · exact certRowsW_19_11_2_c12_pass e he
  · exact certRowsW_19_11_2_c13_pass e he
  · exact certRowsW_19_11_2_c14_pass e he
  · exact certRowsW_19_11_2_c15_pass e he
  · exact certRowsW_19_19_2_c0_pass e he
  · exact certRowsW_19_19_2_c1_pass e he
  · exact certRowsW_19_19_2_c2_pass e he
  · exact certRowsW_19_19_2_c3_pass e he
  · exact certRowsW_19_19_2_c4_pass e he
  · exact certRowsW_19_19_2_c5_pass e he
  · exact certRowsW_19_19_2_c6_pass e he
  · exact certRowsW_19_19_2_c7_pass e he
  · exact certRowsW_19_19_2_c8_pass e he
  · exact certRowsW_19_19_2_c9_pass e he

def certTableW_19_g9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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

theorem certTableW_19_g9_pass :
    ∀ p ∈ certTableW_19_g9, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_19_g9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_19_2_c10_pass e he
  · exact certRowsW_19_19_2_c11_pass e he
  · exact certRowsW_19_19_2_c12_pass e he
  · exact certRowsW_19_19_2_c13_pass e he
  · exact certRowsW_19_19_2_c14_pass e he
  · exact certRowsW_19_19_2_c15_pass e he
  · exact certRowsW_19_19_2_c16_pass e he
  · exact certRowsW_19_19_2_c17_pass e he
  · exact certRowsW_19_19_2_c18_pass e he
  · exact certRowsW_19_19_2_c19_pass e he
  · exact certRowsW_19_19_2_c20_pass e he
  · exact certRowsW_19_19_2_c21_pass e he

def certTableW_19 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) :=
  certTableW_19_g0 ++ (certTableW_19_g1 ++ (certTableW_19_g2 ++ (certTableW_19_g3 ++ (certTableW_19_g4 ++ (certTableW_19_g5 ++ (certTableW_19_g6 ++ (certTableW_19_g7 ++ (certTableW_19_g8 ++ (certTableW_19_g9)))))))))

theorem certTableW_19_pass :
    ∀ p ∈ certTableW_19, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  unfold certTableW_19 at hp
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g0_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g1_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g2_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g3_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g4_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g5_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g6_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g7_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_19_g8_pass p hp_g e he
  exact certTableW_19_g9_pass p hp e he

/-! ## Per-Slice Tables (`n = 19`) -/

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 37/16`, `M = 2048`. -/
def tableRppW_19_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1233), (19, 3, 1, 1233),
   (19, 3, 2, 899), (19, 4, 0, 1284), (19, 4, 1, 1284), (19, 4, 2, 1284), (19, 4, 3, 977),
   (19, 5, 0, 1298), (19, 5, 1, 1298), (19, 5, 2, 1298), (19, 5, 3, 1298), (19, 5, 4, 1028),
   (19, 6, 0, 1279), (19, 6, 1, 1279), (19, 6, 2, 1279), (19, 6, 3, 1279), (19, 6, 4, 1279),
   (19, 6, 5, 1042), (19, 7, 0, 1233), (19, 7, 1, 1233), (19, 7, 2, 1233), (19, 7, 3, 1233),
   (19, 7, 4, 1233), (19, 7, 5, 1233), (19, 7, 6, 1023), (19, 8, 0, 1165), (19, 8, 1, 1165),
   (19, 8, 2, 1165), (19, 8, 3, 1165), (19, 8, 4, 1165), (19, 8, 5, 1165), (19, 8, 6, 1165),
   (19, 8, 7, 977), (19, 9, 0, 1079), (19, 9, 1, 1079), (19, 9, 2, 1079), (19, 9, 3, 1079),
   (19, 9, 4, 1079), (19, 9, 5, 1079), (19, 9, 6, 1079), (19, 9, 7, 1079), (19, 9, 8, 909),
   (19, 10, 0, 979), (19, 10, 1, 979), (19, 10, 2, 979), (19, 10, 3, 979), (19, 10, 4, 979),
   (19, 10, 5, 979), (19, 10, 6, 979), (19, 10, 7, 979), (19, 10, 8, 979), (19, 10, 9, 823),
   (19, 11, 0, 868), (19, 11, 1, 868), (19, 11, 2, 868), (19, 11, 3, 868), (19, 11, 4, 868),
   (19, 11, 5, 868), (19, 11, 6, 868), (19, 11, 7, 868), (19, 11, 8, 868), (19, 11, 9, 868),
   (19, 11, 10, 723), (19, 12, 0, 747), (19, 12, 1, 747), (19, 12, 2, 747), (19, 12, 3, 747),
   (19, 12, 4, 747), (19, 12, 5, 747), (19, 12, 6, 747), (19, 12, 7, 747), (19, 12, 8, 747),
   (19, 12, 9, 747), (19, 12, 10, 747), (19, 12, 11, 612), (19, 13, 0, 621), (19, 13, 1, 621),
   (19, 13, 2, 621), (19, 13, 3, 621), (19, 13, 4, 621), (19, 13, 5, 621), (19, 13, 6, 621),
   (19, 13, 7, 621), (19, 13, 8, 621), (19, 13, 9, 621), (19, 13, 10, 621), (19, 13, 11, 621),
   (19, 13, 12, 491), (19, 14, 0, 490), (19, 14, 1, 490), (19, 14, 2, 490), (19, 14, 3, 490),
   (19, 14, 4, 490), (19, 14, 5, 490), (19, 14, 6, 490), (19, 14, 7, 490), (19, 14, 8, 490),
   (19, 14, 9, 490), (19, 14, 10, 490), (19, 14, 11, 490), (19, 14, 12, 490), (19, 14, 13, 365),
   (19, 15, 0, 359), (19, 15, 1, 359), (19, 15, 2, 359), (19, 15, 3, 359), (19, 15, 4, 359),
   (19, 15, 5, 359), (19, 15, 6, 359), (19, 15, 7, 359), (19, 15, 8, 359), (19, 15, 9, 359),
   (19, 15, 10, 359), (19, 15, 11, 359), (19, 15, 12, 359), (19, 15, 13, 359), (19, 15, 14, 234),
   (19, 16, 0, 233), (19, 16, 1, 233), (19, 16, 2, 233), (19, 16, 3, 233), (19, 16, 4, 233),
   (19, 16, 5, 233), (19, 16, 6, 233), (19, 16, 7, 233), (19, 16, 8, 233), (19, 16, 9, 233),
   (19, 16, 10, 233), (19, 16, 11, 233), (19, 16, 12, 233), (19, 16, 13, 233), (19, 16, 14, 189),
   (19, 16, 15, 103), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 72), (19, 17, 11, 72), (19, 17, 12, 70), (19, 17, 13, 60),
   (19, 17, 14, 46), (19, 17, 15, 22)]

theorem tableRppW_19_37_16_pass :
    ∀ e ∈ tableRppW_19_37_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 19/8`, `M = 2048`. -/
def tableRppW_19_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1232), (19, 3, 1, 1232),
   (19, 3, 2, 899), (19, 4, 0, 1281), (19, 4, 1, 1281), (19, 4, 2, 1281), (19, 4, 3, 976),
   (19, 5, 0, 1296), (19, 5, 1, 1296), (19, 5, 2, 1296), (19, 5, 3, 1296), (19, 5, 4, 1025),
   (19, 6, 0, 1276), (19, 6, 1, 1276), (19, 6, 2, 1276), (19, 6, 3, 1276), (19, 6, 4, 1276),
   (19, 6, 5, 1040), (19, 7, 0, 1230), (19, 7, 1, 1230), (19, 7, 2, 1230), (19, 7, 3, 1230),
   (19, 7, 4, 1230), (19, 7, 5, 1230), (19, 7, 6, 1020), (19, 8, 0, 1162), (19, 8, 1, 1162),
   (19, 8, 2, 1162), (19, 8, 3, 1162), (19, 8, 4, 1162), (19, 8, 5, 1162), (19, 8, 6, 1162),
   (19, 8, 7, 974), (19, 9, 0, 1077), (19, 9, 1, 1077), (19, 9, 2, 1077), (19, 9, 3, 1077),
   (19, 9, 4, 1077), (19, 9, 5, 1077), (19, 9, 6, 1077), (19, 9, 7, 1077), (19, 9, 8, 906),
   (19, 10, 0, 977), (19, 10, 1, 977), (19, 10, 2, 977), (19, 10, 3, 977), (19, 10, 4, 977),
   (19, 10, 5, 977), (19, 10, 6, 977), (19, 10, 7, 977), (19, 10, 8, 977), (19, 10, 9, 821),
   (19, 11, 0, 865), (19, 11, 1, 865), (19, 11, 2, 865), (19, 11, 3, 865), (19, 11, 4, 865),
   (19, 11, 5, 865), (19, 11, 6, 865), (19, 11, 7, 865), (19, 11, 8, 865), (19, 11, 9, 865),
   (19, 11, 10, 721), (19, 12, 0, 745), (19, 12, 1, 745), (19, 12, 2, 745), (19, 12, 3, 745),
   (19, 12, 4, 745), (19, 12, 5, 745), (19, 12, 6, 745), (19, 12, 7, 745), (19, 12, 8, 745),
   (19, 12, 9, 745), (19, 12, 10, 745), (19, 12, 11, 609), (19, 13, 0, 619), (19, 13, 1, 619),
   (19, 13, 2, 619), (19, 13, 3, 619), (19, 13, 4, 619), (19, 13, 5, 619), (19, 13, 6, 619),
   (19, 13, 7, 619), (19, 13, 8, 619), (19, 13, 9, 619), (19, 13, 10, 619), (19, 13, 11, 619),
   (19, 13, 12, 489), (19, 14, 0, 488), (19, 14, 1, 488), (19, 14, 2, 488), (19, 14, 3, 488),
   (19, 14, 4, 488), (19, 14, 5, 488), (19, 14, 6, 488), (19, 14, 7, 488), (19, 14, 8, 488),
   (19, 14, 9, 488), (19, 14, 10, 488), (19, 14, 11, 488), (19, 14, 12, 488), (19, 14, 13, 363),
   (19, 15, 0, 358), (19, 15, 1, 358), (19, 15, 2, 358), (19, 15, 3, 358), (19, 15, 4, 358),
   (19, 15, 5, 358), (19, 15, 6, 358), (19, 15, 7, 358), (19, 15, 8, 358), (19, 15, 9, 358),
   (19, 15, 10, 358), (19, 15, 11, 358), (19, 15, 12, 358), (19, 15, 13, 358), (19, 15, 14, 232),
   (19, 16, 0, 231), (19, 16, 1, 231), (19, 16, 2, 231), (19, 16, 3, 231), (19, 16, 4, 231),
   (19, 16, 5, 231), (19, 16, 6, 231), (19, 16, 7, 231), (19, 16, 8, 231), (19, 16, 9, 231),
   (19, 16, 10, 231), (19, 16, 11, 231), (19, 16, 12, 231), (19, 16, 13, 231), (19, 16, 14, 187),
   (19, 16, 15, 102), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 72), (19, 17, 11, 72), (19, 17, 12, 69), (19, 17, 13, 59),
   (19, 17, 14, 45), (19, 17, 15, 21)]

theorem tableRppW_19_19_8_pass :
    ∀ e ∈ tableRppW_19_19_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 43/16`, `M = 2048`. -/
def tableRppW_19_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1230), (19, 3, 1, 1230),
   (19, 3, 2, 899), (19, 4, 0, 1270), (19, 4, 1, 1270), (19, 4, 2, 1270), (19, 4, 3, 974),
   (19, 5, 0, 1283), (19, 5, 1, 1283), (19, 5, 2, 1283), (19, 5, 3, 1283), (19, 5, 4, 1014),
   (19, 6, 0, 1264), (19, 6, 1, 1264), (19, 6, 2, 1264), (19, 6, 3, 1264), (19, 6, 4, 1264),
   (19, 6, 5, 1027), (19, 7, 0, 1218), (19, 7, 1, 1218), (19, 7, 2, 1218), (19, 7, 3, 1218),
   (19, 7, 4, 1218), (19, 7, 5, 1218), (19, 7, 6, 1008), (19, 8, 0, 1150), (19, 8, 1, 1150),
   (19, 8, 2, 1150), (19, 8, 3, 1150), (19, 8, 4, 1150), (19, 8, 5, 1150), (19, 8, 6, 1150),
   (19, 8, 7, 962), (19, 9, 0, 1065), (19, 9, 1, 1065), (19, 9, 2, 1065), (19, 9, 3, 1065),
   (19, 9, 4, 1065), (19, 9, 5, 1065), (19, 9, 6, 1065), (19, 9, 7, 1065), (19, 9, 8, 894),
   (19, 10, 0, 965), (19, 10, 1, 965), (19, 10, 2, 965), (19, 10, 3, 965), (19, 10, 4, 965),
   (19, 10, 5, 965), (19, 10, 6, 965), (19, 10, 7, 965), (19, 10, 8, 965), (19, 10, 9, 809),
   (19, 11, 0, 854), (19, 11, 1, 854), (19, 11, 2, 854), (19, 11, 3, 854), (19, 11, 4, 854),
   (19, 11, 5, 854), (19, 11, 6, 854), (19, 11, 7, 854), (19, 11, 8, 854), (19, 11, 9, 854),
   (19, 11, 10, 709), (19, 12, 0, 735), (19, 12, 1, 735), (19, 12, 2, 735), (19, 12, 3, 735),
   (19, 12, 4, 735), (19, 12, 5, 735), (19, 12, 6, 735), (19, 12, 7, 735), (19, 12, 8, 735),
   (19, 12, 9, 735), (19, 12, 10, 735), (19, 12, 11, 598), (19, 13, 0, 609), (19, 13, 1, 609),
   (19, 13, 2, 609), (19, 13, 3, 609), (19, 13, 4, 609), (19, 13, 5, 609), (19, 13, 6, 609),
   (19, 13, 7, 609), (19, 13, 8, 609), (19, 13, 9, 609), (19, 13, 10, 609), (19, 13, 11, 609),
   (19, 13, 12, 479), (19, 14, 0, 480), (19, 14, 1, 480), (19, 14, 2, 480), (19, 14, 3, 480),
   (19, 14, 4, 480), (19, 14, 5, 480), (19, 14, 6, 480), (19, 14, 7, 480), (19, 14, 8, 480),
   (19, 14, 9, 480), (19, 14, 10, 480), (19, 14, 11, 480), (19, 14, 12, 480), (19, 14, 13, 353),
   (19, 15, 0, 350), (19, 15, 1, 350), (19, 15, 2, 350), (19, 15, 3, 350), (19, 15, 4, 350),
   (19, 15, 5, 350), (19, 15, 6, 350), (19, 15, 7, 350), (19, 15, 8, 350), (19, 15, 9, 350),
   (19, 15, 10, 350), (19, 15, 11, 350), (19, 15, 12, 350), (19, 15, 13, 350), (19, 15, 14, 224),
   (19, 16, 0, 225), (19, 16, 1, 225), (19, 16, 2, 225), (19, 16, 3, 225), (19, 16, 4, 225),
   (19, 16, 5, 225), (19, 16, 6, 225), (19, 16, 7, 225), (19, 16, 8, 225), (19, 16, 9, 225),
   (19, 16, 10, 225), (19, 16, 11, 225), (19, 16, 12, 225), (19, 16, 13, 225), (19, 16, 14, 181),
   (19, 16, 15, 94), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 72), (19, 17, 11, 71), (19, 17, 12, 64), (19, 17, 13, 54),
   (19, 17, 14, 40), (19, 17, 15, 16)]

theorem tableRppW_19_43_16_pass :
    ∀ e ∈ tableRppW_19_43_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 23/8`, `M = 2048`. -/
def tableRppW_19_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1264), (19, 4, 1, 1264), (19, 4, 2, 1264), (19, 4, 3, 973),
   (19, 5, 0, 1277), (19, 5, 1, 1277), (19, 5, 2, 1277), (19, 5, 3, 1277), (19, 5, 4, 1008),
   (19, 6, 0, 1257), (19, 6, 1, 1257), (19, 6, 2, 1257), (19, 6, 3, 1257), (19, 6, 4, 1257),
   (19, 6, 5, 1021), (19, 7, 0, 1211), (19, 7, 1, 1211), (19, 7, 2, 1211), (19, 7, 3, 1211),
   (19, 7, 4, 1211), (19, 7, 5, 1211), (19, 7, 6, 1001), (19, 8, 0, 1143), (19, 8, 1, 1143),
   (19, 8, 2, 1143), (19, 8, 3, 1143), (19, 8, 4, 1143), (19, 8, 5, 1143), (19, 8, 6, 1143),
   (19, 8, 7, 955), (19, 9, 0, 1058), (19, 9, 1, 1058), (19, 9, 2, 1058), (19, 9, 3, 1058),
   (19, 9, 4, 1058), (19, 9, 5, 1058), (19, 9, 6, 1058), (19, 9, 7, 1058), (19, 9, 8, 887),
   (19, 10, 0, 959), (19, 10, 1, 959), (19, 10, 2, 959), (19, 10, 3, 959), (19, 10, 4, 959),
   (19, 10, 5, 959), (19, 10, 6, 959), (19, 10, 7, 959), (19, 10, 8, 959), (19, 10, 9, 802),
   (19, 11, 0, 848), (19, 11, 1, 848), (19, 11, 2, 848), (19, 11, 3, 848), (19, 11, 4, 848),
   (19, 11, 5, 848), (19, 11, 6, 848), (19, 11, 7, 848), (19, 11, 8, 848), (19, 11, 9, 848),
   (19, 11, 10, 703), (19, 12, 0, 729), (19, 12, 1, 729), (19, 12, 2, 729), (19, 12, 3, 729),
   (19, 12, 4, 729), (19, 12, 5, 729), (19, 12, 6, 729), (19, 12, 7, 729), (19, 12, 8, 729),
   (19, 12, 9, 729), (19, 12, 10, 729), (19, 12, 11, 592), (19, 13, 0, 604), (19, 13, 1, 604),
   (19, 13, 2, 604), (19, 13, 3, 604), (19, 13, 4, 604), (19, 13, 5, 604), (19, 13, 6, 604),
   (19, 13, 7, 604), (19, 13, 8, 604), (19, 13, 9, 604), (19, 13, 10, 604), (19, 13, 11, 604),
   (19, 13, 12, 473), (19, 14, 0, 475), (19, 14, 1, 475), (19, 14, 2, 475), (19, 14, 3, 475),
   (19, 14, 4, 475), (19, 14, 5, 475), (19, 14, 6, 475), (19, 14, 7, 475), (19, 14, 8, 475),
   (19, 14, 9, 475), (19, 14, 10, 475), (19, 14, 11, 475), (19, 14, 12, 475), (19, 14, 13, 348),
   (19, 15, 0, 346), (19, 15, 1, 346), (19, 15, 2, 346), (19, 15, 3, 346), (19, 15, 4, 346),
   (19, 15, 5, 346), (19, 15, 6, 346), (19, 15, 7, 346), (19, 15, 8, 346), (19, 15, 9, 346),
   (19, 15, 10, 346), (19, 15, 11, 346), (19, 15, 12, 346), (19, 15, 13, 346), (19, 15, 14, 219),
   (19, 16, 0, 222), (19, 16, 1, 222), (19, 16, 2, 222), (19, 16, 3, 222), (19, 16, 4, 222),
   (19, 16, 5, 222), (19, 16, 6, 222), (19, 16, 7, 222), (19, 16, 8, 222), (19, 16, 9, 222),
   (19, 16, 10, 222), (19, 16, 11, 222), (19, 16, 12, 222), (19, 16, 13, 222), (19, 16, 14, 177),
   (19, 16, 15, 90), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 72), (19, 17, 11, 69), (19, 17, 12, 61), (19, 17, 13, 51),
   (19, 17, 14, 37), (19, 17, 15, 13)]

theorem tableRppW_19_23_8_pass :
    ∀ e ∈ tableRppW_19_23_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 49/16`, `M = 2048`. -/
def tableRppW_19_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1260), (19, 4, 1, 1260), (19, 4, 2, 1260), (19, 4, 3, 973),
   (19, 5, 0, 1270), (19, 5, 1, 1270), (19, 5, 2, 1270), (19, 5, 3, 1270), (19, 5, 4, 1004),
   (19, 6, 0, 1250), (19, 6, 1, 1250), (19, 6, 2, 1250), (19, 6, 3, 1250), (19, 6, 4, 1250),
   (19, 6, 5, 1014), (19, 7, 0, 1204), (19, 7, 1, 1204), (19, 7, 2, 1204), (19, 7, 3, 1204),
   (19, 7, 4, 1204), (19, 7, 5, 1204), (19, 7, 6, 994), (19, 8, 0, 1137), (19, 8, 1, 1137),
   (19, 8, 2, 1137), (19, 8, 3, 1137), (19, 8, 4, 1137), (19, 8, 5, 1137), (19, 8, 6, 1137),
   (19, 8, 7, 948), (19, 9, 0, 1052), (19, 9, 1, 1052), (19, 9, 2, 1052), (19, 9, 3, 1052),
   (19, 9, 4, 1052), (19, 9, 5, 1052), (19, 9, 6, 1052), (19, 9, 7, 1052), (19, 9, 8, 881),
   (19, 10, 0, 953), (19, 10, 1, 953), (19, 10, 2, 953), (19, 10, 3, 953), (19, 10, 4, 953),
   (19, 10, 5, 953), (19, 10, 6, 953), (19, 10, 7, 953), (19, 10, 8, 953), (19, 10, 9, 796),
   (19, 11, 0, 843), (19, 11, 1, 843), (19, 11, 2, 843), (19, 11, 3, 843), (19, 11, 4, 843),
   (19, 11, 5, 843), (19, 11, 6, 843), (19, 11, 7, 843), (19, 11, 8, 843), (19, 11, 9, 843),
   (19, 11, 10, 697), (19, 12, 0, 724), (19, 12, 1, 724), (19, 12, 2, 724), (19, 12, 3, 724),
   (19, 12, 4, 724), (19, 12, 5, 724), (19, 12, 6, 724), (19, 12, 7, 724), (19, 12, 8, 724),
   (19, 12, 9, 724), (19, 12, 10, 724), (19, 12, 11, 587), (19, 13, 0, 599), (19, 13, 1, 599),
   (19, 13, 2, 599), (19, 13, 3, 599), (19, 13, 4, 599), (19, 13, 5, 599), (19, 13, 6, 599),
   (19, 13, 7, 599), (19, 13, 8, 599), (19, 13, 9, 599), (19, 13, 10, 599), (19, 13, 11, 599),
   (19, 13, 12, 468), (19, 14, 0, 471), (19, 14, 1, 471), (19, 14, 2, 471), (19, 14, 3, 471),
   (19, 14, 4, 471), (19, 14, 5, 471), (19, 14, 6, 471), (19, 14, 7, 471), (19, 14, 8, 471),
   (19, 14, 9, 471), (19, 14, 10, 471), (19, 14, 11, 471), (19, 14, 12, 471), (19, 14, 13, 343),
   (19, 15, 0, 343), (19, 15, 1, 343), (19, 15, 2, 343), (19, 15, 3, 343), (19, 15, 4, 343),
   (19, 15, 5, 343), (19, 15, 6, 343), (19, 15, 7, 343), (19, 15, 8, 343), (19, 15, 9, 343),
   (19, 15, 10, 343), (19, 15, 11, 343), (19, 15, 12, 343), (19, 15, 13, 343), (19, 15, 14, 215),
   (19, 16, 0, 219), (19, 16, 1, 219), (19, 16, 2, 219), (19, 16, 3, 219), (19, 16, 4, 219),
   (19, 16, 5, 219), (19, 16, 6, 219), (19, 16, 7, 219), (19, 16, 8, 219), (19, 16, 9, 219),
   (19, 16, 10, 219), (19, 16, 11, 219), (19, 16, 12, 219), (19, 16, 13, 219), (19, 16, 14, 174),
   (19, 16, 15, 87), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 72), (19, 17, 11, 66), (19, 17, 12, 59), (19, 17, 13, 49),
   (19, 17, 14, 34), (19, 17, 15, 10)]

theorem tableRppW_19_49_16_pass :
    ∀ e ∈ tableRppW_19_49_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 51/16`, `M = 2048`. -/
def tableRppW_19_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1258), (19, 4, 1, 1258), (19, 4, 2, 1258), (19, 4, 3, 973),
   (19, 5, 0, 1266), (19, 5, 1, 1266), (19, 5, 2, 1266), (19, 5, 3, 1266), (19, 5, 4, 1002),
   (19, 6, 0, 1246), (19, 6, 1, 1246), (19, 6, 2, 1246), (19, 6, 3, 1246), (19, 6, 4, 1246),
   (19, 6, 5, 1010), (19, 7, 0, 1200), (19, 7, 1, 1200), (19, 7, 2, 1200), (19, 7, 3, 1200),
   (19, 7, 4, 1200), (19, 7, 5, 1200), (19, 7, 6, 990), (19, 8, 0, 1133), (19, 8, 1, 1133),
   (19, 8, 2, 1133), (19, 8, 3, 1133), (19, 8, 4, 1133), (19, 8, 5, 1133), (19, 8, 6, 1133),
   (19, 8, 7, 944), (19, 9, 0, 1048), (19, 9, 1, 1048), (19, 9, 2, 1048), (19, 9, 3, 1048),
   (19, 9, 4, 1048), (19, 9, 5, 1048), (19, 9, 6, 1048), (19, 9, 7, 1048), (19, 9, 8, 877),
   (19, 10, 0, 949), (19, 10, 1, 949), (19, 10, 2, 949), (19, 10, 3, 949), (19, 10, 4, 949),
   (19, 10, 5, 949), (19, 10, 6, 949), (19, 10, 7, 949), (19, 10, 8, 949), (19, 10, 9, 792),
   (19, 11, 0, 839), (19, 11, 1, 839), (19, 11, 2, 839), (19, 11, 3, 839), (19, 11, 4, 839),
   (19, 11, 5, 839), (19, 11, 6, 839), (19, 11, 7, 839), (19, 11, 8, 839), (19, 11, 9, 839),
   (19, 11, 10, 693), (19, 12, 0, 721), (19, 12, 1, 721), (19, 12, 2, 721), (19, 12, 3, 721),
   (19, 12, 4, 721), (19, 12, 5, 721), (19, 12, 6, 721), (19, 12, 7, 721), (19, 12, 8, 721),
   (19, 12, 9, 721), (19, 12, 10, 721), (19, 12, 11, 583), (19, 13, 0, 596), (19, 13, 1, 596),
   (19, 13, 2, 596), (19, 13, 3, 596), (19, 13, 4, 596), (19, 13, 5, 596), (19, 13, 6, 596),
   (19, 13, 7, 596), (19, 13, 8, 596), (19, 13, 9, 596), (19, 13, 10, 596), (19, 13, 11, 596),
   (19, 13, 12, 465), (19, 14, 0, 468), (19, 14, 1, 468), (19, 14, 2, 468), (19, 14, 3, 468),
   (19, 14, 4, 468), (19, 14, 5, 468), (19, 14, 6, 468), (19, 14, 7, 468), (19, 14, 8, 468),
   (19, 14, 9, 468), (19, 14, 10, 468), (19, 14, 11, 468), (19, 14, 12, 468), (19, 14, 13, 340),
   (19, 15, 0, 340), (19, 15, 1, 340), (19, 15, 2, 340), (19, 15, 3, 340), (19, 15, 4, 340),
   (19, 15, 5, 340), (19, 15, 6, 340), (19, 15, 7, 340), (19, 15, 8, 340), (19, 15, 9, 340),
   (19, 15, 10, 340), (19, 15, 11, 340), (19, 15, 12, 340), (19, 15, 13, 340), (19, 15, 14, 212),
   (19, 16, 0, 218), (19, 16, 1, 218), (19, 16, 2, 218), (19, 16, 3, 218), (19, 16, 4, 218),
   (19, 16, 5, 218), (19, 16, 6, 218), (19, 16, 7, 218), (19, 16, 8, 218), (19, 16, 9, 218),
   (19, 16, 10, 218), (19, 16, 11, 218), (19, 16, 12, 218), (19, 16, 13, 218), (19, 16, 14, 172),
   (19, 16, 15, 84), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 70), (19, 17, 11, 65), (19, 17, 12, 58), (19, 17, 13, 48),
   (19, 17, 14, 33), (19, 17, 15, 9)]

theorem tableRppW_19_51_16_pass :
    ∀ e ∈ tableRppW_19_51_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 53/16`, `M = 2048`. -/
def tableRppW_19_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1256), (19, 4, 1, 1256), (19, 4, 2, 1256), (19, 4, 3, 973),
   (19, 5, 0, 1262), (19, 5, 1, 1262), (19, 5, 2, 1262), (19, 5, 3, 1262), (19, 5, 4, 1000),
   (19, 6, 0, 1242), (19, 6, 1, 1242), (19, 6, 2, 1242), (19, 6, 3, 1242), (19, 6, 4, 1242),
   (19, 6, 5, 1006), (19, 7, 0, 1196), (19, 7, 1, 1196), (19, 7, 2, 1196), (19, 7, 3, 1196),
   (19, 7, 4, 1196), (19, 7, 5, 1196), (19, 7, 6, 986), (19, 8, 0, 1129), (19, 8, 1, 1129),
   (19, 8, 2, 1129), (19, 8, 3, 1129), (19, 8, 4, 1129), (19, 8, 5, 1129), (19, 8, 6, 1129),
   (19, 8, 7, 940), (19, 9, 0, 1044), (19, 9, 1, 1044), (19, 9, 2, 1044), (19, 9, 3, 1044),
   (19, 9, 4, 1044), (19, 9, 5, 1044), (19, 9, 6, 1044), (19, 9, 7, 1044), (19, 9, 8, 873),
   (19, 10, 0, 946), (19, 10, 1, 946), (19, 10, 2, 946), (19, 10, 3, 946), (19, 10, 4, 946),
   (19, 10, 5, 946), (19, 10, 6, 946), (19, 10, 7, 946), (19, 10, 8, 946), (19, 10, 9, 788),
   (19, 11, 0, 836), (19, 11, 1, 836), (19, 11, 2, 836), (19, 11, 3, 836), (19, 11, 4, 836),
   (19, 11, 5, 836), (19, 11, 6, 836), (19, 11, 7, 836), (19, 11, 8, 836), (19, 11, 9, 836),
   (19, 11, 10, 690), (19, 12, 0, 717), (19, 12, 1, 717), (19, 12, 2, 717), (19, 12, 3, 717),
   (19, 12, 4, 717), (19, 12, 5, 717), (19, 12, 6, 717), (19, 12, 7, 717), (19, 12, 8, 717),
   (19, 12, 9, 717), (19, 12, 10, 717), (19, 12, 11, 580), (19, 13, 0, 593), (19, 13, 1, 593),
   (19, 13, 2, 593), (19, 13, 3, 593), (19, 13, 4, 593), (19, 13, 5, 593), (19, 13, 6, 593),
   (19, 13, 7, 593), (19, 13, 8, 593), (19, 13, 9, 593), (19, 13, 10, 593), (19, 13, 11, 593),
   (19, 13, 12, 461), (19, 14, 0, 466), (19, 14, 1, 466), (19, 14, 2, 466), (19, 14, 3, 466),
   (19, 14, 4, 466), (19, 14, 5, 466), (19, 14, 6, 466), (19, 14, 7, 466), (19, 14, 8, 466),
   (19, 14, 9, 466), (19, 14, 10, 466), (19, 14, 11, 466), (19, 14, 12, 466), (19, 14, 13, 337),
   (19, 15, 0, 338), (19, 15, 1, 338), (19, 15, 2, 338), (19, 15, 3, 338), (19, 15, 4, 338),
   (19, 15, 5, 338), (19, 15, 6, 338), (19, 15, 7, 338), (19, 15, 8, 338), (19, 15, 9, 338),
   (19, 15, 10, 338), (19, 15, 11, 338), (19, 15, 12, 338), (19, 15, 13, 338), (19, 15, 14, 210),
   (19, 16, 0, 216), (19, 16, 1, 216), (19, 16, 2, 216), (19, 16, 3, 216), (19, 16, 4, 216),
   (19, 16, 5, 216), (19, 16, 6, 216), (19, 16, 7, 216), (19, 16, 8, 216), (19, 16, 9, 216),
   (19, 16, 10, 216), (19, 16, 11, 216), (19, 16, 12, 216), (19, 16, 13, 216), (19, 16, 14, 170),
   (19, 16, 15, 82), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 69), (19, 17, 11, 64), (19, 17, 12, 56), (19, 17, 13, 46),
   (19, 17, 14, 32), (19, 17, 15, 7)]

theorem tableRppW_19_53_16_pass :
    ∀ e ∈ tableRppW_19_53_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 27/8`, `M = 2048`. -/
def tableRppW_19_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1256), (19, 4, 1, 1256), (19, 4, 2, 1256), (19, 4, 3, 973),
   (19, 5, 0, 1260), (19, 5, 1, 1260), (19, 5, 2, 1260), (19, 5, 3, 1260), (19, 5, 4, 1000),
   (19, 6, 0, 1240), (19, 6, 1, 1240), (19, 6, 2, 1240), (19, 6, 3, 1240), (19, 6, 4, 1240),
   (19, 6, 5, 1004), (19, 7, 0, 1194), (19, 7, 1, 1194), (19, 7, 2, 1194), (19, 7, 3, 1194),
   (19, 7, 4, 1194), (19, 7, 5, 1194), (19, 7, 6, 984), (19, 8, 0, 1127), (19, 8, 1, 1127),
   (19, 8, 2, 1127), (19, 8, 3, 1127), (19, 8, 4, 1127), (19, 8, 5, 1127), (19, 8, 6, 1127),
   (19, 8, 7, 938), (19, 9, 0, 1042), (19, 9, 1, 1042), (19, 9, 2, 1042), (19, 9, 3, 1042),
   (19, 9, 4, 1042), (19, 9, 5, 1042), (19, 9, 6, 1042), (19, 9, 7, 1042), (19, 9, 8, 871),
   (19, 10, 0, 944), (19, 10, 1, 944), (19, 10, 2, 944), (19, 10, 3, 944), (19, 10, 4, 944),
   (19, 10, 5, 944), (19, 10, 6, 944), (19, 10, 7, 944), (19, 10, 8, 944), (19, 10, 9, 786),
   (19, 11, 0, 834), (19, 11, 1, 834), (19, 11, 2, 834), (19, 11, 3, 834), (19, 11, 4, 834),
   (19, 11, 5, 834), (19, 11, 6, 834), (19, 11, 7, 834), (19, 11, 8, 834), (19, 11, 9, 834),
   (19, 11, 10, 688), (19, 12, 0, 716), (19, 12, 1, 716), (19, 12, 2, 716), (19, 12, 3, 716),
   (19, 12, 4, 716), (19, 12, 5, 716), (19, 12, 6, 716), (19, 12, 7, 716), (19, 12, 8, 716),
   (19, 12, 9, 716), (19, 12, 10, 716), (19, 12, 11, 578), (19, 13, 0, 592), (19, 13, 1, 592),
   (19, 13, 2, 592), (19, 13, 3, 592), (19, 13, 4, 592), (19, 13, 5, 592), (19, 13, 6, 592),
   (19, 13, 7, 592), (19, 13, 8, 592), (19, 13, 9, 592), (19, 13, 10, 592), (19, 13, 11, 592),
   (19, 13, 12, 460), (19, 14, 0, 464), (19, 14, 1, 464), (19, 14, 2, 464), (19, 14, 3, 464),
   (19, 14, 4, 464), (19, 14, 5, 464), (19, 14, 6, 464), (19, 14, 7, 464), (19, 14, 8, 464),
   (19, 14, 9, 464), (19, 14, 10, 464), (19, 14, 11, 464), (19, 14, 12, 464), (19, 14, 13, 336),
   (19, 15, 0, 337), (19, 15, 1, 337), (19, 15, 2, 337), (19, 15, 3, 337), (19, 15, 4, 337),
   (19, 15, 5, 337), (19, 15, 6, 337), (19, 15, 7, 337), (19, 15, 8, 337), (19, 15, 9, 337),
   (19, 15, 10, 337), (19, 15, 11, 337), (19, 15, 12, 337), (19, 15, 13, 337), (19, 15, 14, 208),
   (19, 16, 0, 215), (19, 16, 1, 215), (19, 16, 2, 215), (19, 16, 3, 215), (19, 16, 4, 215),
   (19, 16, 5, 215), (19, 16, 6, 215), (19, 16, 7, 215), (19, 16, 8, 215), (19, 16, 9, 215),
   (19, 16, 10, 215), (19, 16, 11, 215), (19, 16, 12, 215), (19, 16, 13, 215), (19, 16, 14, 170),
   (19, 16, 15, 81), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 69), (19, 17, 11, 63), (19, 17, 12, 56), (19, 17, 13, 46),
   (19, 17, 14, 31), (19, 17, 15, 6)]

theorem tableRppW_19_27_8_pass :
    ∀ e ∈ tableRppW_19_27_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 55/16`, `M = 2048`. -/
def tableRppW_19_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1255), (19, 4, 1, 1255), (19, 4, 2, 1255), (19, 4, 3, 973),
   (19, 5, 0, 1258), (19, 5, 1, 1258), (19, 5, 2, 1258), (19, 5, 3, 1258), (19, 5, 4, 999),
   (19, 6, 0, 1238), (19, 6, 1, 1238), (19, 6, 2, 1238), (19, 6, 3, 1238), (19, 6, 4, 1238),
   (19, 6, 5, 1002), (19, 7, 0, 1192), (19, 7, 1, 1192), (19, 7, 2, 1192), (19, 7, 3, 1192),
   (19, 7, 4, 1192), (19, 7, 5, 1192), (19, 7, 6, 982), (19, 8, 0, 1125), (19, 8, 1, 1125),
   (19, 8, 2, 1125), (19, 8, 3, 1125), (19, 8, 4, 1125), (19, 8, 5, 1125), (19, 8, 6, 1125),
   (19, 8, 7, 936), (19, 9, 0, 1041), (19, 9, 1, 1041), (19, 9, 2, 1041), (19, 9, 3, 1041),
   (19, 9, 4, 1041), (19, 9, 5, 1041), (19, 9, 6, 1041), (19, 9, 7, 1041), (19, 9, 8, 869),
   (19, 10, 0, 942), (19, 10, 1, 942), (19, 10, 2, 942), (19, 10, 3, 942), (19, 10, 4, 942),
   (19, 10, 5, 942), (19, 10, 6, 942), (19, 10, 7, 942), (19, 10, 8, 942), (19, 10, 9, 785),
   (19, 11, 0, 832), (19, 11, 1, 832), (19, 11, 2, 832), (19, 11, 3, 832), (19, 11, 4, 832),
   (19, 11, 5, 832), (19, 11, 6, 832), (19, 11, 7, 832), (19, 11, 8, 832), (19, 11, 9, 832),
   (19, 11, 10, 686), (19, 12, 0, 714), (19, 12, 1, 714), (19, 12, 2, 714), (19, 12, 3, 714),
   (19, 12, 4, 714), (19, 12, 5, 714), (19, 12, 6, 714), (19, 12, 7, 714), (19, 12, 8, 714),
   (19, 12, 9, 714), (19, 12, 10, 714), (19, 12, 11, 576), (19, 13, 0, 590), (19, 13, 1, 590),
   (19, 13, 2, 590), (19, 13, 3, 590), (19, 13, 4, 590), (19, 13, 5, 590), (19, 13, 6, 590),
   (19, 13, 7, 590), (19, 13, 8, 590), (19, 13, 9, 590), (19, 13, 10, 590), (19, 13, 11, 590),
   (19, 13, 12, 458), (19, 14, 0, 463), (19, 14, 1, 463), (19, 14, 2, 463), (19, 14, 3, 463),
   (19, 14, 4, 463), (19, 14, 5, 463), (19, 14, 6, 463), (19, 14, 7, 463), (19, 14, 8, 463),
   (19, 14, 9, 463), (19, 14, 10, 463), (19, 14, 11, 463), (19, 14, 12, 463), (19, 14, 13, 334),
   (19, 15, 0, 336), (19, 15, 1, 336), (19, 15, 2, 336), (19, 15, 3, 336), (19, 15, 4, 336),
   (19, 15, 5, 336), (19, 15, 6, 336), (19, 15, 7, 336), (19, 15, 8, 336), (19, 15, 9, 336),
   (19, 15, 10, 336), (19, 15, 11, 336), (19, 15, 12, 336), (19, 15, 13, 336), (19, 15, 14, 207),
   (19, 16, 0, 214), (19, 16, 1, 214), (19, 16, 2, 214), (19, 16, 3, 214), (19, 16, 4, 214),
   (19, 16, 5, 214), (19, 16, 6, 214), (19, 16, 7, 214), (19, 16, 8, 214), (19, 16, 9, 214),
   (19, 16, 10, 214), (19, 16, 11, 214), (19, 16, 12, 214), (19, 16, 13, 214), (19, 16, 14, 169),
   (19, 16, 15, 80), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 68), (19, 17, 11, 62), (19, 17, 12, 55), (19, 17, 13, 45),
   (19, 17, 14, 30), (19, 17, 15, 6)]

theorem tableRppW_19_55_16_pass :
    ∀ e ∈ tableRppW_19_55_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 7/2`, `M = 2048`. -/
def tableRppW_19_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1255), (19, 4, 1, 1255), (19, 4, 2, 1255), (19, 4, 3, 973),
   (19, 5, 0, 1256), (19, 5, 1, 1256), (19, 5, 2, 1256), (19, 5, 3, 1256), (19, 5, 4, 999),
   (19, 6, 0, 1236), (19, 6, 1, 1236), (19, 6, 2, 1236), (19, 6, 3, 1236), (19, 6, 4, 1236),
   (19, 6, 5, 1000), (19, 7, 0, 1190), (19, 7, 1, 1190), (19, 7, 2, 1190), (19, 7, 3, 1190),
   (19, 7, 4, 1190), (19, 7, 5, 1190), (19, 7, 6, 980), (19, 8, 0, 1123), (19, 8, 1, 1123),
   (19, 8, 2, 1123), (19, 8, 3, 1123), (19, 8, 4, 1123), (19, 8, 5, 1123), (19, 8, 6, 1123),
   (19, 8, 7, 934), (19, 9, 0, 1039), (19, 9, 1, 1039), (19, 9, 2, 1039), (19, 9, 3, 1039),
   (19, 9, 4, 1039), (19, 9, 5, 1039), (19, 9, 6, 1039), (19, 9, 7, 1039), (19, 9, 8, 867),
   (19, 10, 0, 940), (19, 10, 1, 940), (19, 10, 2, 940), (19, 10, 3, 940), (19, 10, 4, 940),
   (19, 10, 5, 940), (19, 10, 6, 940), (19, 10, 7, 940), (19, 10, 8, 940), (19, 10, 9, 783),
   (19, 11, 0, 831), (19, 11, 1, 831), (19, 11, 2, 831), (19, 11, 3, 831), (19, 11, 4, 831),
   (19, 11, 5, 831), (19, 11, 6, 831), (19, 11, 7, 831), (19, 11, 8, 831), (19, 11, 9, 831),
   (19, 11, 10, 684), (19, 12, 0, 713), (19, 12, 1, 713), (19, 12, 2, 713), (19, 12, 3, 713),
   (19, 12, 4, 713), (19, 12, 5, 713), (19, 12, 6, 713), (19, 12, 7, 713), (19, 12, 8, 713),
   (19, 12, 9, 713), (19, 12, 10, 713), (19, 12, 11, 575), (19, 13, 0, 589), (19, 13, 1, 589),
   (19, 13, 2, 589), (19, 13, 3, 589), (19, 13, 4, 589), (19, 13, 5, 589), (19, 13, 6, 589),
   (19, 13, 7, 589), (19, 13, 8, 589), (19, 13, 9, 589), (19, 13, 10, 589), (19, 13, 11, 589),
   (19, 13, 12, 457), (19, 14, 0, 462), (19, 14, 1, 462), (19, 14, 2, 462), (19, 14, 3, 462),
   (19, 14, 4, 462), (19, 14, 5, 462), (19, 14, 6, 462), (19, 14, 7, 462), (19, 14, 8, 462),
   (19, 14, 9, 462), (19, 14, 10, 462), (19, 14, 11, 462), (19, 14, 12, 462), (19, 14, 13, 333),
   (19, 15, 0, 335), (19, 15, 1, 335), (19, 15, 2, 335), (19, 15, 3, 335), (19, 15, 4, 335),
   (19, 15, 5, 335), (19, 15, 6, 335), (19, 15, 7, 335), (19, 15, 8, 335), (19, 15, 9, 335),
   (19, 15, 10, 335), (19, 15, 11, 335), (19, 15, 12, 335), (19, 15, 13, 335), (19, 15, 14, 206),
   (19, 16, 0, 214), (19, 16, 1, 214), (19, 16, 2, 214), (19, 16, 3, 214), (19, 16, 4, 214),
   (19, 16, 5, 214), (19, 16, 6, 214), (19, 16, 7, 214), (19, 16, 8, 214), (19, 16, 9, 214),
   (19, 16, 10, 214), (19, 16, 11, 214), (19, 16, 12, 214), (19, 16, 13, 214), (19, 16, 14, 168),
   (19, 16, 15, 79), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 72), (19, 17, 10, 67), (19, 17, 11, 62), (19, 17, 12, 55), (19, 17, 13, 44),
   (19, 17, 14, 30), (19, 17, 15, 5)]

theorem tableRppW_19_7_2_pass :
    ∀ e ∈ tableRppW_19_7_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 29/8`, `M = 2048`. -/
def tableRppW_19_29_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1254), (19, 4, 1, 1254), (19, 4, 2, 1254), (19, 4, 3, 973),
   (19, 5, 0, 1253), (19, 5, 1, 1253), (19, 5, 2, 1253), (19, 5, 3, 1253), (19, 5, 4, 998),
   (19, 6, 0, 1233), (19, 6, 1, 1233), (19, 6, 2, 1233), (19, 6, 3, 1233), (19, 6, 4, 1233),
   (19, 6, 5, 997), (19, 7, 0, 1187), (19, 7, 1, 1187), (19, 7, 2, 1187), (19, 7, 3, 1187),
   (19, 7, 4, 1187), (19, 7, 5, 1187), (19, 7, 6, 977), (19, 8, 0, 1120), (19, 8, 1, 1120),
   (19, 8, 2, 1120), (19, 8, 3, 1120), (19, 8, 4, 1120), (19, 8, 5, 1120), (19, 8, 6, 1120),
   (19, 8, 7, 931), (19, 9, 0, 1035), (19, 9, 1, 1035), (19, 9, 2, 1035), (19, 9, 3, 1035),
   (19, 9, 4, 1035), (19, 9, 5, 1035), (19, 9, 6, 1035), (19, 9, 7, 1035), (19, 9, 8, 864),
   (19, 10, 0, 937), (19, 10, 1, 937), (19, 10, 2, 937), (19, 10, 3, 937), (19, 10, 4, 937),
   (19, 10, 5, 937), (19, 10, 6, 937), (19, 10, 7, 937), (19, 10, 8, 937), (19, 10, 9, 779),
   (19, 11, 0, 828), (19, 11, 1, 828), (19, 11, 2, 828), (19, 11, 3, 828), (19, 11, 4, 828),
   (19, 11, 5, 828), (19, 11, 6, 828), (19, 11, 7, 828), (19, 11, 8, 828), (19, 11, 9, 828),
   (19, 11, 10, 681), (19, 12, 0, 710), (19, 12, 1, 710), (19, 12, 2, 710), (19, 12, 3, 710),
   (19, 12, 4, 710), (19, 12, 5, 710), (19, 12, 6, 710), (19, 12, 7, 710), (19, 12, 8, 710),
   (19, 12, 9, 710), (19, 12, 10, 710), (19, 12, 11, 572), (19, 13, 0, 586), (19, 13, 1, 586),
   (19, 13, 2, 586), (19, 13, 3, 586), (19, 13, 4, 586), (19, 13, 5, 586), (19, 13, 6, 586),
   (19, 13, 7, 586), (19, 13, 8, 586), (19, 13, 9, 586), (19, 13, 10, 586), (19, 13, 11, 586),
   (19, 13, 12, 454), (19, 14, 0, 460), (19, 14, 1, 460), (19, 14, 2, 460), (19, 14, 3, 460),
   (19, 14, 4, 460), (19, 14, 5, 460), (19, 14, 6, 460), (19, 14, 7, 460), (19, 14, 8, 460),
   (19, 14, 9, 460), (19, 14, 10, 460), (19, 14, 11, 460), (19, 14, 12, 460), (19, 14, 13, 330),
   (19, 15, 0, 333), (19, 15, 1, 333), (19, 15, 2, 333), (19, 15, 3, 333), (19, 15, 4, 333),
   (19, 15, 5, 333), (19, 15, 6, 333), (19, 15, 7, 333), (19, 15, 8, 333), (19, 15, 9, 333),
   (19, 15, 10, 333), (19, 15, 11, 333), (19, 15, 12, 333), (19, 15, 13, 333), (19, 15, 14, 204),
   (19, 16, 0, 212), (19, 16, 1, 212), (19, 16, 2, 212), (19, 16, 3, 212), (19, 16, 4, 212),
   (19, 16, 5, 212), (19, 16, 6, 212), (19, 16, 7, 212), (19, 16, 8, 212), (19, 16, 9, 212),
   (19, 16, 10, 212), (19, 16, 11, 212), (19, 16, 12, 212), (19, 16, 13, 212), (19, 16, 14, 166),
   (19, 16, 15, 77), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 71), (19, 17, 10, 66), (19, 17, 11, 61), (19, 17, 12, 53), (19, 17, 13, 43),
   (19, 17, 14, 28), (19, 17, 15, 4)]

theorem tableRppW_19_29_8_pass :
    ∀ e ∈ tableRppW_19_29_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 31/8`, `M = 2048`. -/
def tableRppW_19_31_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1253), (19, 4, 1, 1253), (19, 4, 2, 1253), (19, 4, 3, 973),
   (19, 5, 0, 1248), (19, 5, 1, 1248), (19, 5, 2, 1248), (19, 5, 3, 1248), (19, 5, 4, 997),
   (19, 6, 0, 1225), (19, 6, 1, 1225), (19, 6, 2, 1225), (19, 6, 3, 1225), (19, 6, 4, 1225),
   (19, 6, 5, 992), (19, 7, 0, 1180), (19, 7, 1, 1180), (19, 7, 2, 1180), (19, 7, 3, 1180),
   (19, 7, 4, 1180), (19, 7, 5, 1180), (19, 7, 6, 969), (19, 8, 0, 1113), (19, 8, 1, 1113),
   (19, 8, 2, 1113), (19, 8, 3, 1113), (19, 8, 4, 1113), (19, 8, 5, 1113), (19, 8, 6, 1113),
   (19, 8, 7, 924), (19, 9, 0, 1029), (19, 9, 1, 1029), (19, 9, 2, 1029), (19, 9, 3, 1029),
   (19, 9, 4, 1029), (19, 9, 5, 1029), (19, 9, 6, 1029), (19, 9, 7, 1029), (19, 9, 8, 857),
   (19, 10, 0, 931), (19, 10, 1, 931), (19, 10, 2, 931), (19, 10, 3, 931), (19, 10, 4, 931),
   (19, 10, 5, 931), (19, 10, 6, 931), (19, 10, 7, 931), (19, 10, 8, 931), (19, 10, 9, 773),
   (19, 11, 0, 822), (19, 11, 1, 822), (19, 11, 2, 822), (19, 11, 3, 822), (19, 11, 4, 822),
   (19, 11, 5, 822), (19, 11, 6, 822), (19, 11, 7, 822), (19, 11, 8, 822), (19, 11, 9, 822),
   (19, 11, 10, 675), (19, 12, 0, 705), (19, 12, 1, 705), (19, 12, 2, 705), (19, 12, 3, 705),
   (19, 12, 4, 705), (19, 12, 5, 705), (19, 12, 6, 705), (19, 12, 7, 705), (19, 12, 8, 705),
   (19, 12, 9, 705), (19, 12, 10, 705), (19, 12, 11, 566), (19, 13, 0, 582), (19, 13, 1, 582),
   (19, 13, 2, 582), (19, 13, 3, 582), (19, 13, 4, 582), (19, 13, 5, 582), (19, 13, 6, 582),
   (19, 13, 7, 582), (19, 13, 8, 582), (19, 13, 9, 582), (19, 13, 10, 582), (19, 13, 11, 582),
   (19, 13, 12, 449), (19, 14, 0, 455), (19, 14, 1, 455), (19, 14, 2, 455), (19, 14, 3, 455),
   (19, 14, 4, 455), (19, 14, 5, 455), (19, 14, 6, 455), (19, 14, 7, 455), (19, 14, 8, 455),
   (19, 14, 9, 455), (19, 14, 10, 455), (19, 14, 11, 455), (19, 14, 12, 455), (19, 14, 13, 326),
   (19, 15, 0, 330), (19, 15, 1, 330), (19, 15, 2, 330), (19, 15, 3, 330), (19, 15, 4, 330),
   (19, 15, 5, 330), (19, 15, 6, 330), (19, 15, 7, 330), (19, 15, 8, 330), (19, 15, 9, 330),
   (19, 15, 10, 330), (19, 15, 11, 330), (19, 15, 12, 330), (19, 15, 13, 330), (19, 15, 14, 199),
   (19, 16, 0, 210), (19, 16, 1, 210), (19, 16, 2, 210), (19, 16, 3, 210), (19, 16, 4, 210),
   (19, 16, 5, 210), (19, 16, 6, 210), (19, 16, 7, 210), (19, 16, 8, 210), (19, 16, 9, 210),
   (19, 16, 10, 210), (19, 16, 11, 210), (19, 16, 12, 210), (19, 16, 13, 210), (19, 16, 14, 163),
   (19, 16, 15, 74), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 72),
   (19, 17, 9, 69), (19, 17, 10, 64), (19, 17, 11, 59), (19, 17, 12, 51), (19, 17, 13, 41),
   (19, 17, 14, 26), (19, 17, 15, 1)]

theorem tableRppW_19_31_8_pass :
    ∀ e ∈ tableRppW_19_31_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 35/8`, `M = 2048`. -/
def tableRppW_19_35_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1253), (19, 4, 1, 1253), (19, 4, 2, 1253), (19, 4, 3, 973),
   (19, 5, 0, 1243), (19, 5, 1, 1243), (19, 5, 2, 1243), (19, 5, 3, 1243), (19, 5, 4, 997),
   (19, 6, 0, 1212), (19, 6, 1, 1212), (19, 6, 2, 1212), (19, 6, 3, 1212), (19, 6, 4, 1212),
   (19, 6, 5, 987), (19, 7, 0, 1167), (19, 7, 1, 1167), (19, 7, 2, 1167), (19, 7, 3, 1167),
   (19, 7, 4, 1167), (19, 7, 5, 1167), (19, 7, 6, 956), (19, 8, 0, 1100), (19, 8, 1, 1100),
   (19, 8, 2, 1100), (19, 8, 3, 1100), (19, 8, 4, 1100), (19, 8, 5, 1100), (19, 8, 6, 1100),
   (19, 8, 7, 911), (19, 9, 0, 1017), (19, 9, 1, 1017), (19, 9, 2, 1017), (19, 9, 3, 1017),
   (19, 9, 4, 1017), (19, 9, 5, 1017), (19, 9, 6, 1017), (19, 9, 7, 1017), (19, 9, 8, 844),
   (19, 10, 0, 919), (19, 10, 1, 919), (19, 10, 2, 919), (19, 10, 3, 919), (19, 10, 4, 919),
   (19, 10, 5, 919), (19, 10, 6, 919), (19, 10, 7, 919), (19, 10, 8, 919), (19, 10, 9, 761),
   (19, 11, 0, 811), (19, 11, 1, 811), (19, 11, 2, 811), (19, 11, 3, 811), (19, 11, 4, 811),
   (19, 11, 5, 811), (19, 11, 6, 811), (19, 11, 7, 811), (19, 11, 8, 811), (19, 11, 9, 811),
   (19, 11, 10, 663), (19, 12, 0, 695), (19, 12, 1, 695), (19, 12, 2, 695), (19, 12, 3, 695),
   (19, 12, 4, 695), (19, 12, 5, 695), (19, 12, 6, 695), (19, 12, 7, 695), (19, 12, 8, 695),
   (19, 12, 9, 695), (19, 12, 10, 695), (19, 12, 11, 555), (19, 13, 0, 573), (19, 13, 1, 573),
   (19, 13, 2, 573), (19, 13, 3, 573), (19, 13, 4, 573), (19, 13, 5, 573), (19, 13, 6, 573),
   (19, 13, 7, 573), (19, 13, 8, 573), (19, 13, 9, 573), (19, 13, 10, 573), (19, 13, 11, 573),
   (19, 13, 12, 439), (19, 14, 0, 448), (19, 14, 1, 448), (19, 14, 2, 448), (19, 14, 3, 448),
   (19, 14, 4, 448), (19, 14, 5, 448), (19, 14, 6, 448), (19, 14, 7, 448), (19, 14, 8, 448),
   (19, 14, 9, 448), (19, 14, 10, 448), (19, 14, 11, 448), (19, 14, 12, 448), (19, 14, 13, 317),
   (19, 15, 0, 324), (19, 15, 1, 324), (19, 15, 2, 324), (19, 15, 3, 324), (19, 15, 4, 324),
   (19, 15, 5, 324), (19, 15, 6, 324), (19, 15, 7, 324), (19, 15, 8, 324), (19, 15, 9, 324),
   (19, 15, 10, 324), (19, 15, 11, 324), (19, 15, 12, 324), (19, 15, 13, 324), (19, 15, 14, 192),
   (19, 16, 0, 205), (19, 16, 1, 205), (19, 16, 2, 205), (19, 16, 3, 205), (19, 16, 4, 205),
   (19, 16, 5, 205), (19, 16, 6, 205), (19, 16, 7, 205), (19, 16, 8, 205), (19, 16, 9, 205),
   (19, 16, 10, 205), (19, 16, 11, 205), (19, 16, 12, 205), (19, 16, 13, 205), (19, 16, 14, 158),
   (19, 16, 15, 68), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 72), (19, 17, 8, 69),
   (19, 17, 9, 65), (19, 17, 10, 61), (19, 17, 11, 55), (19, 17, 12, 48), (19, 17, 13, 37),
   (19, 17, 14, 22)]

theorem tableRppW_19_35_8_pass :
    ∀ e ∈ tableRppW_19_35_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((35 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 77/16`, `M = 2048`. -/
def tableRppW_19_77_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1253), (19, 4, 1, 1253), (19, 4, 2, 1253), (19, 4, 3, 973),
   (19, 5, 0, 1243), (19, 5, 1, 1243), (19, 5, 2, 1243), (19, 5, 3, 1243), (19, 5, 4, 997),
   (19, 6, 0, 1207), (19, 6, 1, 1207), (19, 6, 2, 1207), (19, 6, 3, 1207), (19, 6, 4, 1207),
   (19, 6, 5, 987), (19, 7, 0, 1156), (19, 7, 1, 1156), (19, 7, 2, 1156), (19, 7, 3, 1156),
   (19, 7, 4, 1156), (19, 7, 5, 1156), (19, 7, 6, 951), (19, 8, 0, 1090), (19, 8, 1, 1090),
   (19, 8, 2, 1090), (19, 8, 3, 1090), (19, 8, 4, 1090), (19, 8, 5, 1090), (19, 8, 6, 1090),
   (19, 8, 7, 900), (19, 9, 0, 1007), (19, 9, 1, 1007), (19, 9, 2, 1007), (19, 9, 3, 1007),
   (19, 9, 4, 1007), (19, 9, 5, 1007), (19, 9, 6, 1007), (19, 9, 7, 1007), (19, 9, 8, 834),
   (19, 10, 0, 911), (19, 10, 1, 911), (19, 10, 2, 911), (19, 10, 3, 911), (19, 10, 4, 911),
   (19, 10, 5, 911), (19, 10, 6, 911), (19, 10, 7, 911), (19, 10, 8, 911), (19, 10, 9, 751),
   (19, 11, 0, 803), (19, 11, 1, 803), (19, 11, 2, 803), (19, 11, 3, 803), (19, 11, 4, 803),
   (19, 11, 5, 803), (19, 11, 6, 803), (19, 11, 7, 803), (19, 11, 8, 803), (19, 11, 9, 803),
   (19, 11, 10, 655), (19, 12, 0, 687), (19, 12, 1, 687), (19, 12, 2, 687), (19, 12, 3, 687),
   (19, 12, 4, 687), (19, 12, 5, 687), (19, 12, 6, 687), (19, 12, 7, 687), (19, 12, 8, 687),
   (19, 12, 9, 687), (19, 12, 10, 687), (19, 12, 11, 547), (19, 13, 0, 566), (19, 13, 1, 566),
   (19, 13, 2, 566), (19, 13, 3, 566), (19, 13, 4, 566), (19, 13, 5, 566), (19, 13, 6, 566),
   (19, 13, 7, 566), (19, 13, 8, 566), (19, 13, 9, 566), (19, 13, 10, 566), (19, 13, 11, 566),
   (19, 13, 12, 431), (19, 14, 0, 442), (19, 14, 1, 442), (19, 14, 2, 442), (19, 14, 3, 442),
   (19, 14, 4, 442), (19, 14, 5, 442), (19, 14, 6, 442), (19, 14, 7, 442), (19, 14, 8, 442),
   (19, 14, 9, 442), (19, 14, 10, 442), (19, 14, 11, 442), (19, 14, 12, 442), (19, 14, 13, 310),
   (19, 15, 0, 319), (19, 15, 1, 319), (19, 15, 2, 319), (19, 15, 3, 319), (19, 15, 4, 319),
   (19, 15, 5, 319), (19, 15, 6, 319), (19, 15, 7, 319), (19, 15, 8, 319), (19, 15, 9, 319),
   (19, 15, 10, 319), (19, 15, 11, 319), (19, 15, 12, 319), (19, 15, 13, 319), (19, 15, 14, 186),
   (19, 16, 0, 201), (19, 16, 1, 201), (19, 16, 2, 201), (19, 16, 3, 201), (19, 16, 4, 201),
   (19, 16, 5, 201), (19, 16, 6, 201), (19, 16, 7, 201), (19, 16, 8, 201), (19, 16, 9, 201),
   (19, 16, 10, 201), (19, 16, 11, 201), (19, 16, 12, 201), (19, 16, 13, 201), (19, 16, 14, 154),
   (19, 16, 15, 63), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 72), (19, 17, 7, 69), (19, 17, 8, 66),
   (19, 17, 9, 63), (19, 17, 10, 58), (19, 17, 11, 53), (19, 17, 12, 45), (19, 17, 13, 35),
   (19, 17, 14, 19)]

theorem tableRppW_19_77_16_pass :
    ∀ e ∈ tableRppW_19_77_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((77 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 5/1`, `M = 2048`. -/
def tableRppW_19_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1253), (19, 4, 1, 1253), (19, 4, 2, 1253), (19, 4, 3, 973),
   (19, 5, 0, 1243), (19, 5, 1, 1243), (19, 5, 2, 1243), (19, 5, 3, 1243), (19, 5, 4, 997),
   (19, 6, 0, 1205), (19, 6, 1, 1205), (19, 6, 2, 1205), (19, 6, 3, 1205), (19, 6, 4, 1205),
   (19, 6, 5, 987), (19, 7, 0, 1152), (19, 7, 1, 1152), (19, 7, 2, 1152), (19, 7, 3, 1152),
   (19, 7, 4, 1152), (19, 7, 5, 1152), (19, 7, 6, 949), (19, 8, 0, 1086), (19, 8, 1, 1086),
   (19, 8, 2, 1086), (19, 8, 3, 1086), (19, 8, 4, 1086), (19, 8, 5, 1086), (19, 8, 6, 1086),
   (19, 8, 7, 896), (19, 9, 0, 1003), (19, 9, 1, 1003), (19, 9, 2, 1003), (19, 9, 3, 1003),
   (19, 9, 4, 1003), (19, 9, 5, 1003), (19, 9, 6, 1003), (19, 9, 7, 1003), (19, 9, 8, 830),
   (19, 10, 0, 907), (19, 10, 1, 907), (19, 10, 2, 907), (19, 10, 3, 907), (19, 10, 4, 907),
   (19, 10, 5, 907), (19, 10, 6, 907), (19, 10, 7, 907), (19, 10, 8, 907), (19, 10, 9, 747),
   (19, 11, 0, 800), (19, 11, 1, 800), (19, 11, 2, 800), (19, 11, 3, 800), (19, 11, 4, 800),
   (19, 11, 5, 800), (19, 11, 6, 800), (19, 11, 7, 800), (19, 11, 8, 800), (19, 11, 9, 800),
   (19, 11, 10, 651), (19, 12, 0, 685), (19, 12, 1, 685), (19, 12, 2, 685), (19, 12, 3, 685),
   (19, 12, 4, 685), (19, 12, 5, 685), (19, 12, 6, 685), (19, 12, 7, 685), (19, 12, 8, 685),
   (19, 12, 9, 685), (19, 12, 10, 685), (19, 12, 11, 544), (19, 13, 0, 564), (19, 13, 1, 564),
   (19, 13, 2, 564), (19, 13, 3, 564), (19, 13, 4, 564), (19, 13, 5, 564), (19, 13, 6, 564),
   (19, 13, 7, 564), (19, 13, 8, 564), (19, 13, 9, 564), (19, 13, 10, 564), (19, 13, 11, 564),
   (19, 13, 12, 429), (19, 14, 0, 440), (19, 14, 1, 440), (19, 14, 2, 440), (19, 14, 3, 440),
   (19, 14, 4, 440), (19, 14, 5, 440), (19, 14, 6, 440), (19, 14, 7, 440), (19, 14, 8, 440),
   (19, 14, 9, 440), (19, 14, 10, 440), (19, 14, 11, 440), (19, 14, 12, 440), (19, 14, 13, 308),
   (19, 15, 0, 317), (19, 15, 1, 317), (19, 15, 2, 317), (19, 15, 3, 317), (19, 15, 4, 317),
   (19, 15, 5, 317), (19, 15, 6, 317), (19, 15, 7, 317), (19, 15, 8, 317), (19, 15, 9, 317),
   (19, 15, 10, 317), (19, 15, 11, 317), (19, 15, 12, 317), (19, 15, 13, 317), (19, 15, 14, 184),
   (19, 16, 0, 200), (19, 16, 1, 200), (19, 16, 2, 200), (19, 16, 3, 200), (19, 16, 4, 200),
   (19, 16, 5, 200), (19, 16, 6, 200), (19, 16, 7, 200), (19, 16, 8, 200), (19, 16, 9, 200),
   (19, 16, 10, 200), (19, 16, 11, 200), (19, 16, 12, 200), (19, 16, 13, 200), (19, 16, 14, 153),
   (19, 16, 15, 61), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 72), (19, 17, 6, 71), (19, 17, 7, 68), (19, 17, 8, 65),
   (19, 17, 9, 62), (19, 17, 10, 57), (19, 17, 11, 52), (19, 17, 12, 44), (19, 17, 13, 34),
   (19, 17, 14, 18)]

theorem tableRppW_19_5_1_pass :
    ∀ e ∈ tableRppW_19_5_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((5 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 11/2`, `M = 2048`. -/
def tableRppW_19_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1253), (19, 4, 1, 1253), (19, 4, 2, 1253), (19, 4, 3, 973),
   (19, 5, 0, 1243), (19, 5, 1, 1243), (19, 5, 2, 1243), (19, 5, 3, 1243), (19, 5, 4, 997),
   (19, 6, 0, 1205), (19, 6, 1, 1205), (19, 6, 2, 1205), (19, 6, 3, 1205), (19, 6, 4, 1205),
   (19, 6, 5, 987), (19, 7, 0, 1146), (19, 7, 1, 1146), (19, 7, 2, 1146), (19, 7, 3, 1146),
   (19, 7, 4, 1146), (19, 7, 5, 1146), (19, 7, 6, 949), (19, 8, 0, 1077), (19, 8, 1, 1077),
   (19, 8, 2, 1077), (19, 8, 3, 1077), (19, 8, 4, 1077), (19, 8, 5, 1077), (19, 8, 6, 1077),
   (19, 8, 7, 890), (19, 9, 0, 994), (19, 9, 1, 994), (19, 9, 2, 994), (19, 9, 3, 994),
   (19, 9, 4, 994), (19, 9, 5, 994), (19, 9, 6, 994), (19, 9, 7, 994), (19, 9, 8, 821),
   (19, 10, 0, 898), (19, 10, 1, 898), (19, 10, 2, 898), (19, 10, 3, 898), (19, 10, 4, 898),
   (19, 10, 5, 898), (19, 10, 6, 898), (19, 10, 7, 898), (19, 10, 8, 898), (19, 10, 9, 738),
   (19, 11, 0, 792), (19, 11, 1, 792), (19, 11, 2, 792), (19, 11, 3, 792), (19, 11, 4, 792),
   (19, 11, 5, 792), (19, 11, 6, 792), (19, 11, 7, 792), (19, 11, 8, 792), (19, 11, 9, 792),
   (19, 11, 10, 642), (19, 12, 0, 677), (19, 12, 1, 677), (19, 12, 2, 677), (19, 12, 3, 677),
   (19, 12, 4, 677), (19, 12, 5, 677), (19, 12, 6, 677), (19, 12, 7, 677), (19, 12, 8, 677),
   (19, 12, 9, 677), (19, 12, 10, 677), (19, 12, 11, 536), (19, 13, 0, 557), (19, 13, 1, 557),
   (19, 13, 2, 557), (19, 13, 3, 557), (19, 13, 4, 557), (19, 13, 5, 557), (19, 13, 6, 557),
   (19, 13, 7, 557), (19, 13, 8, 557), (19, 13, 9, 557), (19, 13, 10, 557), (19, 13, 11, 557),
   (19, 13, 12, 421), (19, 14, 0, 435), (19, 14, 1, 435), (19, 14, 2, 435), (19, 14, 3, 435),
   (19, 14, 4, 435), (19, 14, 5, 435), (19, 14, 6, 435), (19, 14, 7, 435), (19, 14, 8, 435),
   (19, 14, 9, 435), (19, 14, 10, 435), (19, 14, 11, 435), (19, 14, 12, 435), (19, 14, 13, 301),
   (19, 15, 0, 313), (19, 15, 1, 313), (19, 15, 2, 313), (19, 15, 3, 313), (19, 15, 4, 313),
   (19, 15, 5, 313), (19, 15, 6, 313), (19, 15, 7, 313), (19, 15, 8, 313), (19, 15, 9, 313),
   (19, 15, 10, 313), (19, 15, 11, 313), (19, 15, 12, 313), (19, 15, 13, 313), (19, 15, 14, 179),
   (19, 16, 0, 197), (19, 16, 1, 197), (19, 16, 2, 197), (19, 16, 3, 197), (19, 16, 4, 197),
   (19, 16, 5, 197), (19, 16, 6, 197), (19, 16, 7, 197), (19, 16, 8, 197), (19, 16, 9, 197),
   (19, 16, 10, 197), (19, 16, 11, 197), (19, 16, 12, 197), (19, 16, 13, 197), (19, 16, 14, 149),
   (19, 16, 15, 57), (19, 17, 0, 69), (19, 17, 1, 72), (19, 17, 2, 72), (19, 17, 3, 72),
   (19, 17, 4, 72), (19, 17, 5, 70), (19, 17, 6, 68), (19, 17, 7, 66), (19, 17, 8, 63),
   (19, 17, 9, 59), (19, 17, 10, 55), (19, 17, 11, 49), (19, 17, 12, 42), (19, 17, 13, 31),
   (19, 17, 14, 16)]

theorem tableRppW_19_11_2_pass :
    ∀ e ∈ tableRppW_19_11_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 19`, `W_hi = 19/2`, `M = 2048`. -/
def tableRppW_19_19_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 458), (19, 2, 0, 1155), (19, 2, 1, 740), (19, 3, 0, 1229), (19, 3, 1, 1229),
   (19, 3, 2, 899), (19, 4, 0, 1253), (19, 4, 1, 1253), (19, 4, 2, 1253), (19, 4, 3, 973),
   (19, 5, 0, 1243), (19, 5, 1, 1243), (19, 5, 2, 1243), (19, 5, 3, 1243), (19, 5, 4, 997),
   (19, 6, 0, 1205), (19, 6, 1, 1205), (19, 6, 2, 1205), (19, 6, 3, 1205), (19, 6, 4, 1205),
   (19, 6, 5, 987), (19, 7, 0, 1145), (19, 7, 1, 1145), (19, 7, 2, 1145), (19, 7, 3, 1145),
   (19, 7, 4, 1145), (19, 7, 5, 1145), (19, 7, 6, 949), (19, 8, 0, 1069), (19, 8, 1, 1069),
   (19, 8, 2, 1069), (19, 8, 3, 1069), (19, 8, 4, 1069), (19, 8, 5, 1069), (19, 8, 6, 1069),
   (19, 8, 7, 889), (19, 9, 0, 979), (19, 9, 1, 979), (19, 9, 2, 979), (19, 9, 3, 979),
   (19, 9, 4, 979), (19, 9, 5, 979), (19, 9, 6, 979), (19, 9, 7, 979), (19, 9, 8, 813),
   (19, 10, 0, 878), (19, 10, 1, 878), (19, 10, 2, 878), (19, 10, 3, 878), (19, 10, 4, 878),
   (19, 10, 5, 878), (19, 10, 6, 878), (19, 10, 7, 878), (19, 10, 8, 878), (19, 10, 9, 723),
   (19, 11, 0, 768), (19, 11, 1, 768), (19, 11, 2, 768), (19, 11, 3, 768), (19, 11, 4, 768),
   (19, 11, 5, 768), (19, 11, 6, 768), (19, 11, 7, 768), (19, 11, 8, 768), (19, 11, 9, 768),
   (19, 11, 10, 622), (19, 12, 0, 653), (19, 12, 1, 653), (19, 12, 2, 653), (19, 12, 3, 653),
   (19, 12, 4, 653), (19, 12, 5, 653), (19, 12, 6, 653), (19, 12, 7, 653), (19, 12, 8, 653),
   (19, 12, 9, 653), (19, 12, 10, 653), (19, 12, 11, 512), (19, 13, 0, 533), (19, 13, 1, 533),
   (19, 13, 2, 533), (19, 13, 3, 533), (19, 13, 4, 533), (19, 13, 5, 533), (19, 13, 6, 533),
   (19, 13, 7, 533), (19, 13, 8, 533), (19, 13, 9, 533), (19, 13, 10, 533), (19, 13, 11, 533),
   (19, 13, 12, 397), (19, 14, 0, 413), (19, 14, 1, 413), (19, 14, 2, 413), (19, 14, 3, 413),
   (19, 14, 4, 413), (19, 14, 5, 413), (19, 14, 6, 413), (19, 14, 7, 413), (19, 14, 8, 413),
   (19, 14, 9, 413), (19, 14, 10, 413), (19, 14, 11, 413), (19, 14, 12, 413), (19, 14, 13, 277),
   (19, 15, 0, 294), (19, 15, 1, 294), (19, 15, 2, 294), (19, 15, 3, 294), (19, 15, 4, 294),
   (19, 15, 5, 294), (19, 15, 6, 294), (19, 15, 7, 294), (19, 15, 8, 294), (19, 15, 9, 294),
   (19, 15, 10, 294), (19, 15, 11, 294), (19, 15, 12, 294), (19, 15, 13, 294), (19, 15, 14, 157),
   (19, 16, 0, 183), (19, 16, 1, 183), (19, 16, 2, 183), (19, 16, 3, 183), (19, 16, 4, 183),
   (19, 16, 5, 183), (19, 16, 6, 183), (19, 16, 7, 183), (19, 16, 8, 183), (19, 16, 9, 183),
   (19, 16, 10, 183), (19, 16, 11, 183), (19, 16, 12, 183), (19, 16, 13, 183), (19, 16, 14, 134),
   (19, 16, 15, 38), (19, 17, 0, 69), (19, 17, 1, 68), (19, 17, 2, 67), (19, 17, 3, 66),
   (19, 17, 4, 64), (19, 17, 5, 62), (19, 17, 6, 60), (19, 17, 7, 57), (19, 17, 8, 54),
   (19, 17, 9, 50), (19, 17, 10, 46), (19, 17, 11, 40), (19, 17, 12, 32), (19, 17, 13, 21),
   (19, 17, 14, 5)]

theorem tableRppW_19_19_2_pass :
    ∀ e ∈ tableRppW_19_19_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((19 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 19..19`, `M = 2048`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (19, (37 : ℚ) / 16, tableRppW_19_37_16),
  (19, (19 : ℚ) / 8, tableRppW_19_19_8),
  (19, (43 : ℚ) / 16, tableRppW_19_43_16),
  (19, (23 : ℚ) / 8, tableRppW_19_23_8),
  (19, (49 : ℚ) / 16, tableRppW_19_49_16),
  (19, (51 : ℚ) / 16, tableRppW_19_51_16),
  (19, (53 : ℚ) / 16, tableRppW_19_53_16),
  (19, (27 : ℚ) / 8, tableRppW_19_27_8),
  (19, (55 : ℚ) / 16, tableRppW_19_55_16),
  (19, (7 : ℚ) / 2, tableRppW_19_7_2),
  (19, (29 : ℚ) / 8, tableRppW_19_29_8),
  (19, (31 : ℚ) / 8, tableRppW_19_31_8),
  (19, (35 : ℚ) / 8, tableRppW_19_35_8),
  (19, (77 : ℚ) / 16, tableRppW_19_77_16),
  (19, (5 : ℚ), tableRppW_19_5_1),
  (19, (11 : ℚ) / 2, tableRppW_19_11_2),
  (19, (19 : ℚ) / 2, tableRppW_19_19_2)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 256 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_19_37_16_pass e he
  · exact tableRppW_19_19_8_pass e he
  · exact tableRppW_19_43_16_pass e he
  · exact tableRppW_19_23_8_pass e he
  · exact tableRppW_19_49_16_pass e he
  · exact tableRppW_19_51_16_pass e he
  · exact tableRppW_19_53_16_pass e he
  · exact tableRppW_19_27_8_pass e he
  · exact tableRppW_19_55_16_pass e he
  · exact tableRppW_19_7_2_pass e he
  · exact tableRppW_19_29_8_pass e he
  · exact tableRppW_19_31_8_pass e he
  · exact tableRppW_19_35_8_pass e he
  · exact tableRppW_19_77_16_pass e he
  · exact tableRppW_19_5_1_pass e he
  · exact tableRppW_19_11_2_pass e he
  · exact tableRppW_19_19_2_pass e he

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

end LonelyRunner.BudgetTablesW19
