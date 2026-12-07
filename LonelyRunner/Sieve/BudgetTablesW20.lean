module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 20..20`, `Q = 128`, `ρmin = 2`, `M = 512`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 128 2 n j s a 512 W_hi` shifts across `n = 20..20` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQ` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW20

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 20`) -/

def certRowsW_20_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 671), (20, 4, 1, 671), (20, 4, 2, 671)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c0_pass :
    ∀ e ∈ certRowsW_20_45_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 683), (20, 5, 1, 683), (20, 5, 2, 683), (20, 5, 3, 683), (20, 5, 4, 543)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c1_pass :
    ∀ e ∈ certRowsW_20_45_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 678), (20, 6, 1, 678), (20, 6, 2, 678), (20, 6, 3, 678), (20, 6, 4, 678),
   (20, 6, 5, 555)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c2_pass :
    ∀ e ∈ certRowsW_20_45_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 659), (20, 7, 1, 659), (20, 7, 2, 659), (20, 7, 3, 659), (20, 7, 4, 659),
   (20, 7, 5, 659), (20, 7, 6, 550)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c3_pass :
    ∀ e ∈ certRowsW_20_45_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 629), (20, 8, 1, 629), (20, 8, 2, 629), (20, 8, 3, 629), (20, 8, 4, 629),
   (20, 8, 5, 629), (20, 8, 6, 629), (20, 8, 7, 531)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c4_pass :
    ∀ e ∈ certRowsW_20_45_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 589), (20, 9, 1, 589), (20, 9, 2, 589), (20, 9, 3, 589), (20, 9, 4, 589),
   (20, 9, 5, 589), (20, 9, 6, 589), (20, 9, 7, 589), (20, 9, 8, 501)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c5_pass :
    ∀ e ∈ certRowsW_20_45_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 542), (20, 10, 1, 542), (20, 10, 2, 542), (20, 10, 3, 542), (20, 10, 4, 542),
   (20, 10, 5, 542), (20, 10, 6, 542), (20, 10, 7, 542), (20, 10, 8, 542), (20, 10, 9, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c6_pass :
    ∀ e ∈ certRowsW_20_45_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 489), (20, 11, 1, 489), (20, 11, 2, 489), (20, 11, 3, 489), (20, 11, 4, 489),
   (20, 11, 5, 489), (20, 11, 6, 489), (20, 11, 7, 489), (20, 11, 8, 489), (20, 11, 9, 489),
   (20, 11, 10, 414)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c7_pass :
    ∀ e ∈ certRowsW_20_45_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 431), (20, 12, 1, 431), (20, 12, 2, 431), (20, 12, 3, 431), (20, 12, 4, 431),
   (20, 12, 5, 431), (20, 12, 6, 431), (20, 12, 7, 431), (20, 12, 8, 431), (20, 12, 9, 431),
   (20, 12, 10, 431), (20, 12, 11, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c8_pass :
    ∀ e ∈ certRowsW_20_45_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 369), (20, 13, 1, 369), (20, 13, 2, 369), (20, 13, 3, 369), (20, 13, 4, 369),
   (20, 13, 5, 369), (20, 13, 6, 369), (20, 13, 7, 369), (20, 13, 8, 369), (20, 13, 9, 369),
   (20, 13, 10, 369), (20, 13, 11, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c9_pass :
    ∀ e ∈ certRowsW_20_45_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 303)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c10_pass :
    ∀ e ∈ certRowsW_20_45_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c10 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 305), (20, 14, 1, 305), (20, 14, 2, 305), (20, 14, 3, 305), (20, 14, 4, 305),
   (20, 14, 5, 305), (20, 14, 6, 305), (20, 14, 7, 305), (20, 14, 8, 305), (20, 14, 9, 305),
   (20, 14, 10, 305), (20, 14, 11, 305)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c11_pass :
    ∀ e ∈ certRowsW_20_45_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c11 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 305), (20, 14, 13, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c12_pass :
    ∀ e ∈ certRowsW_20_45_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c12 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 239), (20, 15, 1, 239), (20, 15, 2, 239), (20, 15, 3, 239), (20, 15, 4, 239),
   (20, 15, 5, 239), (20, 15, 6, 239), (20, 15, 7, 239), (20, 15, 8, 239), (20, 15, 9, 239),
   (20, 15, 10, 239), (20, 15, 11, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c13_pass :
    ∀ e ∈ certRowsW_20_45_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c13 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 239), (20, 15, 13, 239), (20, 15, 14, 177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c14_pass :
    ∀ e ∈ certRowsW_20_45_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c14 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 174), (20, 16, 1, 174), (20, 16, 2, 174), (20, 16, 3, 174), (20, 16, 4, 174),
   (20, 16, 5, 174), (20, 16, 6, 174), (20, 16, 7, 174), (20, 16, 8, 174), (20, 16, 9, 174),
   (20, 16, 10, 174), (20, 16, 11, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c15_pass :
    ∀ e ∈ certRowsW_20_45_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c15 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 174), (20, 16, 13, 174), (20, 16, 14, 174), (20, 16, 15, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c16_pass :
    ∀ e ∈ certRowsW_20_45_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c16 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 111), (20, 17, 1, 111), (20, 17, 2, 111), (20, 17, 3, 111), (20, 17, 4, 111),
   (20, 17, 5, 111), (20, 17, 6, 111), (20, 17, 7, 111), (20, 17, 8, 111), (20, 17, 9, 111),
   (20, 17, 10, 111), (20, 17, 11, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c17_pass :
    ∀ e ∈ certRowsW_20_45_16_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c17 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 111), (20, 17, 13, 111), (20, 17, 14, 111), (20, 17, 15, 89), (20, 17, 16, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c18_pass :
    ∀ e ∈ certRowsW_20_45_16_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c18 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 34), (20, 18, 13, 30), (20, 18, 14, 25), (20, 18, 15, 18), (20, 18, 16, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c19_pass :
    ∀ e ∈ certRowsW_20_45_16_c19, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c19 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 668), (20, 4, 1, 668), (20, 4, 2, 668)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c0_pass :
    ∀ e ∈ certRowsW_20_49_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 679), (20, 5, 1, 679), (20, 5, 2, 679), (20, 5, 3, 679), (20, 5, 4, 540)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c1_pass :
    ∀ e ∈ certRowsW_20_49_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 673), (20, 6, 1, 673), (20, 6, 2, 673), (20, 6, 3, 673), (20, 6, 4, 673),
   (20, 6, 5, 551)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c2_pass :
    ∀ e ∈ certRowsW_20_49_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 655), (20, 7, 1, 655), (20, 7, 2, 655), (20, 7, 3, 655), (20, 7, 4, 655),
   (20, 7, 5, 655), (20, 7, 6, 545)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c3_pass :
    ∀ e ∈ certRowsW_20_49_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 624), (20, 8, 1, 624), (20, 8, 2, 624), (20, 8, 3, 624), (20, 8, 4, 624),
   (20, 8, 5, 624), (20, 8, 6, 624), (20, 8, 7, 527)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c4_pass :
    ∀ e ∈ certRowsW_20_49_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 585), (20, 9, 1, 585), (20, 9, 2, 585), (20, 9, 3, 585), (20, 9, 4, 585),
   (20, 9, 5, 585), (20, 9, 6, 585), (20, 9, 7, 585), (20, 9, 8, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c5_pass :
    ∀ e ∈ certRowsW_20_49_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 538), (20, 10, 1, 538), (20, 10, 2, 538), (20, 10, 3, 538), (20, 10, 4, 538),
   (20, 10, 5, 538), (20, 10, 6, 538), (20, 10, 7, 538), (20, 10, 8, 538), (20, 10, 9, 457)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c6_pass :
    ∀ e ∈ certRowsW_20_49_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 485), (20, 11, 1, 485), (20, 11, 2, 485), (20, 11, 3, 485), (20, 11, 4, 485),
   (20, 11, 5, 485), (20, 11, 6, 485), (20, 11, 7, 485), (20, 11, 8, 485), (20, 11, 9, 485),
   (20, 11, 10, 410)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c7_pass :
    ∀ e ∈ certRowsW_20_49_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 427), (20, 12, 1, 427), (20, 12, 2, 427), (20, 12, 3, 427), (20, 12, 4, 427),
   (20, 12, 5, 427), (20, 12, 6, 427), (20, 12, 7, 427), (20, 12, 8, 427), (20, 12, 9, 427),
   (20, 12, 10, 427), (20, 12, 11, 357)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c8_pass :
    ∀ e ∈ certRowsW_20_49_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 366), (20, 13, 1, 366), (20, 13, 2, 366), (20, 13, 3, 366), (20, 13, 4, 366),
   (20, 13, 5, 366), (20, 13, 6, 366), (20, 13, 7, 366), (20, 13, 8, 366), (20, 13, 9, 366),
   (20, 13, 10, 366), (20, 13, 11, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c9_pass :
    ∀ e ∈ certRowsW_20_49_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c10_pass :
    ∀ e ∈ certRowsW_20_49_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c10 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 302), (20, 14, 1, 302), (20, 14, 2, 302), (20, 14, 3, 302), (20, 14, 4, 302),
   (20, 14, 5, 302), (20, 14, 6, 302), (20, 14, 7, 302), (20, 14, 8, 302), (20, 14, 9, 302),
   (20, 14, 10, 302), (20, 14, 11, 302)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c11_pass :
    ∀ e ∈ certRowsW_20_49_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c11 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 302), (20, 14, 13, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c12_pass :
    ∀ e ∈ certRowsW_20_49_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c12 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 236), (20, 15, 1, 236), (20, 15, 2, 236), (20, 15, 3, 236), (20, 15, 4, 236),
   (20, 15, 5, 236), (20, 15, 6, 236), (20, 15, 7, 236), (20, 15, 8, 236), (20, 15, 9, 236),
   (20, 15, 10, 236), (20, 15, 11, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c13_pass :
    ∀ e ∈ certRowsW_20_49_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c13 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 236), (20, 15, 13, 236), (20, 15, 14, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c14_pass :
    ∀ e ∈ certRowsW_20_49_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c14 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 171), (20, 16, 1, 171), (20, 16, 2, 171), (20, 16, 3, 171), (20, 16, 4, 171),
   (20, 16, 5, 171), (20, 16, 6, 171), (20, 16, 7, 171), (20, 16, 8, 171), (20, 16, 9, 171),
   (20, 16, 10, 171), (20, 16, 11, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c15_pass :
    ∀ e ∈ certRowsW_20_49_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c15 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 171), (20, 16, 13, 171), (20, 16, 14, 171), (20, 16, 15, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c16_pass :
    ∀ e ∈ certRowsW_20_49_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c16 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 109), (20, 17, 1, 109), (20, 17, 2, 109), (20, 17, 3, 109), (20, 17, 4, 109),
   (20, 17, 5, 109), (20, 17, 6, 109), (20, 17, 7, 109), (20, 17, 8, 109), (20, 17, 9, 109),
   (20, 17, 10, 109), (20, 17, 11, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c17_pass :
    ∀ e ∈ certRowsW_20_49_16_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c17 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 109), (20, 17, 13, 109), (20, 17, 14, 109), (20, 17, 15, 87), (20, 17, 16, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c18_pass :
    ∀ e ∈ certRowsW_20_49_16_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c18 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 11, 35), (20, 18, 12, 32), (20, 18, 13, 29), (20, 18, 14, 24), (20, 18, 15, 17),
   (20, 18, 16, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c19_pass :
    ∀ e ∈ certRowsW_20_49_16_c19, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c19 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 666), (20, 4, 1, 666), (20, 4, 2, 666)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c0_pass :
    ∀ e ∈ certRowsW_20_7_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 671), (20, 5, 1, 671), (20, 5, 2, 671), (20, 5, 3, 671), (20, 5, 4, 538)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c1_pass :
    ∀ e ∈ certRowsW_20_7_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 666), (20, 6, 1, 666), (20, 6, 2, 666), (20, 6, 3, 666), (20, 6, 4, 666),
   (20, 6, 5, 543)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c2_pass :
    ∀ e ∈ certRowsW_20_7_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 647), (20, 7, 1, 647), (20, 7, 2, 647), (20, 7, 3, 647), (20, 7, 4, 647),
   (20, 7, 5, 647), (20, 7, 6, 538)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c3_pass :
    ∀ e ∈ certRowsW_20_7_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 617), (20, 8, 1, 617), (20, 8, 2, 617), (20, 8, 3, 617), (20, 8, 4, 617),
   (20, 8, 5, 617), (20, 8, 6, 617), (20, 8, 7, 519)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c4_pass :
    ∀ e ∈ certRowsW_20_7_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 578), (20, 9, 1, 578), (20, 9, 2, 578), (20, 9, 3, 578), (20, 9, 4, 578),
   (20, 9, 5, 578), (20, 9, 6, 578), (20, 9, 7, 578), (20, 9, 8, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c5_pass :
    ∀ e ∈ certRowsW_20_7_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 532), (20, 10, 1, 532), (20, 10, 2, 532), (20, 10, 3, 532), (20, 10, 4, 532),
   (20, 10, 5, 532), (20, 10, 6, 532), (20, 10, 7, 532), (20, 10, 8, 532), (20, 10, 9, 450)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c6_pass :
    ∀ e ∈ certRowsW_20_7_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 479), (20, 11, 1, 479), (20, 11, 2, 479), (20, 11, 3, 479), (20, 11, 4, 479),
   (20, 11, 5, 479), (20, 11, 6, 479), (20, 11, 7, 479), (20, 11, 8, 479), (20, 11, 9, 479),
   (20, 11, 10, 404)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c7_pass :
    ∀ e ∈ certRowsW_20_7_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 421), (20, 12, 1, 421), (20, 12, 2, 421), (20, 12, 3, 421), (20, 12, 4, 421),
   (20, 12, 5, 421), (20, 12, 6, 421), (20, 12, 7, 421), (20, 12, 8, 421), (20, 12, 9, 421),
   (20, 12, 10, 421), (20, 12, 11, 351)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c8_pass :
    ∀ e ∈ certRowsW_20_7_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 360), (20, 13, 1, 360), (20, 13, 2, 360), (20, 13, 3, 360), (20, 13, 4, 360),
   (20, 13, 5, 360), (20, 13, 6, 360), (20, 13, 7, 360), (20, 13, 8, 360), (20, 13, 9, 360),
   (20, 13, 10, 360), (20, 13, 11, 360)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c9_pass :
    ∀ e ∈ certRowsW_20_7_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 293)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c10_pass :
    ∀ e ∈ certRowsW_20_7_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 297), (20, 14, 1, 297), (20, 14, 2, 297), (20, 14, 3, 297), (20, 14, 4, 297),
   (20, 14, 5, 297), (20, 14, 6, 297), (20, 14, 7, 297), (20, 14, 8, 297), (20, 14, 9, 297),
   (20, 14, 10, 297), (20, 14, 11, 297)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c11_pass :
    ∀ e ∈ certRowsW_20_7_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 297), (20, 14, 13, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c12_pass :
    ∀ e ∈ certRowsW_20_7_2_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 232), (20, 15, 1, 232), (20, 15, 2, 232), (20, 15, 3, 232), (20, 15, 4, 232),
   (20, 15, 5, 232), (20, 15, 6, 232), (20, 15, 7, 232), (20, 15, 8, 232), (20, 15, 9, 232),
   (20, 15, 10, 232), (20, 15, 11, 232)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c13_pass :
    ∀ e ∈ certRowsW_20_7_2_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 232), (20, 15, 13, 232), (20, 15, 14, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c14_pass :
    ∀ e ∈ certRowsW_20_7_2_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 168), (20, 16, 1, 168), (20, 16, 2, 168), (20, 16, 3, 168), (20, 16, 4, 168),
   (20, 16, 5, 168), (20, 16, 6, 168), (20, 16, 7, 168), (20, 16, 8, 168), (20, 16, 9, 168),
   (20, 16, 10, 168), (20, 16, 11, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c15_pass :
    ∀ e ∈ certRowsW_20_7_2_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 168), (20, 16, 13, 168), (20, 16, 14, 168), (20, 16, 15, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c16_pass :
    ∀ e ∈ certRowsW_20_7_2_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 106), (20, 17, 1, 106), (20, 17, 2, 106), (20, 17, 3, 106), (20, 17, 4, 106),
   (20, 17, 5, 106), (20, 17, 6, 106), (20, 17, 7, 106), (20, 17, 8, 106), (20, 17, 9, 106),
   (20, 17, 10, 106), (20, 17, 11, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c17_pass :
    ∀ e ∈ certRowsW_20_7_2_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 106), (20, 17, 13, 106), (20, 17, 14, 106), (20, 17, 15, 84), (20, 17, 16, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c18_pass :
    ∀ e ∈ certRowsW_20_7_2_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 10, 35), (20, 18, 11, 33), (20, 18, 12, 30), (20, 18, 13, 27), (20, 18, 14, 22),
   (20, 18, 15, 14), (20, 18, 16, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c19_pass :
    ∀ e ∈ certRowsW_20_7_2_c19, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c19 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_61_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 668), (20, 5, 1, 668), (20, 5, 2, 668), (20, 5, 3, 668)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c0_pass :
    ∀ e ∈ certRowsW_20_61_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c0 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 661), (20, 6, 1, 661), (20, 6, 2, 661), (20, 6, 3, 661), (20, 6, 4, 661),
   (20, 6, 5, 540)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c1_pass :
    ∀ e ∈ certRowsW_20_61_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c1 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 643), (20, 7, 1, 643), (20, 7, 2, 643), (20, 7, 3, 643), (20, 7, 4, 643),
   (20, 7, 5, 643), (20, 7, 6, 533)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c2_pass :
    ∀ e ∈ certRowsW_20_61_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c2 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 613), (20, 8, 1, 613), (20, 8, 2, 613), (20, 8, 3, 613), (20, 8, 4, 613),
   (20, 8, 5, 613), (20, 8, 6, 613), (20, 8, 7, 515)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c3_pass :
    ∀ e ∈ certRowsW_20_61_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c3 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 574), (20, 9, 1, 574), (20, 9, 2, 574), (20, 9, 3, 574), (20, 9, 4, 574),
   (20, 9, 5, 574), (20, 9, 6, 574), (20, 9, 7, 574), (20, 9, 8, 485)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c4_pass :
    ∀ e ∈ certRowsW_20_61_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c4 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 527), (20, 10, 1, 527), (20, 10, 2, 527), (20, 10, 3, 527), (20, 10, 4, 527),
   (20, 10, 5, 527), (20, 10, 6, 527), (20, 10, 7, 527), (20, 10, 8, 527), (20, 10, 9, 446)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c5_pass :
    ∀ e ∈ certRowsW_20_61_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c5 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 475), (20, 11, 1, 475), (20, 11, 2, 475), (20, 11, 3, 475), (20, 11, 4, 475),
   (20, 11, 5, 475), (20, 11, 6, 475), (20, 11, 7, 475), (20, 11, 8, 475), (20, 11, 9, 475),
   (20, 11, 10, 399)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c6_pass :
    ∀ e ∈ certRowsW_20_61_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c6 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 418), (20, 12, 1, 418), (20, 12, 2, 418), (20, 12, 3, 418), (20, 12, 4, 418),
   (20, 12, 5, 418), (20, 12, 6, 418), (20, 12, 7, 418), (20, 12, 8, 418), (20, 12, 9, 418),
   (20, 12, 10, 418), (20, 12, 11, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c7_pass :
    ∀ e ∈ certRowsW_20_61_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c7 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 357), (20, 13, 1, 357), (20, 13, 2, 357), (20, 13, 3, 357), (20, 13, 4, 357),
   (20, 13, 5, 357), (20, 13, 6, 357), (20, 13, 7, 357), (20, 13, 8, 357), (20, 13, 9, 357),
   (20, 13, 10, 357), (20, 13, 11, 357)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c8_pass :
    ∀ e ∈ certRowsW_20_61_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c8 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c9_pass :
    ∀ e ∈ certRowsW_20_61_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c9 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 294), (20, 14, 1, 294), (20, 14, 2, 294), (20, 14, 3, 294), (20, 14, 4, 294),
   (20, 14, 5, 294), (20, 14, 6, 294), (20, 14, 7, 294), (20, 14, 8, 294), (20, 14, 9, 294),
   (20, 14, 10, 294), (20, 14, 11, 294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c10_pass :
    ∀ e ∈ certRowsW_20_61_16_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c10 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 294), (20, 14, 13, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c11_pass :
    ∀ e ∈ certRowsW_20_61_16_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c11 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 229), (20, 15, 1, 229), (20, 15, 2, 229), (20, 15, 3, 229), (20, 15, 4, 229),
   (20, 15, 5, 229), (20, 15, 6, 229), (20, 15, 7, 229), (20, 15, 8, 229), (20, 15, 9, 229),
   (20, 15, 10, 229), (20, 15, 11, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c12_pass :
    ∀ e ∈ certRowsW_20_61_16_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c12 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 229), (20, 15, 13, 229), (20, 15, 14, 166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c13_pass :
    ∀ e ∈ certRowsW_20_61_16_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c13 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 165), (20, 16, 1, 165), (20, 16, 2, 165), (20, 16, 3, 165), (20, 16, 4, 165),
   (20, 16, 5, 165), (20, 16, 6, 165), (20, 16, 7, 165), (20, 16, 8, 165), (20, 16, 9, 165),
   (20, 16, 10, 165), (20, 16, 11, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c14_pass :
    ∀ e ∈ certRowsW_20_61_16_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c14 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 165), (20, 16, 13, 165), (20, 16, 14, 165), (20, 16, 15, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c15_pass :
    ∀ e ∈ certRowsW_20_61_16_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c15 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 105), (20, 17, 1, 105), (20, 17, 2, 105), (20, 17, 3, 105), (20, 17, 4, 105),
   (20, 17, 5, 105), (20, 17, 6, 105), (20, 17, 7, 105), (20, 17, 8, 105), (20, 17, 9, 105),
   (20, 17, 10, 105), (20, 17, 11, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c16_pass :
    ∀ e ∈ certRowsW_20_61_16_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c16 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 105), (20, 17, 13, 105), (20, 17, 14, 105), (20, 17, 15, 82), (20, 17, 16, 37)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c17_pass :
    ∀ e ∈ certRowsW_20_61_16_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c17 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 10, 34), (20, 18, 11, 32), (20, 18, 12, 29), (20, 18, 13, 25), (20, 18, 14, 20),
   (20, 18, 15, 13), (20, 18, 16, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c18_pass :
    ∀ e ∈ certRowsW_20_61_16_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c18 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 659), (20, 6, 1, 659), (20, 6, 2, 659), (20, 6, 3, 659), (20, 6, 4, 659)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c0_pass :
    ∀ e ∈ certRowsW_20_4_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 640), (20, 7, 1, 640), (20, 7, 2, 640), (20, 7, 3, 640), (20, 7, 4, 640),
   (20, 7, 5, 640), (20, 7, 6, 531)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c1_pass :
    ∀ e ∈ certRowsW_20_4_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c1 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 610), (20, 8, 1, 610), (20, 8, 2, 610), (20, 8, 3, 610), (20, 8, 4, 610),
   (20, 8, 5, 610), (20, 8, 6, 610), (20, 8, 7, 512)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c2_pass :
    ∀ e ∈ certRowsW_20_4_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c2 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 571), (20, 9, 1, 571), (20, 9, 2, 571), (20, 9, 3, 571), (20, 9, 4, 571),
   (20, 9, 5, 571), (20, 9, 6, 571), (20, 9, 7, 571), (20, 9, 8, 482)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c3_pass :
    ∀ e ∈ certRowsW_20_4_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c3 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 525), (20, 10, 1, 525), (20, 10, 2, 525), (20, 10, 3, 525), (20, 10, 4, 525),
   (20, 10, 5, 525), (20, 10, 6, 525), (20, 10, 7, 525), (20, 10, 8, 525), (20, 10, 9, 443)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c4_pass :
    ∀ e ∈ certRowsW_20_4_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c4 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 473), (20, 11, 1, 473), (20, 11, 2, 473), (20, 11, 3, 473), (20, 11, 4, 473),
   (20, 11, 5, 473), (20, 11, 6, 473), (20, 11, 7, 473), (20, 11, 8, 473), (20, 11, 9, 473),
   (20, 11, 10, 397)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c5_pass :
    ∀ e ∈ certRowsW_20_4_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c5 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 415), (20, 12, 1, 415), (20, 12, 2, 415), (20, 12, 3, 415), (20, 12, 4, 415),
   (20, 12, 5, 415), (20, 12, 6, 415), (20, 12, 7, 415), (20, 12, 8, 415), (20, 12, 9, 415),
   (20, 12, 10, 415), (20, 12, 11, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c6_pass :
    ∀ e ∈ certRowsW_20_4_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c6 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 355), (20, 13, 1, 355), (20, 13, 2, 355), (20, 13, 3, 355), (20, 13, 4, 355),
   (20, 13, 5, 355), (20, 13, 6, 355), (20, 13, 7, 355), (20, 13, 8, 355), (20, 13, 9, 355),
   (20, 13, 10, 355), (20, 13, 11, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c7_pass :
    ∀ e ∈ certRowsW_20_4_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c7 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 287)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c8_pass :
    ∀ e ∈ certRowsW_20_4_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c8 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 292), (20, 14, 1, 292), (20, 14, 2, 292), (20, 14, 3, 292), (20, 14, 4, 292),
   (20, 14, 5, 292), (20, 14, 6, 292), (20, 14, 7, 292), (20, 14, 8, 292), (20, 14, 9, 292),
   (20, 14, 10, 292), (20, 14, 11, 292)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c9_pass :
    ∀ e ∈ certRowsW_20_4_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c9 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 292), (20, 14, 13, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c10_pass :
    ∀ e ∈ certRowsW_20_4_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c10 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 228), (20, 15, 1, 228), (20, 15, 2, 228), (20, 15, 3, 228), (20, 15, 4, 228),
   (20, 15, 5, 228), (20, 15, 6, 228), (20, 15, 7, 228), (20, 15, 8, 228), (20, 15, 9, 228),
   (20, 15, 10, 228), (20, 15, 11, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c11_pass :
    ∀ e ∈ certRowsW_20_4_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c11 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 228), (20, 15, 13, 228), (20, 15, 14, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c12_pass :
    ∀ e ∈ certRowsW_20_4_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c12 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 164), (20, 16, 1, 164), (20, 16, 2, 164), (20, 16, 3, 164), (20, 16, 4, 164),
   (20, 16, 5, 164), (20, 16, 6, 164), (20, 16, 7, 164), (20, 16, 8, 164), (20, 16, 9, 164),
   (20, 16, 10, 164), (20, 16, 11, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c13_pass :
    ∀ e ∈ certRowsW_20_4_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c13 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 164), (20, 16, 13, 164), (20, 16, 14, 164), (20, 16, 15, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c14_pass :
    ∀ e ∈ certRowsW_20_4_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c14 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 104), (20, 17, 1, 104), (20, 17, 2, 104), (20, 17, 3, 104), (20, 17, 4, 104),
   (20, 17, 5, 104), (20, 17, 6, 104), (20, 17, 7, 104), (20, 17, 8, 104), (20, 17, 9, 104),
   (20, 17, 10, 104), (20, 17, 11, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c15_pass :
    ∀ e ∈ certRowsW_20_4_1_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c15 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 104), (20, 17, 13, 104), (20, 17, 14, 104), (20, 17, 15, 81), (20, 17, 16, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c16_pass :
    ∀ e ∈ certRowsW_20_4_1_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c16 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 9, 35), (20, 18, 11, 31), (20, 18, 15, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c17_pass :
    ∀ e ∈ certRowsW_20_4_1_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c17 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_33_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 666), (20, 5, 1, 666), (20, 5, 2, 666), (20, 5, 3, 666)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c0_pass :
    ∀ e ∈ certRowsW_20_33_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 657), (20, 6, 1, 657), (20, 6, 2, 657), (20, 6, 3, 657), (20, 6, 4, 657),
   (20, 6, 5, 538)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c1_pass :
    ∀ e ∈ certRowsW_20_33_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 638), (20, 7, 1, 638), (20, 7, 2, 638), (20, 7, 3, 638), (20, 7, 4, 638),
   (20, 7, 5, 638), (20, 7, 6, 529)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c2_pass :
    ∀ e ∈ certRowsW_20_33_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 608), (20, 8, 1, 608), (20, 8, 2, 608), (20, 8, 3, 608), (20, 8, 4, 608),
   (20, 8, 5, 608), (20, 8, 6, 608), (20, 8, 7, 510)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c3_pass :
    ∀ e ∈ certRowsW_20_33_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 569), (20, 9, 1, 569), (20, 9, 2, 569), (20, 9, 3, 569), (20, 9, 4, 569),
   (20, 9, 5, 569), (20, 9, 6, 569), (20, 9, 7, 569), (20, 9, 8, 480)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c4_pass :
    ∀ e ∈ certRowsW_20_33_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 523), (20, 10, 1, 523), (20, 10, 2, 523), (20, 10, 3, 523), (20, 10, 4, 523),
   (20, 10, 5, 523), (20, 10, 6, 523), (20, 10, 7, 523), (20, 10, 8, 523), (20, 10, 9, 441)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c5_pass :
    ∀ e ∈ certRowsW_20_33_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 471), (20, 11, 1, 471), (20, 11, 2, 471), (20, 11, 3, 471), (20, 11, 4, 471),
   (20, 11, 5, 471), (20, 11, 6, 471), (20, 11, 7, 471), (20, 11, 8, 471), (20, 11, 9, 471),
   (20, 11, 10, 395)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c6_pass :
    ∀ e ∈ certRowsW_20_33_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 414), (20, 12, 1, 414), (20, 12, 2, 414), (20, 12, 3, 414), (20, 12, 4, 414),
   (20, 12, 5, 414), (20, 12, 6, 414), (20, 12, 7, 414), (20, 12, 8, 414), (20, 12, 9, 414),
   (20, 12, 10, 414), (20, 12, 11, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c7_pass :
    ∀ e ∈ certRowsW_20_33_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 354), (20, 13, 1, 354), (20, 13, 2, 354), (20, 13, 3, 354), (20, 13, 4, 354),
   (20, 13, 5, 354), (20, 13, 6, 354), (20, 13, 7, 354), (20, 13, 8, 354), (20, 13, 9, 354),
   (20, 13, 10, 354), (20, 13, 11, 354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c8_pass :
    ∀ e ∈ certRowsW_20_33_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 286)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c9_pass :
    ∀ e ∈ certRowsW_20_33_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c9 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 291), (20, 14, 1, 291), (20, 14, 2, 291), (20, 14, 3, 291), (20, 14, 4, 291),
   (20, 14, 5, 291), (20, 14, 6, 291), (20, 14, 7, 291), (20, 14, 8, 291), (20, 14, 9, 291),
   (20, 14, 10, 291), (20, 14, 11, 291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c10_pass :
    ∀ e ∈ certRowsW_20_33_8_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c10 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 291), (20, 14, 13, 226)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c11_pass :
    ∀ e ∈ certRowsW_20_33_8_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c11 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 227), (20, 15, 1, 227), (20, 15, 2, 227), (20, 15, 3, 227), (20, 15, 4, 227),
   (20, 15, 5, 227), (20, 15, 6, 227), (20, 15, 7, 227), (20, 15, 8, 227), (20, 15, 9, 227),
   (20, 15, 10, 227), (20, 15, 11, 227)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c12_pass :
    ∀ e ∈ certRowsW_20_33_8_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c12 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 227), (20, 15, 13, 227), (20, 15, 14, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c13_pass :
    ∀ e ∈ certRowsW_20_33_8_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c13 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 163), (20, 16, 1, 163), (20, 16, 2, 163), (20, 16, 3, 163), (20, 16, 4, 163),
   (20, 16, 5, 163), (20, 16, 6, 163), (20, 16, 7, 163), (20, 16, 8, 163), (20, 16, 9, 163),
   (20, 16, 10, 163), (20, 16, 11, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c14_pass :
    ∀ e ∈ certRowsW_20_33_8_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c14 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 163), (20, 16, 13, 163), (20, 16, 14, 163), (20, 16, 15, 99)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c15_pass :
    ∀ e ∈ certRowsW_20_33_8_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c15 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 103), (20, 17, 1, 103), (20, 17, 2, 103), (20, 17, 3, 103), (20, 17, 4, 103),
   (20, 17, 5, 103), (20, 17, 6, 103), (20, 17, 7, 103), (20, 17, 8, 103), (20, 17, 9, 103),
   (20, 17, 10, 103), (20, 17, 11, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c16_pass :
    ∀ e ∈ certRowsW_20_33_8_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c16 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 103), (20, 17, 13, 103), (20, 17, 14, 103), (20, 17, 15, 80), (20, 17, 16, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c17_pass :
    ∀ e ∈ certRowsW_20_33_8_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c17 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 6, 35), (20, 18, 7, 35), (20, 18, 8, 35), (20, 18, 9, 34), (20, 18, 10, 33),
   (20, 18, 11, 30), (20, 18, 12, 28), (20, 18, 13, 24), (20, 18, 14, 19), (20, 18, 15, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_33_8_c18_pass :
    ∀ e ∈ certRowsW_20_33_8_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c18 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 624), (20, 7, 1, 624), (20, 7, 2, 624), (20, 7, 3, 624), (20, 7, 4, 624),
   (20, 7, 5, 624)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c0_pass :
    ∀ e ∈ certRowsW_20_11_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 593), (20, 8, 1, 593), (20, 8, 2, 593), (20, 8, 3, 593), (20, 8, 4, 593),
   (20, 8, 5, 593), (20, 8, 6, 593), (20, 8, 7, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c1_pass :
    ∀ e ∈ certRowsW_20_11_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 554), (20, 9, 1, 554), (20, 9, 2, 554), (20, 9, 3, 554), (20, 9, 4, 554),
   (20, 9, 5, 554), (20, 9, 6, 554), (20, 9, 7, 554), (20, 9, 8, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c2_pass :
    ∀ e ∈ certRowsW_20_11_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 509), (20, 10, 1, 509), (20, 10, 2, 509), (20, 10, 3, 509), (20, 10, 4, 509),
   (20, 10, 5, 509), (20, 10, 6, 509), (20, 10, 7, 509), (20, 10, 8, 509), (20, 10, 9, 426)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c3_pass :
    ∀ e ∈ certRowsW_20_11_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 458), (20, 11, 1, 458), (20, 11, 2, 458), (20, 11, 3, 458), (20, 11, 4, 458),
   (20, 11, 5, 458), (20, 11, 6, 458), (20, 11, 7, 458), (20, 11, 8, 458), (20, 11, 9, 458),
   (20, 11, 10, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c4_pass :
    ∀ e ∈ certRowsW_20_11_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 402), (20, 12, 1, 402), (20, 12, 2, 402), (20, 12, 3, 402), (20, 12, 4, 402),
   (20, 12, 5, 402), (20, 12, 6, 402), (20, 12, 7, 402), (20, 12, 8, 402), (20, 12, 9, 402),
   (20, 12, 10, 402), (20, 12, 11, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c5_pass :
    ∀ e ∈ certRowsW_20_11_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 342), (20, 13, 1, 342), (20, 13, 2, 342), (20, 13, 3, 342), (20, 13, 4, 342),
   (20, 13, 5, 342), (20, 13, 6, 342), (20, 13, 7, 342), (20, 13, 8, 342), (20, 13, 9, 342),
   (20, 13, 10, 342), (20, 13, 11, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c6_pass :
    ∀ e ∈ certRowsW_20_11_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 274)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c7_pass :
    ∀ e ∈ certRowsW_20_11_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 281), (20, 14, 1, 281), (20, 14, 2, 281), (20, 14, 3, 281), (20, 14, 4, 281),
   (20, 14, 5, 281), (20, 14, 6, 281), (20, 14, 7, 281), (20, 14, 8, 281), (20, 14, 9, 281),
   (20, 14, 10, 281), (20, 14, 11, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c8_pass :
    ∀ e ∈ certRowsW_20_11_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 281), (20, 14, 13, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c9_pass :
    ∀ e ∈ certRowsW_20_11_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 218), (20, 15, 1, 218), (20, 15, 2, 218), (20, 15, 3, 218), (20, 15, 4, 218),
   (20, 15, 5, 218), (20, 15, 6, 218), (20, 15, 7, 218), (20, 15, 8, 218), (20, 15, 9, 218),
   (20, 15, 10, 218), (20, 15, 11, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c10_pass :
    ∀ e ∈ certRowsW_20_11_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 218), (20, 15, 13, 218), (20, 15, 14, 153)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c11_pass :
    ∀ e ∈ certRowsW_20_11_2_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 156), (20, 16, 1, 156), (20, 16, 2, 156), (20, 16, 3, 156), (20, 16, 4, 156),
   (20, 16, 5, 156), (20, 16, 6, 156), (20, 16, 7, 156), (20, 16, 8, 156), (20, 16, 9, 156),
   (20, 16, 10, 156), (20, 16, 11, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c12_pass :
    ∀ e ∈ certRowsW_20_11_2_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 156), (20, 16, 13, 156), (20, 16, 14, 156), (20, 16, 15, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c13_pass :
    ∀ e ∈ certRowsW_20_11_2_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 98), (20, 17, 1, 98), (20, 17, 2, 98), (20, 17, 3, 98), (20, 17, 4, 98),
   (20, 17, 5, 98), (20, 17, 6, 98), (20, 17, 7, 98), (20, 17, 8, 98), (20, 17, 9, 98),
   (20, 17, 10, 98), (20, 17, 11, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c14_pass :
    ∀ e ∈ certRowsW_20_11_2_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 98), (20, 17, 13, 98), (20, 17, 14, 98), (20, 17, 15, 74), (20, 17, 16, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c15_pass :
    ∀ e ∈ certRowsW_20_11_2_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 5, 35), (20, 18, 6, 34), (20, 18, 7, 33), (20, 18, 8, 32), (20, 18, 9, 31),
   (20, 18, 10, 29), (20, 18, 11, 27), (20, 18, 12, 24), (20, 18, 13, 20), (20, 18, 14, 15),
   (20, 18, 15, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c16_pass :
    ∀ e ∈ certRowsW_20_11_2_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c16 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 589), (20, 8, 1, 589), (20, 8, 2, 589), (20, 8, 3, 589), (20, 8, 4, 589),
   (20, 8, 5, 589), (20, 8, 6, 589)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c0_pass :
    ∀ e ∈ certRowsW_20_6_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 550), (20, 9, 1, 550), (20, 9, 2, 550), (20, 9, 3, 550), (20, 9, 4, 550),
   (20, 9, 5, 550), (20, 9, 6, 550), (20, 9, 7, 550), (20, 9, 8, 461)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c1_pass :
    ∀ e ∈ certRowsW_20_6_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 505), (20, 10, 1, 505), (20, 10, 2, 505), (20, 10, 3, 505), (20, 10, 4, 505),
   (20, 10, 5, 505), (20, 10, 6, 505), (20, 10, 7, 505), (20, 10, 8, 505), (20, 10, 9, 422)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c2_pass :
    ∀ e ∈ certRowsW_20_6_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 454), (20, 11, 1, 454), (20, 11, 2, 454), (20, 11, 3, 454), (20, 11, 4, 454),
   (20, 11, 5, 454), (20, 11, 6, 454), (20, 11, 7, 454), (20, 11, 8, 454), (20, 11, 9, 454),
   (20, 11, 10, 377)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c3_pass :
    ∀ e ∈ certRowsW_20_6_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c3 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 398), (20, 12, 1, 398), (20, 12, 2, 398), (20, 12, 3, 398), (20, 12, 4, 398),
   (20, 12, 5, 398), (20, 12, 6, 398), (20, 12, 7, 398), (20, 12, 8, 398), (20, 12, 9, 398),
   (20, 12, 10, 398), (20, 12, 11, 326)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c4_pass :
    ∀ e ∈ certRowsW_20_6_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c4 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 339), (20, 13, 1, 339), (20, 13, 2, 339), (20, 13, 3, 339), (20, 13, 4, 339),
   (20, 13, 5, 339), (20, 13, 6, 339), (20, 13, 7, 339), (20, 13, 8, 339), (20, 13, 9, 339),
   (20, 13, 10, 339), (20, 13, 11, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c5_pass :
    ∀ e ∈ certRowsW_20_6_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c5 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 270)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c6_pass :
    ∀ e ∈ certRowsW_20_6_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c6 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 278), (20, 14, 1, 278), (20, 14, 2, 278), (20, 14, 3, 278), (20, 14, 4, 278),
   (20, 14, 5, 278), (20, 14, 6, 278), (20, 14, 7, 278), (20, 14, 8, 278), (20, 14, 9, 278),
   (20, 14, 10, 278), (20, 14, 11, 278)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c7_pass :
    ∀ e ∈ certRowsW_20_6_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c7 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 278), (20, 14, 13, 211)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c8_pass :
    ∀ e ∈ certRowsW_20_6_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c8 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 216), (20, 15, 1, 216), (20, 15, 2, 216), (20, 15, 3, 216), (20, 15, 4, 216),
   (20, 15, 5, 216), (20, 15, 6, 216), (20, 15, 7, 216), (20, 15, 8, 216), (20, 15, 9, 216),
   (20, 15, 10, 216), (20, 15, 11, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c9_pass :
    ∀ e ∈ certRowsW_20_6_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c9 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 216), (20, 15, 13, 216), (20, 15, 14, 150)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c10_pass :
    ∀ e ∈ certRowsW_20_6_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c10 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 155), (20, 16, 1, 155), (20, 16, 2, 155), (20, 16, 3, 155), (20, 16, 4, 155),
   (20, 16, 5, 155), (20, 16, 6, 155), (20, 16, 7, 155), (20, 16, 8, 155), (20, 16, 9, 155),
   (20, 16, 10, 155), (20, 16, 11, 155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c11_pass :
    ∀ e ∈ certRowsW_20_6_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c11 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 155), (20, 16, 13, 155), (20, 16, 14, 155), (20, 16, 15, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c12_pass :
    ∀ e ∈ certRowsW_20_6_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c12 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 96), (20, 17, 1, 96), (20, 17, 2, 96), (20, 17, 3, 96), (20, 17, 4, 96),
   (20, 17, 5, 96), (20, 17, 6, 96), (20, 17, 7, 96), (20, 17, 8, 96), (20, 17, 9, 96),
   (20, 17, 10, 96), (20, 17, 11, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c13_pass :
    ∀ e ∈ certRowsW_20_6_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c13 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 96), (20, 17, 13, 96), (20, 17, 14, 96), (20, 17, 15, 73), (20, 17, 16, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c14_pass :
    ∀ e ∈ certRowsW_20_6_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c14 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 1, 35), (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 34),
   (20, 18, 6, 33), (20, 18, 7, 32), (20, 18, 8, 31), (20, 18, 9, 30), (20, 18, 10, 28),
   (20, 18, 11, 26), (20, 18, 12, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c15_pass :
    ∀ e ∈ certRowsW_20_6_1_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c15 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 13, 19), (20, 18, 14, 14), (20, 18, 15, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c16_pass :
    ∀ e ∈ certRowsW_20_6_1_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c16 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c0_pass :
    ∀ e ∈ certRowsW_20_10_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c0 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 604), (20, 2, 1, 388)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c1_pass :
    ∀ e ∈ certRowsW_20_10_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c1 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 648), (20, 3, 1, 648), (20, 3, 2, 476)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c2_pass :
    ∀ e ∈ certRowsW_20_10_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c2 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 665), (20, 4, 1, 665), (20, 4, 2, 665), (20, 4, 3, 520)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c3_pass :
    ∀ e ∈ certRowsW_20_10_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c3 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 664), (20, 5, 1, 664), (20, 5, 2, 664), (20, 5, 3, 664), (20, 5, 4, 537)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c4_pass :
    ∀ e ∈ certRowsW_20_10_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c4 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 650), (20, 6, 1, 650), (20, 6, 2, 650), (20, 6, 3, 650), (20, 6, 4, 650),
   (20, 6, 5, 536)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c5_pass :
    ∀ e ∈ certRowsW_20_10_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c5 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 623), (20, 7, 1, 623), (20, 7, 2, 623), (20, 7, 3, 623), (20, 7, 4, 623),
   (20, 7, 5, 623), (20, 7, 6, 522)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c6_pass :
    ∀ e ∈ certRowsW_20_10_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c6 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 588), (20, 8, 1, 588), (20, 8, 2, 588), (20, 8, 3, 588), (20, 8, 4, 588),
   (20, 8, 5, 588), (20, 8, 6, 588), (20, 8, 7, 495)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c7_pass :
    ∀ e ∈ certRowsW_20_10_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c7 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 545), (20, 9, 1, 545), (20, 9, 2, 545), (20, 9, 3, 545), (20, 9, 4, 545),
   (20, 9, 5, 545), (20, 9, 6, 545), (20, 9, 7, 545), (20, 9, 8, 460)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c8_pass :
    ∀ e ∈ certRowsW_20_10_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c8 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 497), (20, 10, 1, 497), (20, 10, 2, 497), (20, 10, 3, 497), (20, 10, 4, 497),
   (20, 10, 5, 497), (20, 10, 6, 497), (20, 10, 7, 497), (20, 10, 8, 497), (20, 10, 9, 417)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c9_pass :
    ∀ e ∈ certRowsW_20_10_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c9 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 444), (20, 11, 1, 444), (20, 11, 2, 444), (20, 11, 3, 444), (20, 11, 4, 444),
   (20, 11, 5, 444), (20, 11, 6, 444), (20, 11, 7, 444), (20, 11, 8, 444), (20, 11, 9, 444),
   (20, 11, 10, 369)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c10_pass :
    ∀ e ∈ certRowsW_20_10_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c10 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 387), (20, 12, 1, 387), (20, 12, 2, 387), (20, 12, 3, 387), (20, 12, 4, 387),
   (20, 12, 5, 387), (20, 12, 6, 387), (20, 12, 7, 387), (20, 12, 8, 387), (20, 12, 9, 387),
   (20, 12, 10, 387), (20, 12, 11, 316)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c11_pass :
    ∀ e ∈ certRowsW_20_10_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c11 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 328), (20, 13, 1, 328), (20, 13, 2, 328), (20, 13, 3, 328), (20, 13, 4, 328),
   (20, 13, 5, 328), (20, 13, 6, 328), (20, 13, 7, 328), (20, 13, 8, 328), (20, 13, 9, 328),
   (20, 13, 10, 328), (20, 13, 11, 328)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c12_pass :
    ∀ e ∈ certRowsW_20_10_1_c12, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c12 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 259)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c13_pass :
    ∀ e ∈ certRowsW_20_10_1_c13, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c13 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 267), (20, 14, 1, 267), (20, 14, 2, 267), (20, 14, 3, 267), (20, 14, 4, 267),
   (20, 14, 5, 267), (20, 14, 6, 267), (20, 14, 7, 267), (20, 14, 8, 267), (20, 14, 9, 267),
   (20, 14, 10, 267), (20, 14, 11, 267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c14_pass :
    ∀ e ∈ certRowsW_20_10_1_c14, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c14 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 267), (20, 14, 13, 200)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c15_pass :
    ∀ e ∈ certRowsW_20_10_1_c15, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c15 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 206), (20, 15, 1, 206), (20, 15, 2, 206), (20, 15, 3, 206), (20, 15, 4, 206),
   (20, 15, 5, 206), (20, 15, 6, 206), (20, 15, 7, 206), (20, 15, 8, 206), (20, 15, 9, 206),
   (20, 15, 10, 206), (20, 15, 11, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c16_pass :
    ∀ e ∈ certRowsW_20_10_1_c16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c16 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 206), (20, 15, 13, 206), (20, 15, 14, 139)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c17_pass :
    ∀ e ∈ certRowsW_20_10_1_c17, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c17 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 146), (20, 16, 1, 146), (20, 16, 2, 146), (20, 16, 3, 146), (20, 16, 4, 146),
   (20, 16, 5, 146), (20, 16, 6, 146), (20, 16, 7, 146), (20, 16, 8, 146), (20, 16, 9, 146),
   (20, 16, 10, 146), (20, 16, 11, 146)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c18_pass :
    ∀ e ∈ certRowsW_20_10_1_c18, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c18 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 146), (20, 16, 13, 146), (20, 16, 14, 146), (20, 16, 15, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c19_pass :
    ∀ e ∈ certRowsW_20_10_1_c19, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c19 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 90), (20, 17, 1, 90), (20, 17, 2, 90), (20, 17, 3, 90), (20, 17, 4, 90),
   (20, 17, 5, 90), (20, 17, 6, 90), (20, 17, 7, 90), (20, 17, 8, 90), (20, 17, 9, 90),
   (20, 17, 10, 90), (20, 17, 11, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c20_pass :
    ∀ e ∈ certRowsW_20_10_1_c20, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c20 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 90), (20, 17, 13, 90), (20, 17, 14, 90), (20, 17, 15, 66), (20, 17, 16, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c21_pass :
    ∀ e ∈ certRowsW_20_10_1_c21, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c21 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 34), (20, 18, 1, 33), (20, 18, 2, 33), (20, 18, 3, 32), (20, 18, 4, 32),
   (20, 18, 5, 31), (20, 18, 6, 30), (20, 18, 7, 29), (20, 18, 8, 27), (20, 18, 9, 26),
   (20, 18, 10, 24), (20, 18, 11, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c22_pass :
    ∀ e ∈ certRowsW_20_10_1_c22, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c22 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 19), (20, 18, 13, 15), (20, 18, 14, 9), (20, 18, 15, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c23_pass :
    ∀ e ∈ certRowsW_20_10_1_c23, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c23 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certTableW_20 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((45 : ℚ) / 16, certRowsW_20_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c8),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c9),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c10),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c11),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c12),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c13),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c14),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c15),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c16),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c17),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c18),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c19),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c0),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c1),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c2),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c3),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c4),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c5),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c6),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c7),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c8),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c9),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c10),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c11),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c12),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c13),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c14),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c15),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c16),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c17),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c18),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c19),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c0),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c1),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c2),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c3),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c4),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c5),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c6),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c7),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c8),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c9),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c10),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c11),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c12),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c13),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c14),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c15),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c16),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c17),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c18),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c19),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c0),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c1),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c2),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c3),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c4),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c5),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c6),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c7),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c8),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c9),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c10),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c11),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c12),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c13),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c14),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c15),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c16),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c17),
  ((61 : ℚ) / 16, certRowsW_20_61_16_c18),
  ((4 : ℚ), certRowsW_20_4_1_c0),
  ((4 : ℚ), certRowsW_20_4_1_c1),
  ((4 : ℚ), certRowsW_20_4_1_c2),
  ((4 : ℚ), certRowsW_20_4_1_c3),
  ((4 : ℚ), certRowsW_20_4_1_c4),
  ((4 : ℚ), certRowsW_20_4_1_c5),
  ((4 : ℚ), certRowsW_20_4_1_c6),
  ((4 : ℚ), certRowsW_20_4_1_c7),
  ((4 : ℚ), certRowsW_20_4_1_c8),
  ((4 : ℚ), certRowsW_20_4_1_c9),
  ((4 : ℚ), certRowsW_20_4_1_c10),
  ((4 : ℚ), certRowsW_20_4_1_c11),
  ((4 : ℚ), certRowsW_20_4_1_c12),
  ((4 : ℚ), certRowsW_20_4_1_c13),
  ((4 : ℚ), certRowsW_20_4_1_c14),
  ((4 : ℚ), certRowsW_20_4_1_c15),
  ((4 : ℚ), certRowsW_20_4_1_c16),
  ((4 : ℚ), certRowsW_20_4_1_c17),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c0),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c1),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c2),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c3),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c4),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c5),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c6),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c7),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c8),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c9),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c10),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c11),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c12),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c13),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c14),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c15),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c16),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c17),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c18),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c1),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c2),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c3),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c4),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c5),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c6),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c7),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c8),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c9),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c10),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c11),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c12),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c13),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c14),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c15),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c16),
  ((6 : ℚ), certRowsW_20_6_1_c0),
  ((6 : ℚ), certRowsW_20_6_1_c1),
  ((6 : ℚ), certRowsW_20_6_1_c2),
  ((6 : ℚ), certRowsW_20_6_1_c3),
  ((6 : ℚ), certRowsW_20_6_1_c4),
  ((6 : ℚ), certRowsW_20_6_1_c5),
  ((6 : ℚ), certRowsW_20_6_1_c6),
  ((6 : ℚ), certRowsW_20_6_1_c7),
  ((6 : ℚ), certRowsW_20_6_1_c8),
  ((6 : ℚ), certRowsW_20_6_1_c9),
  ((6 : ℚ), certRowsW_20_6_1_c10),
  ((6 : ℚ), certRowsW_20_6_1_c11),
  ((6 : ℚ), certRowsW_20_6_1_c12),
  ((6 : ℚ), certRowsW_20_6_1_c13),
  ((6 : ℚ), certRowsW_20_6_1_c14),
  ((6 : ℚ), certRowsW_20_6_1_c15),
  ((6 : ℚ), certRowsW_20_6_1_c16),
  ((10 : ℚ), certRowsW_20_10_1_c0),
  ((10 : ℚ), certRowsW_20_10_1_c1),
  ((10 : ℚ), certRowsW_20_10_1_c2),
  ((10 : ℚ), certRowsW_20_10_1_c3),
  ((10 : ℚ), certRowsW_20_10_1_c4),
  ((10 : ℚ), certRowsW_20_10_1_c5),
  ((10 : ℚ), certRowsW_20_10_1_c6),
  ((10 : ℚ), certRowsW_20_10_1_c7),
  ((10 : ℚ), certRowsW_20_10_1_c8),
  ((10 : ℚ), certRowsW_20_10_1_c9),
  ((10 : ℚ), certRowsW_20_10_1_c10),
  ((10 : ℚ), certRowsW_20_10_1_c11),
  ((10 : ℚ), certRowsW_20_10_1_c12),
  ((10 : ℚ), certRowsW_20_10_1_c13),
  ((10 : ℚ), certRowsW_20_10_1_c14),
  ((10 : ℚ), certRowsW_20_10_1_c15),
  ((10 : ℚ), certRowsW_20_10_1_c16),
  ((10 : ℚ), certRowsW_20_10_1_c17),
  ((10 : ℚ), certRowsW_20_10_1_c18),
  ((10 : ℚ), certRowsW_20_10_1_c19),
  ((10 : ℚ), certRowsW_20_10_1_c20),
  ((10 : ℚ), certRowsW_20_10_1_c21),
  ((10 : ℚ), certRowsW_20_10_1_c22),
  ((10 : ℚ), certRowsW_20_10_1_c23)
]

theorem certTableW_20_pass :
    ∀ p ∈ certTableW_20, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  unfold certTableW_20 at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_45_16_c19_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_49_16_c19_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_7_2_c19_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_61_16_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_4_1_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_33_8_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_11_2_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_6_1_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c11_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c12_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c13_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c14_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c15_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c16_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c17_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c18_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c19_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c20_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c21_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c22_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_20_10_1_c23_pass e he
  cases hp

/-! ## Per-Slice Tables (`n = 20`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 45/16`, `M = 512`. -/
def tableRppW_20_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 671), (20, 4, 1, 671), (20, 4, 2, 671), (20, 4, 3, 520),
   (20, 5, 0, 683), (20, 5, 1, 683), (20, 5, 2, 683), (20, 5, 3, 683), (20, 5, 4, 543),
   (20, 6, 0, 678), (20, 6, 1, 678), (20, 6, 2, 678), (20, 6, 3, 678), (20, 6, 4, 678),
   (20, 6, 5, 555), (20, 7, 0, 659), (20, 7, 1, 659), (20, 7, 2, 659), (20, 7, 3, 659),
   (20, 7, 4, 659), (20, 7, 5, 659), (20, 7, 6, 550), (20, 8, 0, 629), (20, 8, 1, 629),
   (20, 8, 2, 629), (20, 8, 3, 629), (20, 8, 4, 629), (20, 8, 5, 629), (20, 8, 6, 629),
   (20, 8, 7, 531), (20, 9, 0, 589), (20, 9, 1, 589), (20, 9, 2, 589), (20, 9, 3, 589),
   (20, 9, 4, 589), (20, 9, 5, 589), (20, 9, 6, 589), (20, 9, 7, 589), (20, 9, 8, 501),
   (20, 10, 0, 542), (20, 10, 1, 542), (20, 10, 2, 542), (20, 10, 3, 542), (20, 10, 4, 542),
   (20, 10, 5, 542), (20, 10, 6, 542), (20, 10, 7, 542), (20, 10, 8, 542), (20, 10, 9, 461),
   (20, 11, 0, 489), (20, 11, 1, 489), (20, 11, 2, 489), (20, 11, 3, 489), (20, 11, 4, 489),
   (20, 11, 5, 489), (20, 11, 6, 489), (20, 11, 7, 489), (20, 11, 8, 489), (20, 11, 9, 489),
   (20, 11, 10, 414), (20, 12, 0, 431), (20, 12, 1, 431), (20, 12, 2, 431), (20, 12, 3, 431),
   (20, 12, 4, 431), (20, 12, 5, 431), (20, 12, 6, 431), (20, 12, 7, 431), (20, 12, 8, 431),
   (20, 12, 9, 431), (20, 12, 10, 431), (20, 12, 11, 361), (20, 13, 0, 369), (20, 13, 1, 369),
   (20, 13, 2, 369), (20, 13, 3, 369), (20, 13, 4, 369), (20, 13, 5, 369), (20, 13, 6, 369),
   (20, 13, 7, 369), (20, 13, 8, 369), (20, 13, 9, 369), (20, 13, 10, 369), (20, 13, 11, 369),
   (20, 13, 12, 303), (20, 14, 0, 305), (20, 14, 1, 305), (20, 14, 2, 305), (20, 14, 3, 305),
   (20, 14, 4, 305), (20, 14, 5, 305), (20, 14, 6, 305), (20, 14, 7, 305), (20, 14, 8, 305),
   (20, 14, 9, 305), (20, 14, 10, 305), (20, 14, 11, 305), (20, 14, 12, 305), (20, 14, 13, 241),
   (20, 15, 0, 239), (20, 15, 1, 239), (20, 15, 2, 239), (20, 15, 3, 239), (20, 15, 4, 239),
   (20, 15, 5, 239), (20, 15, 6, 239), (20, 15, 7, 239), (20, 15, 8, 239), (20, 15, 9, 239),
   (20, 15, 10, 239), (20, 15, 11, 239), (20, 15, 12, 239), (20, 15, 13, 239), (20, 15, 14, 177),
   (20, 16, 0, 174), (20, 16, 1, 174), (20, 16, 2, 174), (20, 16, 3, 174), (20, 16, 4, 174),
   (20, 16, 5, 174), (20, 16, 6, 174), (20, 16, 7, 174), (20, 16, 8, 174), (20, 16, 9, 174),
   (20, 16, 10, 174), (20, 16, 11, 174), (20, 16, 12, 174), (20, 16, 13, 174), (20, 16, 14, 174),
   (20, 16, 15, 111), (20, 17, 0, 111), (20, 17, 1, 111), (20, 17, 2, 111), (20, 17, 3, 111),
   (20, 17, 4, 111), (20, 17, 5, 111), (20, 17, 6, 111), (20, 17, 7, 111), (20, 17, 8, 111),
   (20, 17, 9, 111), (20, 17, 10, 111), (20, 17, 11, 111), (20, 17, 12, 111), (20, 17, 13, 111),
   (20, 17, 14, 111), (20, 17, 15, 89), (20, 17, 16, 46), (20, 18, 0, 34), (20, 18, 1, 35),
   (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 35), (20, 18, 6, 35),
   (20, 18, 7, 35), (20, 18, 8, 35), (20, 18, 9, 35), (20, 18, 10, 35), (20, 18, 11, 35),
   (20, 18, 12, 34), (20, 18, 13, 30), (20, 18, 14, 25), (20, 18, 15, 18), (20, 18, 16, 6)]

theorem tableRppW_20_45_16_pass :
    ∀ e ∈ tableRppW_20_45_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 49/16`, `M = 512`. -/
def tableRppW_20_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 668), (20, 4, 1, 668), (20, 4, 2, 668), (20, 4, 3, 520),
   (20, 5, 0, 679), (20, 5, 1, 679), (20, 5, 2, 679), (20, 5, 3, 679), (20, 5, 4, 540),
   (20, 6, 0, 673), (20, 6, 1, 673), (20, 6, 2, 673), (20, 6, 3, 673), (20, 6, 4, 673),
   (20, 6, 5, 551), (20, 7, 0, 655), (20, 7, 1, 655), (20, 7, 2, 655), (20, 7, 3, 655),
   (20, 7, 4, 655), (20, 7, 5, 655), (20, 7, 6, 545), (20, 8, 0, 624), (20, 8, 1, 624),
   (20, 8, 2, 624), (20, 8, 3, 624), (20, 8, 4, 624), (20, 8, 5, 624), (20, 8, 6, 624),
   (20, 8, 7, 527), (20, 9, 0, 585), (20, 9, 1, 585), (20, 9, 2, 585), (20, 9, 3, 585),
   (20, 9, 4, 585), (20, 9, 5, 585), (20, 9, 6, 585), (20, 9, 7, 585), (20, 9, 8, 496),
   (20, 10, 0, 538), (20, 10, 1, 538), (20, 10, 2, 538), (20, 10, 3, 538), (20, 10, 4, 538),
   (20, 10, 5, 538), (20, 10, 6, 538), (20, 10, 7, 538), (20, 10, 8, 538), (20, 10, 9, 457),
   (20, 11, 0, 485), (20, 11, 1, 485), (20, 11, 2, 485), (20, 11, 3, 485), (20, 11, 4, 485),
   (20, 11, 5, 485), (20, 11, 6, 485), (20, 11, 7, 485), (20, 11, 8, 485), (20, 11, 9, 485),
   (20, 11, 10, 410), (20, 12, 0, 427), (20, 12, 1, 427), (20, 12, 2, 427), (20, 12, 3, 427),
   (20, 12, 4, 427), (20, 12, 5, 427), (20, 12, 6, 427), (20, 12, 7, 427), (20, 12, 8, 427),
   (20, 12, 9, 427), (20, 12, 10, 427), (20, 12, 11, 357), (20, 13, 0, 366), (20, 13, 1, 366),
   (20, 13, 2, 366), (20, 13, 3, 366), (20, 13, 4, 366), (20, 13, 5, 366), (20, 13, 6, 366),
   (20, 13, 7, 366), (20, 13, 8, 366), (20, 13, 9, 366), (20, 13, 10, 366), (20, 13, 11, 366),
   (20, 13, 12, 299), (20, 14, 0, 302), (20, 14, 1, 302), (20, 14, 2, 302), (20, 14, 3, 302),
   (20, 14, 4, 302), (20, 14, 5, 302), (20, 14, 6, 302), (20, 14, 7, 302), (20, 14, 8, 302),
   (20, 14, 9, 302), (20, 14, 10, 302), (20, 14, 11, 302), (20, 14, 12, 302), (20, 14, 13, 238),
   (20, 15, 0, 236), (20, 15, 1, 236), (20, 15, 2, 236), (20, 15, 3, 236), (20, 15, 4, 236),
   (20, 15, 5, 236), (20, 15, 6, 236), (20, 15, 7, 236), (20, 15, 8, 236), (20, 15, 9, 236),
   (20, 15, 10, 236), (20, 15, 11, 236), (20, 15, 12, 236), (20, 15, 13, 236), (20, 15, 14, 174),
   (20, 16, 0, 171), (20, 16, 1, 171), (20, 16, 2, 171), (20, 16, 3, 171), (20, 16, 4, 171),
   (20, 16, 5, 171), (20, 16, 6, 171), (20, 16, 7, 171), (20, 16, 8, 171), (20, 16, 9, 171),
   (20, 16, 10, 171), (20, 16, 11, 171), (20, 16, 12, 171), (20, 16, 13, 171), (20, 16, 14, 171),
   (20, 16, 15, 108), (20, 17, 0, 109), (20, 17, 1, 109), (20, 17, 2, 109), (20, 17, 3, 109),
   (20, 17, 4, 109), (20, 17, 5, 109), (20, 17, 6, 109), (20, 17, 7, 109), (20, 17, 8, 109),
   (20, 17, 9, 109), (20, 17, 10, 109), (20, 17, 11, 109), (20, 17, 12, 109), (20, 17, 13, 109),
   (20, 17, 14, 109), (20, 17, 15, 87), (20, 17, 16, 43), (20, 18, 0, 34), (20, 18, 1, 35),
   (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 35), (20, 18, 6, 35),
   (20, 18, 7, 35), (20, 18, 8, 35), (20, 18, 9, 35), (20, 18, 10, 35), (20, 18, 11, 35),
   (20, 18, 12, 32), (20, 18, 13, 29), (20, 18, 14, 24), (20, 18, 15, 17), (20, 18, 16, 5)]

theorem tableRppW_20_49_16_pass :
    ∀ e ∈ tableRppW_20_49_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 7/2`, `M = 512`. -/
def tableRppW_20_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 666), (20, 4, 1, 666), (20, 4, 2, 666), (20, 4, 3, 520),
   (20, 5, 0, 671), (20, 5, 1, 671), (20, 5, 2, 671), (20, 5, 3, 671), (20, 5, 4, 538),
   (20, 6, 0, 666), (20, 6, 1, 666), (20, 6, 2, 666), (20, 6, 3, 666), (20, 6, 4, 666),
   (20, 6, 5, 543), (20, 7, 0, 647), (20, 7, 1, 647), (20, 7, 2, 647), (20, 7, 3, 647),
   (20, 7, 4, 647), (20, 7, 5, 647), (20, 7, 6, 538), (20, 8, 0, 617), (20, 8, 1, 617),
   (20, 8, 2, 617), (20, 8, 3, 617), (20, 8, 4, 617), (20, 8, 5, 617), (20, 8, 6, 617),
   (20, 8, 7, 519), (20, 9, 0, 578), (20, 9, 1, 578), (20, 9, 2, 578), (20, 9, 3, 578),
   (20, 9, 4, 578), (20, 9, 5, 578), (20, 9, 6, 578), (20, 9, 7, 578), (20, 9, 8, 489),
   (20, 10, 0, 532), (20, 10, 1, 532), (20, 10, 2, 532), (20, 10, 3, 532), (20, 10, 4, 532),
   (20, 10, 5, 532), (20, 10, 6, 532), (20, 10, 7, 532), (20, 10, 8, 532), (20, 10, 9, 450),
   (20, 11, 0, 479), (20, 11, 1, 479), (20, 11, 2, 479), (20, 11, 3, 479), (20, 11, 4, 479),
   (20, 11, 5, 479), (20, 11, 6, 479), (20, 11, 7, 479), (20, 11, 8, 479), (20, 11, 9, 479),
   (20, 11, 10, 404), (20, 12, 0, 421), (20, 12, 1, 421), (20, 12, 2, 421), (20, 12, 3, 421),
   (20, 12, 4, 421), (20, 12, 5, 421), (20, 12, 6, 421), (20, 12, 7, 421), (20, 12, 8, 421),
   (20, 12, 9, 421), (20, 12, 10, 421), (20, 12, 11, 351), (20, 13, 0, 360), (20, 13, 1, 360),
   (20, 13, 2, 360), (20, 13, 3, 360), (20, 13, 4, 360), (20, 13, 5, 360), (20, 13, 6, 360),
   (20, 13, 7, 360), (20, 13, 8, 360), (20, 13, 9, 360), (20, 13, 10, 360), (20, 13, 11, 360),
   (20, 13, 12, 293), (20, 14, 0, 297), (20, 14, 1, 297), (20, 14, 2, 297), (20, 14, 3, 297),
   (20, 14, 4, 297), (20, 14, 5, 297), (20, 14, 6, 297), (20, 14, 7, 297), (20, 14, 8, 297),
   (20, 14, 9, 297), (20, 14, 10, 297), (20, 14, 11, 297), (20, 14, 12, 297), (20, 14, 13, 232),
   (20, 15, 0, 232), (20, 15, 1, 232), (20, 15, 2, 232), (20, 15, 3, 232), (20, 15, 4, 232),
   (20, 15, 5, 232), (20, 15, 6, 232), (20, 15, 7, 232), (20, 15, 8, 232), (20, 15, 9, 232),
   (20, 15, 10, 232), (20, 15, 11, 232), (20, 15, 12, 232), (20, 15, 13, 232), (20, 15, 14, 169),
   (20, 16, 0, 168), (20, 16, 1, 168), (20, 16, 2, 168), (20, 16, 3, 168), (20, 16, 4, 168),
   (20, 16, 5, 168), (20, 16, 6, 168), (20, 16, 7, 168), (20, 16, 8, 168), (20, 16, 9, 168),
   (20, 16, 10, 168), (20, 16, 11, 168), (20, 16, 12, 168), (20, 16, 13, 168), (20, 16, 14, 168),
   (20, 16, 15, 104), (20, 17, 0, 106), (20, 17, 1, 106), (20, 17, 2, 106), (20, 17, 3, 106),
   (20, 17, 4, 106), (20, 17, 5, 106), (20, 17, 6, 106), (20, 17, 7, 106), (20, 17, 8, 106),
   (20, 17, 9, 106), (20, 17, 10, 106), (20, 17, 11, 106), (20, 17, 12, 106), (20, 17, 13, 106),
   (20, 17, 14, 106), (20, 17, 15, 84), (20, 17, 16, 40), (20, 18, 0, 34), (20, 18, 1, 35),
   (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 35), (20, 18, 6, 35),
   (20, 18, 7, 35), (20, 18, 8, 35), (20, 18, 9, 35), (20, 18, 10, 35), (20, 18, 11, 33),
   (20, 18, 12, 30), (20, 18, 13, 27), (20, 18, 14, 22), (20, 18, 15, 14), (20, 18, 16, 2)]

theorem tableRppW_20_7_2_pass :
    ∀ e ∈ tableRppW_20_7_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 61/16`, `M = 512`. -/
def tableRppW_20_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 665), (20, 4, 1, 665), (20, 4, 2, 665), (20, 4, 3, 520),
   (20, 5, 0, 668), (20, 5, 1, 668), (20, 5, 2, 668), (20, 5, 3, 668), (20, 5, 4, 537),
   (20, 6, 0, 661), (20, 6, 1, 661), (20, 6, 2, 661), (20, 6, 3, 661), (20, 6, 4, 661),
   (20, 6, 5, 540), (20, 7, 0, 643), (20, 7, 1, 643), (20, 7, 2, 643), (20, 7, 3, 643),
   (20, 7, 4, 643), (20, 7, 5, 643), (20, 7, 6, 533), (20, 8, 0, 613), (20, 8, 1, 613),
   (20, 8, 2, 613), (20, 8, 3, 613), (20, 8, 4, 613), (20, 8, 5, 613), (20, 8, 6, 613),
   (20, 8, 7, 515), (20, 9, 0, 574), (20, 9, 1, 574), (20, 9, 2, 574), (20, 9, 3, 574),
   (20, 9, 4, 574), (20, 9, 5, 574), (20, 9, 6, 574), (20, 9, 7, 574), (20, 9, 8, 485),
   (20, 10, 0, 527), (20, 10, 1, 527), (20, 10, 2, 527), (20, 10, 3, 527), (20, 10, 4, 527),
   (20, 10, 5, 527), (20, 10, 6, 527), (20, 10, 7, 527), (20, 10, 8, 527), (20, 10, 9, 446),
   (20, 11, 0, 475), (20, 11, 1, 475), (20, 11, 2, 475), (20, 11, 3, 475), (20, 11, 4, 475),
   (20, 11, 5, 475), (20, 11, 6, 475), (20, 11, 7, 475), (20, 11, 8, 475), (20, 11, 9, 475),
   (20, 11, 10, 399), (20, 12, 0, 418), (20, 12, 1, 418), (20, 12, 2, 418), (20, 12, 3, 418),
   (20, 12, 4, 418), (20, 12, 5, 418), (20, 12, 6, 418), (20, 12, 7, 418), (20, 12, 8, 418),
   (20, 12, 9, 418), (20, 12, 10, 418), (20, 12, 11, 347), (20, 13, 0, 357), (20, 13, 1, 357),
   (20, 13, 2, 357), (20, 13, 3, 357), (20, 13, 4, 357), (20, 13, 5, 357), (20, 13, 6, 357),
   (20, 13, 7, 357), (20, 13, 8, 357), (20, 13, 9, 357), (20, 13, 10, 357), (20, 13, 11, 357),
   (20, 13, 12, 290), (20, 14, 0, 294), (20, 14, 1, 294), (20, 14, 2, 294), (20, 14, 3, 294),
   (20, 14, 4, 294), (20, 14, 5, 294), (20, 14, 6, 294), (20, 14, 7, 294), (20, 14, 8, 294),
   (20, 14, 9, 294), (20, 14, 10, 294), (20, 14, 11, 294), (20, 14, 12, 294), (20, 14, 13, 229),
   (20, 15, 0, 229), (20, 15, 1, 229), (20, 15, 2, 229), (20, 15, 3, 229), (20, 15, 4, 229),
   (20, 15, 5, 229), (20, 15, 6, 229), (20, 15, 7, 229), (20, 15, 8, 229), (20, 15, 9, 229),
   (20, 15, 10, 229), (20, 15, 11, 229), (20, 15, 12, 229), (20, 15, 13, 229), (20, 15, 14, 166),
   (20, 16, 0, 165), (20, 16, 1, 165), (20, 16, 2, 165), (20, 16, 3, 165), (20, 16, 4, 165),
   (20, 16, 5, 165), (20, 16, 6, 165), (20, 16, 7, 165), (20, 16, 8, 165), (20, 16, 9, 165),
   (20, 16, 10, 165), (20, 16, 11, 165), (20, 16, 12, 165), (20, 16, 13, 165), (20, 16, 14, 165),
   (20, 16, 15, 101), (20, 17, 0, 105), (20, 17, 1, 105), (20, 17, 2, 105), (20, 17, 3, 105),
   (20, 17, 4, 105), (20, 17, 5, 105), (20, 17, 6, 105), (20, 17, 7, 105), (20, 17, 8, 105),
   (20, 17, 9, 105), (20, 17, 10, 105), (20, 17, 11, 105), (20, 17, 12, 105), (20, 17, 13, 105),
   (20, 17, 14, 105), (20, 17, 15, 82), (20, 17, 16, 37), (20, 18, 0, 34), (20, 18, 1, 35),
   (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 35), (20, 18, 6, 35),
   (20, 18, 7, 35), (20, 18, 8, 35), (20, 18, 9, 35), (20, 18, 10, 34), (20, 18, 11, 32),
   (20, 18, 12, 29), (20, 18, 13, 25), (20, 18, 14, 20), (20, 18, 15, 13), (20, 18, 16, 0)]

theorem tableRppW_20_61_16_pass :
    ∀ e ∈ tableRppW_20_61_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 4/1`, `M = 512`. -/
def tableRppW_20_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 665), (20, 4, 1, 665), (20, 4, 2, 665), (20, 4, 3, 520),
   (20, 5, 0, 666), (20, 5, 1, 666), (20, 5, 2, 666), (20, 5, 3, 666), (20, 5, 4, 537),
   (20, 6, 0, 659), (20, 6, 1, 659), (20, 6, 2, 659), (20, 6, 3, 659), (20, 6, 4, 659),
   (20, 6, 5, 538), (20, 7, 0, 640), (20, 7, 1, 640), (20, 7, 2, 640), (20, 7, 3, 640),
   (20, 7, 4, 640), (20, 7, 5, 640), (20, 7, 6, 531), (20, 8, 0, 610), (20, 8, 1, 610),
   (20, 8, 2, 610), (20, 8, 3, 610), (20, 8, 4, 610), (20, 8, 5, 610), (20, 8, 6, 610),
   (20, 8, 7, 512), (20, 9, 0, 571), (20, 9, 1, 571), (20, 9, 2, 571), (20, 9, 3, 571),
   (20, 9, 4, 571), (20, 9, 5, 571), (20, 9, 6, 571), (20, 9, 7, 571), (20, 9, 8, 482),
   (20, 10, 0, 525), (20, 10, 1, 525), (20, 10, 2, 525), (20, 10, 3, 525), (20, 10, 4, 525),
   (20, 10, 5, 525), (20, 10, 6, 525), (20, 10, 7, 525), (20, 10, 8, 525), (20, 10, 9, 443),
   (20, 11, 0, 473), (20, 11, 1, 473), (20, 11, 2, 473), (20, 11, 3, 473), (20, 11, 4, 473),
   (20, 11, 5, 473), (20, 11, 6, 473), (20, 11, 7, 473), (20, 11, 8, 473), (20, 11, 9, 473),
   (20, 11, 10, 397), (20, 12, 0, 415), (20, 12, 1, 415), (20, 12, 2, 415), (20, 12, 3, 415),
   (20, 12, 4, 415), (20, 12, 5, 415), (20, 12, 6, 415), (20, 12, 7, 415), (20, 12, 8, 415),
   (20, 12, 9, 415), (20, 12, 10, 415), (20, 12, 11, 345), (20, 13, 0, 355), (20, 13, 1, 355),
   (20, 13, 2, 355), (20, 13, 3, 355), (20, 13, 4, 355), (20, 13, 5, 355), (20, 13, 6, 355),
   (20, 13, 7, 355), (20, 13, 8, 355), (20, 13, 9, 355), (20, 13, 10, 355), (20, 13, 11, 355),
   (20, 13, 12, 287), (20, 14, 0, 292), (20, 14, 1, 292), (20, 14, 2, 292), (20, 14, 3, 292),
   (20, 14, 4, 292), (20, 14, 5, 292), (20, 14, 6, 292), (20, 14, 7, 292), (20, 14, 8, 292),
   (20, 14, 9, 292), (20, 14, 10, 292), (20, 14, 11, 292), (20, 14, 12, 292), (20, 14, 13, 227),
   (20, 15, 0, 228), (20, 15, 1, 228), (20, 15, 2, 228), (20, 15, 3, 228), (20, 15, 4, 228),
   (20, 15, 5, 228), (20, 15, 6, 228), (20, 15, 7, 228), (20, 15, 8, 228), (20, 15, 9, 228),
   (20, 15, 10, 228), (20, 15, 11, 228), (20, 15, 12, 228), (20, 15, 13, 228), (20, 15, 14, 164),
   (20, 16, 0, 164), (20, 16, 1, 164), (20, 16, 2, 164), (20, 16, 3, 164), (20, 16, 4, 164),
   (20, 16, 5, 164), (20, 16, 6, 164), (20, 16, 7, 164), (20, 16, 8, 164), (20, 16, 9, 164),
   (20, 16, 10, 164), (20, 16, 11, 164), (20, 16, 12, 164), (20, 16, 13, 164), (20, 16, 14, 164),
   (20, 16, 15, 100), (20, 17, 0, 104), (20, 17, 1, 104), (20, 17, 2, 104), (20, 17, 3, 104),
   (20, 17, 4, 104), (20, 17, 5, 104), (20, 17, 6, 104), (20, 17, 7, 104), (20, 17, 8, 104),
   (20, 17, 9, 104), (20, 17, 10, 104), (20, 17, 11, 104), (20, 17, 12, 104), (20, 17, 13, 104),
   (20, 17, 14, 104), (20, 17, 15, 81), (20, 17, 16, 36), (20, 18, 0, 34), (20, 18, 1, 35),
   (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 35), (20, 18, 6, 35),
   (20, 18, 7, 35), (20, 18, 8, 35), (20, 18, 9, 35), (20, 18, 10, 33), (20, 18, 11, 31),
   (20, 18, 12, 28), (20, 18, 13, 24), (20, 18, 14, 19), (20, 18, 15, 12)]

theorem tableRppW_20_4_1_pass :
    ∀ e ∈ tableRppW_20_4_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 33/8`, `M = 512`. -/
def tableRppW_20_33_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 665), (20, 4, 1, 665), (20, 4, 2, 665), (20, 4, 3, 520),
   (20, 5, 0, 666), (20, 5, 1, 666), (20, 5, 2, 666), (20, 5, 3, 666), (20, 5, 4, 537),
   (20, 6, 0, 657), (20, 6, 1, 657), (20, 6, 2, 657), (20, 6, 3, 657), (20, 6, 4, 657),
   (20, 6, 5, 538), (20, 7, 0, 638), (20, 7, 1, 638), (20, 7, 2, 638), (20, 7, 3, 638),
   (20, 7, 4, 638), (20, 7, 5, 638), (20, 7, 6, 529), (20, 8, 0, 608), (20, 8, 1, 608),
   (20, 8, 2, 608), (20, 8, 3, 608), (20, 8, 4, 608), (20, 8, 5, 608), (20, 8, 6, 608),
   (20, 8, 7, 510), (20, 9, 0, 569), (20, 9, 1, 569), (20, 9, 2, 569), (20, 9, 3, 569),
   (20, 9, 4, 569), (20, 9, 5, 569), (20, 9, 6, 569), (20, 9, 7, 569), (20, 9, 8, 480),
   (20, 10, 0, 523), (20, 10, 1, 523), (20, 10, 2, 523), (20, 10, 3, 523), (20, 10, 4, 523),
   (20, 10, 5, 523), (20, 10, 6, 523), (20, 10, 7, 523), (20, 10, 8, 523), (20, 10, 9, 441),
   (20, 11, 0, 471), (20, 11, 1, 471), (20, 11, 2, 471), (20, 11, 3, 471), (20, 11, 4, 471),
   (20, 11, 5, 471), (20, 11, 6, 471), (20, 11, 7, 471), (20, 11, 8, 471), (20, 11, 9, 471),
   (20, 11, 10, 395), (20, 12, 0, 414), (20, 12, 1, 414), (20, 12, 2, 414), (20, 12, 3, 414),
   (20, 12, 4, 414), (20, 12, 5, 414), (20, 12, 6, 414), (20, 12, 7, 414), (20, 12, 8, 414),
   (20, 12, 9, 414), (20, 12, 10, 414), (20, 12, 11, 343), (20, 13, 0, 354), (20, 13, 1, 354),
   (20, 13, 2, 354), (20, 13, 3, 354), (20, 13, 4, 354), (20, 13, 5, 354), (20, 13, 6, 354),
   (20, 13, 7, 354), (20, 13, 8, 354), (20, 13, 9, 354), (20, 13, 10, 354), (20, 13, 11, 354),
   (20, 13, 12, 286), (20, 14, 0, 291), (20, 14, 1, 291), (20, 14, 2, 291), (20, 14, 3, 291),
   (20, 14, 4, 291), (20, 14, 5, 291), (20, 14, 6, 291), (20, 14, 7, 291), (20, 14, 8, 291),
   (20, 14, 9, 291), (20, 14, 10, 291), (20, 14, 11, 291), (20, 14, 12, 291), (20, 14, 13, 226),
   (20, 15, 0, 227), (20, 15, 1, 227), (20, 15, 2, 227), (20, 15, 3, 227), (20, 15, 4, 227),
   (20, 15, 5, 227), (20, 15, 6, 227), (20, 15, 7, 227), (20, 15, 8, 227), (20, 15, 9, 227),
   (20, 15, 10, 227), (20, 15, 11, 227), (20, 15, 12, 227), (20, 15, 13, 227), (20, 15, 14, 163),
   (20, 16, 0, 163), (20, 16, 1, 163), (20, 16, 2, 163), (20, 16, 3, 163), (20, 16, 4, 163),
   (20, 16, 5, 163), (20, 16, 6, 163), (20, 16, 7, 163), (20, 16, 8, 163), (20, 16, 9, 163),
   (20, 16, 10, 163), (20, 16, 11, 163), (20, 16, 12, 163), (20, 16, 13, 163), (20, 16, 14, 163),
   (20, 16, 15, 99), (20, 17, 0, 103), (20, 17, 1, 103), (20, 17, 2, 103), (20, 17, 3, 103),
   (20, 17, 4, 103), (20, 17, 5, 103), (20, 17, 6, 103), (20, 17, 7, 103), (20, 17, 8, 103),
   (20, 17, 9, 103), (20, 17, 10, 103), (20, 17, 11, 103), (20, 17, 12, 103), (20, 17, 13, 103),
   (20, 17, 14, 103), (20, 17, 15, 80), (20, 17, 16, 35), (20, 18, 0, 34), (20, 18, 1, 35),
   (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 35), (20, 18, 6, 35),
   (20, 18, 7, 35), (20, 18, 8, 35), (20, 18, 9, 34), (20, 18, 10, 33), (20, 18, 11, 30),
   (20, 18, 12, 28), (20, 18, 13, 24), (20, 18, 14, 19), (20, 18, 15, 11)]

theorem tableRppW_20_33_8_pass :
    ∀ e ∈ tableRppW_20_33_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 11/2`, `M = 512`. -/
def tableRppW_20_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 665), (20, 4, 1, 665), (20, 4, 2, 665), (20, 4, 3, 520),
   (20, 5, 0, 664), (20, 5, 1, 664), (20, 5, 2, 664), (20, 5, 3, 664), (20, 5, 4, 537),
   (20, 6, 0, 650), (20, 6, 1, 650), (20, 6, 2, 650), (20, 6, 3, 650), (20, 6, 4, 650),
   (20, 6, 5, 536), (20, 7, 0, 624), (20, 7, 1, 624), (20, 7, 2, 624), (20, 7, 3, 624),
   (20, 7, 4, 624), (20, 7, 5, 624), (20, 7, 6, 522), (20, 8, 0, 593), (20, 8, 1, 593),
   (20, 8, 2, 593), (20, 8, 3, 593), (20, 8, 4, 593), (20, 8, 5, 593), (20, 8, 6, 593),
   (20, 8, 7, 496), (20, 9, 0, 554), (20, 9, 1, 554), (20, 9, 2, 554), (20, 9, 3, 554),
   (20, 9, 4, 554), (20, 9, 5, 554), (20, 9, 6, 554), (20, 9, 7, 554), (20, 9, 8, 465),
   (20, 10, 0, 509), (20, 10, 1, 509), (20, 10, 2, 509), (20, 10, 3, 509), (20, 10, 4, 509),
   (20, 10, 5, 509), (20, 10, 6, 509), (20, 10, 7, 509), (20, 10, 8, 509), (20, 10, 9, 426),
   (20, 11, 0, 458), (20, 11, 1, 458), (20, 11, 2, 458), (20, 11, 3, 458), (20, 11, 4, 458),
   (20, 11, 5, 458), (20, 11, 6, 458), (20, 11, 7, 458), (20, 11, 8, 458), (20, 11, 9, 458),
   (20, 11, 10, 381), (20, 12, 0, 402), (20, 12, 1, 402), (20, 12, 2, 402), (20, 12, 3, 402),
   (20, 12, 4, 402), (20, 12, 5, 402), (20, 12, 6, 402), (20, 12, 7, 402), (20, 12, 8, 402),
   (20, 12, 9, 402), (20, 12, 10, 402), (20, 12, 11, 330), (20, 13, 0, 342), (20, 13, 1, 342),
   (20, 13, 2, 342), (20, 13, 3, 342), (20, 13, 4, 342), (20, 13, 5, 342), (20, 13, 6, 342),
   (20, 13, 7, 342), (20, 13, 8, 342), (20, 13, 9, 342), (20, 13, 10, 342), (20, 13, 11, 342),
   (20, 13, 12, 274), (20, 14, 0, 281), (20, 14, 1, 281), (20, 14, 2, 281), (20, 14, 3, 281),
   (20, 14, 4, 281), (20, 14, 5, 281), (20, 14, 6, 281), (20, 14, 7, 281), (20, 14, 8, 281),
   (20, 14, 9, 281), (20, 14, 10, 281), (20, 14, 11, 281), (20, 14, 12, 281), (20, 14, 13, 214),
   (20, 15, 0, 218), (20, 15, 1, 218), (20, 15, 2, 218), (20, 15, 3, 218), (20, 15, 4, 218),
   (20, 15, 5, 218), (20, 15, 6, 218), (20, 15, 7, 218), (20, 15, 8, 218), (20, 15, 9, 218),
   (20, 15, 10, 218), (20, 15, 11, 218), (20, 15, 12, 218), (20, 15, 13, 218), (20, 15, 14, 153),
   (20, 16, 0, 156), (20, 16, 1, 156), (20, 16, 2, 156), (20, 16, 3, 156), (20, 16, 4, 156),
   (20, 16, 5, 156), (20, 16, 6, 156), (20, 16, 7, 156), (20, 16, 8, 156), (20, 16, 9, 156),
   (20, 16, 10, 156), (20, 16, 11, 156), (20, 16, 12, 156), (20, 16, 13, 156), (20, 16, 14, 156),
   (20, 16, 15, 90), (20, 17, 0, 98), (20, 17, 1, 98), (20, 17, 2, 98), (20, 17, 3, 98),
   (20, 17, 4, 98), (20, 17, 5, 98), (20, 17, 6, 98), (20, 17, 7, 98), (20, 17, 8, 98),
   (20, 17, 9, 98), (20, 17, 10, 98), (20, 17, 11, 98), (20, 17, 12, 98), (20, 17, 13, 98),
   (20, 17, 14, 98), (20, 17, 15, 74), (20, 17, 16, 28), (20, 18, 0, 34), (20, 18, 1, 35),
   (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 35), (20, 18, 6, 34),
   (20, 18, 7, 33), (20, 18, 8, 32), (20, 18, 9, 31), (20, 18, 10, 29), (20, 18, 11, 27),
   (20, 18, 12, 24), (20, 18, 13, 20), (20, 18, 14, 15), (20, 18, 15, 7)]

theorem tableRppW_20_11_2_pass :
    ∀ e ∈ tableRppW_20_11_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 6/1`, `M = 512`. -/
def tableRppW_20_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 665), (20, 4, 1, 665), (20, 4, 2, 665), (20, 4, 3, 520),
   (20, 5, 0, 664), (20, 5, 1, 664), (20, 5, 2, 664), (20, 5, 3, 664), (20, 5, 4, 537),
   (20, 6, 0, 650), (20, 6, 1, 650), (20, 6, 2, 650), (20, 6, 3, 650), (20, 6, 4, 650),
   (20, 6, 5, 536), (20, 7, 0, 623), (20, 7, 1, 623), (20, 7, 2, 623), (20, 7, 3, 623),
   (20, 7, 4, 623), (20, 7, 5, 623), (20, 7, 6, 522), (20, 8, 0, 589), (20, 8, 1, 589),
   (20, 8, 2, 589), (20, 8, 3, 589), (20, 8, 4, 589), (20, 8, 5, 589), (20, 8, 6, 589),
   (20, 8, 7, 495), (20, 9, 0, 550), (20, 9, 1, 550), (20, 9, 2, 550), (20, 9, 3, 550),
   (20, 9, 4, 550), (20, 9, 5, 550), (20, 9, 6, 550), (20, 9, 7, 550), (20, 9, 8, 461),
   (20, 10, 0, 505), (20, 10, 1, 505), (20, 10, 2, 505), (20, 10, 3, 505), (20, 10, 4, 505),
   (20, 10, 5, 505), (20, 10, 6, 505), (20, 10, 7, 505), (20, 10, 8, 505), (20, 10, 9, 422),
   (20, 11, 0, 454), (20, 11, 1, 454), (20, 11, 2, 454), (20, 11, 3, 454), (20, 11, 4, 454),
   (20, 11, 5, 454), (20, 11, 6, 454), (20, 11, 7, 454), (20, 11, 8, 454), (20, 11, 9, 454),
   (20, 11, 10, 377), (20, 12, 0, 398), (20, 12, 1, 398), (20, 12, 2, 398), (20, 12, 3, 398),
   (20, 12, 4, 398), (20, 12, 5, 398), (20, 12, 6, 398), (20, 12, 7, 398), (20, 12, 8, 398),
   (20, 12, 9, 398), (20, 12, 10, 398), (20, 12, 11, 326), (20, 13, 0, 339), (20, 13, 1, 339),
   (20, 13, 2, 339), (20, 13, 3, 339), (20, 13, 4, 339), (20, 13, 5, 339), (20, 13, 6, 339),
   (20, 13, 7, 339), (20, 13, 8, 339), (20, 13, 9, 339), (20, 13, 10, 339), (20, 13, 11, 339),
   (20, 13, 12, 270), (20, 14, 0, 278), (20, 14, 1, 278), (20, 14, 2, 278), (20, 14, 3, 278),
   (20, 14, 4, 278), (20, 14, 5, 278), (20, 14, 6, 278), (20, 14, 7, 278), (20, 14, 8, 278),
   (20, 14, 9, 278), (20, 14, 10, 278), (20, 14, 11, 278), (20, 14, 12, 278), (20, 14, 13, 211),
   (20, 15, 0, 216), (20, 15, 1, 216), (20, 15, 2, 216), (20, 15, 3, 216), (20, 15, 4, 216),
   (20, 15, 5, 216), (20, 15, 6, 216), (20, 15, 7, 216), (20, 15, 8, 216), (20, 15, 9, 216),
   (20, 15, 10, 216), (20, 15, 11, 216), (20, 15, 12, 216), (20, 15, 13, 216), (20, 15, 14, 150),
   (20, 16, 0, 155), (20, 16, 1, 155), (20, 16, 2, 155), (20, 16, 3, 155), (20, 16, 4, 155),
   (20, 16, 5, 155), (20, 16, 6, 155), (20, 16, 7, 155), (20, 16, 8, 155), (20, 16, 9, 155),
   (20, 16, 10, 155), (20, 16, 11, 155), (20, 16, 12, 155), (20, 16, 13, 155), (20, 16, 14, 155),
   (20, 16, 15, 88), (20, 17, 0, 96), (20, 17, 1, 96), (20, 17, 2, 96), (20, 17, 3, 96),
   (20, 17, 4, 96), (20, 17, 5, 96), (20, 17, 6, 96), (20, 17, 7, 96), (20, 17, 8, 96),
   (20, 17, 9, 96), (20, 17, 10, 96), (20, 17, 11, 96), (20, 17, 12, 96), (20, 17, 13, 96),
   (20, 17, 14, 96), (20, 17, 15, 73), (20, 17, 16, 27), (20, 18, 0, 34), (20, 18, 1, 35),
   (20, 18, 2, 35), (20, 18, 3, 35), (20, 18, 4, 35), (20, 18, 5, 34), (20, 18, 6, 33),
   (20, 18, 7, 32), (20, 18, 8, 31), (20, 18, 9, 30), (20, 18, 10, 28), (20, 18, 11, 26),
   (20, 18, 12, 23), (20, 18, 13, 19), (20, 18, 14, 14), (20, 18, 15, 6)]

theorem tableRppW_20_6_1_pass :
    ∀ e ∈ tableRppW_20_6_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 20`, `W_hi = 10/1`, `M = 512`. -/
def tableRppW_20_10_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 238), (20, 2, 0, 604), (20, 2, 1, 388), (20, 3, 0, 648), (20, 3, 1, 648),
   (20, 3, 2, 476), (20, 4, 0, 665), (20, 4, 1, 665), (20, 4, 2, 665), (20, 4, 3, 520),
   (20, 5, 0, 664), (20, 5, 1, 664), (20, 5, 2, 664), (20, 5, 3, 664), (20, 5, 4, 537),
   (20, 6, 0, 650), (20, 6, 1, 650), (20, 6, 2, 650), (20, 6, 3, 650), (20, 6, 4, 650),
   (20, 6, 5, 536), (20, 7, 0, 623), (20, 7, 1, 623), (20, 7, 2, 623), (20, 7, 3, 623),
   (20, 7, 4, 623), (20, 7, 5, 623), (20, 7, 6, 522), (20, 8, 0, 588), (20, 8, 1, 588),
   (20, 8, 2, 588), (20, 8, 3, 588), (20, 8, 4, 588), (20, 8, 5, 588), (20, 8, 6, 588),
   (20, 8, 7, 495), (20, 9, 0, 545), (20, 9, 1, 545), (20, 9, 2, 545), (20, 9, 3, 545),
   (20, 9, 4, 545), (20, 9, 5, 545), (20, 9, 6, 545), (20, 9, 7, 545), (20, 9, 8, 460),
   (20, 10, 0, 497), (20, 10, 1, 497), (20, 10, 2, 497), (20, 10, 3, 497), (20, 10, 4, 497),
   (20, 10, 5, 497), (20, 10, 6, 497), (20, 10, 7, 497), (20, 10, 8, 497), (20, 10, 9, 417),
   (20, 11, 0, 444), (20, 11, 1, 444), (20, 11, 2, 444), (20, 11, 3, 444), (20, 11, 4, 444),
   (20, 11, 5, 444), (20, 11, 6, 444), (20, 11, 7, 444), (20, 11, 8, 444), (20, 11, 9, 444),
   (20, 11, 10, 369), (20, 12, 0, 387), (20, 12, 1, 387), (20, 12, 2, 387), (20, 12, 3, 387),
   (20, 12, 4, 387), (20, 12, 5, 387), (20, 12, 6, 387), (20, 12, 7, 387), (20, 12, 8, 387),
   (20, 12, 9, 387), (20, 12, 10, 387), (20, 12, 11, 316), (20, 13, 0, 328), (20, 13, 1, 328),
   (20, 13, 2, 328), (20, 13, 3, 328), (20, 13, 4, 328), (20, 13, 5, 328), (20, 13, 6, 328),
   (20, 13, 7, 328), (20, 13, 8, 328), (20, 13, 9, 328), (20, 13, 10, 328), (20, 13, 11, 328),
   (20, 13, 12, 259), (20, 14, 0, 267), (20, 14, 1, 267), (20, 14, 2, 267), (20, 14, 3, 267),
   (20, 14, 4, 267), (20, 14, 5, 267), (20, 14, 6, 267), (20, 14, 7, 267), (20, 14, 8, 267),
   (20, 14, 9, 267), (20, 14, 10, 267), (20, 14, 11, 267), (20, 14, 12, 267), (20, 14, 13, 200),
   (20, 15, 0, 206), (20, 15, 1, 206), (20, 15, 2, 206), (20, 15, 3, 206), (20, 15, 4, 206),
   (20, 15, 5, 206), (20, 15, 6, 206), (20, 15, 7, 206), (20, 15, 8, 206), (20, 15, 9, 206),
   (20, 15, 10, 206), (20, 15, 11, 206), (20, 15, 12, 206), (20, 15, 13, 206), (20, 15, 14, 139),
   (20, 16, 0, 146), (20, 16, 1, 146), (20, 16, 2, 146), (20, 16, 3, 146), (20, 16, 4, 146),
   (20, 16, 5, 146), (20, 16, 6, 146), (20, 16, 7, 146), (20, 16, 8, 146), (20, 16, 9, 146),
   (20, 16, 10, 146), (20, 16, 11, 146), (20, 16, 12, 146), (20, 16, 13, 146), (20, 16, 14, 146),
   (20, 16, 15, 78), (20, 17, 0, 90), (20, 17, 1, 90), (20, 17, 2, 90), (20, 17, 3, 90),
   (20, 17, 4, 90), (20, 17, 5, 90), (20, 17, 6, 90), (20, 17, 7, 90), (20, 17, 8, 90),
   (20, 17, 9, 90), (20, 17, 10, 90), (20, 17, 11, 90), (20, 17, 12, 90), (20, 17, 13, 90),
   (20, 17, 14, 90), (20, 17, 15, 66), (20, 17, 16, 18), (20, 18, 0, 34), (20, 18, 1, 33),
   (20, 18, 2, 33), (20, 18, 3, 32), (20, 18, 4, 32), (20, 18, 5, 31), (20, 18, 6, 30),
   (20, 18, 7, 29), (20, 18, 8, 27), (20, 18, 9, 26), (20, 18, 10, 24), (20, 18, 11, 22),
   (20, 18, 12, 19), (20, 18, 13, 15), (20, 18, 14, 9), (20, 18, 15, 1)]

theorem tableRppW_20_10_1_pass :
    ∀ e ∈ tableRppW_20_10_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((10 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 20..20`, `M = 512`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (20, (45 : ℚ) / 16, tableRppW_20_45_16),
  (20, (49 : ℚ) / 16, tableRppW_20_49_16),
  (20, (7 : ℚ) / 2, tableRppW_20_7_2),
  (20, (61 : ℚ) / 16, tableRppW_20_61_16),
  (20, (4 : ℚ), tableRppW_20_4_1),
  (20, (33 : ℚ) / 8, tableRppW_20_33_8),
  (20, (11 : ℚ) / 2, tableRppW_20_11_2),
  (20, (6 : ℚ), tableRppW_20_6_1),
  (20, (10 : ℚ), tableRppW_20_10_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 128 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_20_45_16_pass e he
  · exact tableRppW_20_49_16_pass e he
  · exact tableRppW_20_7_2_pass e he
  · exact tableRppW_20_61_16_pass e he
  · exact tableRppW_20_4_1_pass e he
  · exact tableRppW_20_33_8_pass e he
  · exact tableRppW_20_11_2_pass e he
  · exact tableRppW_20_6_1_pass e he
  · exact tableRppW_20_10_1_pass e he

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

end LonelyRunner.BudgetTablesW20
