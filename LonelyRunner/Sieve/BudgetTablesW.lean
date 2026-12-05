module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 17..20`, `ρmin = 2`, `M = 128`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKW 2 n j s a 128 W_hi` shifts across `n = 17..20` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastW`,
`rppAllOKW_mono_W_hi`, and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 17`) -/

def certRowsW_17_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_5_8_c0_pass :
    ∀ e ∈ certRowsW_17_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_17_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 36), (17, 3, 1, 36), (17, 4, 3, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_4_c0_pass :
    ∀ e ∈ certRowsW_17_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_17_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 37), (17, 5, 1, 37), (17, 5, 2, 37), (17, 5, 3, 37), (17, 6, 0, 36), (17, 6, 1, 36),
   (17, 6, 2, 36), (17, 6, 3, 36), (17, 6, 4, 36), (17, 6, 5, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_4_c1_pass :
    ∀ e ∈ certRowsW_17_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_17_3_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 34), (17, 7, 1, 34), (17, 7, 2, 34), (17, 7, 3, 34), (17, 7, 4, 34), (17, 7, 5, 34),
   (17, 7, 6, 28), (17, 8, 7, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_4_c2_pass :
    ∀ e ∈ certRowsW_17_3_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_4_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_17_3_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 25), (17, 10, 1, 25), (17, 10, 2, 25), (17, 10, 3, 25), (17, 10, 4, 25),
   (17, 10, 5, 25), (17, 10, 6, 25), (17, 10, 7, 25), (17, 10, 8, 25), (17, 11, 10, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_4_c3_pass :
    ∀ e ∈ certRowsW_17_3_4_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_4_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_17_3_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 13), (17, 13, 1, 13), (17, 13, 2, 13), (17, 13, 3, 13), (17, 13, 4, 13),
   (17, 13, 5, 13), (17, 13, 6, 13), (17, 13, 7, 13), (17, 13, 8, 13), (17, 13, 9, 13),
   (17, 13, 10, 13), (17, 13, 11, 13), (17, 14, 0, 9), (17, 14, 1, 9), (17, 14, 2, 9),
   (17, 14, 3, 9), (17, 14, 4, 9), (17, 14, 5, 9), (17, 14, 6, 9), (17, 14, 7, 9), (17, 14, 8, 9),
   (17, 14, 9, 9), (17, 14, 10, 9), (17, 14, 11, 9), (17, 14, 13, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_4_c4_pass :
    ∀ e ∈ certRowsW_17_3_4_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_4_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_17_3_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 14, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_4_c5_pass :
    ∀ e ∈ certRowsW_17_3_4_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_4_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_17_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 33), (17, 3, 2, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_7_8_c0_pass :
    ∀ e ∈ certRowsW_17_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_17_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 37), (17, 4, 1, 37), (17, 4, 2, 37), (17, 5, 4, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_7_8_c1_pass :
    ∀ e ∈ certRowsW_17_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_17_7_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 28), (17, 9, 1, 28), (17, 9, 2, 28), (17, 9, 3, 28), (17, 9, 4, 28), (17, 9, 5, 28),
   (17, 9, 6, 28), (17, 9, 7, 28), (17, 10, 9, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_7_8_c2_pass :
    ∀ e ∈ certRowsW_17_7_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_8_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_17_7_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 21), (17, 11, 1, 21), (17, 11, 2, 21), (17, 11, 3, 21), (17, 11, 4, 21),
   (17, 11, 5, 21), (17, 11, 6, 21), (17, 11, 7, 21), (17, 11, 8, 21), (17, 11, 9, 21),
   (17, 12, 0, 17), (17, 12, 1, 17), (17, 12, 2, 17), (17, 12, 3, 17), (17, 12, 4, 17),
   (17, 12, 5, 17), (17, 12, 6, 17), (17, 12, 7, 17), (17, 12, 8, 17), (17, 12, 9, 17),
   (17, 12, 10, 17), (17, 12, 11, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_7_8_c3_pass :
    ∀ e ∈ certRowsW_17_7_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_8_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_17_7_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 9), (17, 15, 13, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_7_8_c4_pass :
    ∀ e ∈ certRowsW_17_7_8_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_8_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_17_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 31), (17, 8, 1, 31), (17, 8, 2, 31), (17, 8, 3, 31), (17, 8, 4, 31), (17, 8, 5, 31),
   (17, 8, 6, 31), (17, 9, 8, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_1_1_c0_pass :
    ∀ e ∈ certRowsW_17_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_17_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_8_c0_pass :
    ∀ e ∈ certRowsW_17_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_17_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 35), (17, 6, 1, 35), (17, 6, 2, 35), (17, 6, 3, 35), (17, 6, 4, 35), (17, 7, 0, 33),
   (17, 7, 1, 33), (17, 7, 2, 33), (17, 7, 3, 33), (17, 7, 4, 33), (17, 7, 5, 33), (17, 7, 6, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_5_4_c0_pass :
    ∀ e ∈ certRowsW_17_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_17_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 7, 25), (17, 10, 0, 24), (17, 10, 1, 24), (17, 10, 2, 24), (17, 10, 3, 24),
   (17, 10, 4, 24), (17, 10, 5, 24), (17, 10, 6, 24), (17, 10, 7, 24), (17, 10, 8, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_5_4_c1_pass :
    ∀ e ∈ certRowsW_17_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_17_5_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 10, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_5_4_c2_pass :
    ∀ e ∈ certRowsW_17_5_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_4_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_17_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 35), (17, 3, 1, 35), (17, 4, 3, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_11_8_c0_pass :
    ∀ e ∈ certRowsW_17_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_17_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 36), (17, 5, 1, 36), (17, 5, 2, 36), (17, 5, 3, 36), (17, 6, 5, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_11_8_c1_pass :
    ∀ e ∈ certRowsW_17_11_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_17_11_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 20), (17, 11, 1, 20), (17, 11, 2, 20), (17, 11, 3, 20), (17, 11, 4, 20),
   (17, 11, 5, 20), (17, 11, 6, 20), (17, 11, 7, 20), (17, 11, 8, 20), (17, 11, 9, 20),
   (17, 12, 0, 16), (17, 12, 1, 16), (17, 12, 2, 16), (17, 12, 3, 16), (17, 12, 4, 16),
   (17, 12, 5, 16), (17, 12, 6, 16), (17, 12, 7, 16), (17, 12, 8, 16), (17, 12, 9, 16),
   (17, 12, 10, 16), (17, 12, 11, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_11_8_c2_pass :
    ∀ e ∈ certRowsW_17_11_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_8_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_17_11_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 12), (17, 13, 1, 12), (17, 13, 2, 12), (17, 13, 3, 12), (17, 13, 4, 12),
   (17, 13, 5, 12), (17, 13, 6, 12), (17, 13, 7, 12), (17, 13, 8, 12), (17, 13, 9, 12),
   (17, 13, 10, 12), (17, 13, 11, 12), (17, 13, 12, 8), (17, 14, 0, 8), (17, 14, 1, 8),
   (17, 14, 2, 8), (17, 14, 3, 8), (17, 14, 4, 8), (17, 14, 5, 8), (17, 14, 6, 8), (17, 14, 7, 8),
   (17, 14, 8, 8), (17, 14, 9, 8), (17, 14, 10, 8), (17, 14, 11, 8), (17, 14, 13, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_11_8_c3_pass :
    ∀ e ∈ certRowsW_17_11_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_8_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_17_11_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 14, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_11_8_c4_pass :
    ∀ e ∈ certRowsW_17_11_8_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_8_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_17_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 36), (17, 4, 1, 36), (17, 4, 2, 36), (17, 5, 4, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_2_c0_pass :
    ∀ e ∈ certRowsW_17_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_17_3_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 30), (17, 8, 1, 30), (17, 8, 2, 30), (17, 8, 3, 30), (17, 8, 4, 30), (17, 8, 5, 30),
   (17, 8, 6, 30), (17, 9, 0, 27), (17, 9, 1, 27), (17, 9, 2, 27), (17, 9, 3, 27), (17, 9, 4, 27),
   (17, 9, 5, 27), (17, 9, 6, 27), (17, 9, 7, 27), (17, 9, 8, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_2_c1_pass :
    ∀ e ∈ certRowsW_17_3_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_2_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_17_3_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 9, 19), (17, 15, 12, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_3_2_c2_pass :
    ∀ e ∈ certRowsW_17_3_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_3_2_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_17_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 34), (17, 6, 1, 34), (17, 6, 2, 34), (17, 6, 3, 34), (17, 6, 4, 34), (17, 7, 6, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_15_8_c0_pass :
    ∀ e ∈ certRowsW_17_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 23), (17, 10, 1, 23), (17, 10, 2, 23), (17, 10, 3, 23), (17, 10, 4, 23),
   (17, 10, 5, 23), (17, 10, 6, 23), (17, 10, 7, 23), (17, 10, 8, 23), (17, 11, 10, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_15_8_c1_pass :
    ∀ e ∈ certRowsW_17_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 13, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_15_8_c2_pass :
    ∀ e ∈ certRowsW_17_15_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_17_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 35), (17, 5, 1, 35), (17, 5, 2, 35), (17, 5, 3, 35), (17, 6, 5, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_2_1_c0_pass :
    ∀ e ∈ certRowsW_17_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 32), (17, 7, 1, 32), (17, 7, 2, 32), (17, 7, 3, 32), (17, 7, 4, 32), (17, 7, 5, 32),
   (17, 8, 7, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_2_1_c1_pass :
    ∀ e ∈ certRowsW_17_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_17_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 19), (17, 11, 1, 19), (17, 11, 2, 19), (17, 11, 3, 19), (17, 11, 4, 19),
   (17, 11, 5, 19), (17, 11, 6, 19), (17, 11, 7, 19), (17, 11, 8, 19), (17, 11, 9, 19),
   (17, 12, 11, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_17_8_c0_pass :
    ∀ e ∈ certRowsW_17_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 6), (17, 15, 11, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_17_8_c1_pass :
    ∀ e ∈ certRowsW_17_17_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_17_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 4, 0, 35), (17, 4, 1, 35), (17, 4, 2, 35), (17, 5, 4, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_4_c0_pass :
    ∀ e ∈ certRowsW_17_9_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 29), (17, 8, 1, 29), (17, 8, 2, 29), (17, 8, 3, 29), (17, 8, 4, 29), (17, 8, 5, 29),
   (17, 8, 6, 29), (17, 9, 0, 26), (17, 9, 1, 26), (17, 9, 2, 26), (17, 9, 3, 26), (17, 9, 4, 26),
   (17, 9, 5, 26), (17, 9, 6, 26), (17, 9, 7, 26), (17, 9, 8, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_4_c1_pass :
    ∀ e ∈ certRowsW_17_9_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 9, 18), (17, 12, 0, 15), (17, 12, 1, 15), (17, 12, 2, 15), (17, 12, 3, 15),
   (17, 12, 4, 15), (17, 12, 5, 15), (17, 12, 6, 15), (17, 12, 7, 15), (17, 12, 8, 15),
   (17, 12, 9, 15), (17, 12, 10, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_4_c2_pass :
    ∀ e ∈ certRowsW_17_9_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_9_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 12, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_4_c3_pass :
    ∀ e ∈ certRowsW_17_9_4_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_4_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_17_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11), (17, 13, 4, 11),
   (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11), (17, 13, 9, 11),
   (17, 13, 10, 11), (17, 13, 11, 11), (17, 14, 13, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_19_8_c0_pass :
    ∀ e ∈ certRowsW_17_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_17_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 7), (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7),
   (17, 14, 6, 7), (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7),
   (17, 14, 11, 7), (17, 15, 10, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_11_4_c0_pass :
    ∀ e ∈ certRowsW_17_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_17_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33), (17, 6, 3, 33), (17, 6, 4, 33), (17, 7, 6, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_45_16_c0_pass :
    ∀ e ∈ certRowsW_17_45_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 45 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_17_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 34), (17, 3, 1, 34), (17, 4, 3, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_23_8_c0_pass :
    ∀ e ∈ certRowsW_17_23_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31), (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31),
   (17, 8, 7, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_23_8_c1_pass :
    ∀ e ∈ certRowsW_17_23_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_17_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 34), (17, 5, 1, 34), (17, 5, 2, 34), (17, 5, 3, 34), (17, 6, 5, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_47_16_c0_pass :
    ∀ e ∈ certRowsW_17_47_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 47 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 22), (17, 10, 1, 22), (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22),
   (17, 10, 5, 22), (17, 10, 6, 22), (17, 10, 7, 22), (17, 10, 8, 22), (17, 11, 10, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_47_16_c1_pass :
    ∀ e ∈ certRowsW_17_47_16_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 47 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_17_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 28), (17, 8, 1, 28), (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28),
   (17, 8, 6, 28), (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25),
   (17, 9, 5, 25), (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_27_8_c0_pass :
    ∀ e ∈ certRowsW_17_27_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 27 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 9, 17), (17, 15, 12, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_27_8_c1_pass :
    ∀ e ∈ certRowsW_17_27_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 27 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_17_55_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 18), (17, 11, 1, 18), (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18),
   (17, 11, 5, 18), (17, 11, 6, 18), (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18),
   (17, 12, 11, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_55_16_c0_pass :
    ∀ e ∈ certRowsW_17_55_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 55 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c0 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_55_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 9, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_55_16_c1_pass :
    ∀ e ∈ certRowsW_17_55_16_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 55 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_55_16_c1 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_17_31_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 14), (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14),
   (17, 12, 5, 14), (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14),
   (17, 12, 10, 14), (17, 13, 12, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_31_8_c0_pass :
    ∀ e ∈ certRowsW_17_31_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 31 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_31_8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_17_63_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32), (17, 6, 3, 32), (17, 6, 4, 32), (17, 7, 6, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_63_16_c0_pass :
    ∀ e ∈ certRowsW_17_63_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 63 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_63_16_c0 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_17_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30), (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30),
   (17, 8, 7, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_4_1_c0_pass :
    ∀ e ∈ certRowsW_17_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_17_33_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 10, 0, 21), (17, 10, 1, 21), (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21),
   (17, 10, 5, 21), (17, 10, 6, 21), (17, 10, 7, 21), (17, 10, 8, 21), (17, 11, 10, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_33_8_c0_pass :
    ∀ e ∈ certRowsW_17_33_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_8_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_17_33_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 12, 5), (17, 15, 8, 2), (17, 15, 13, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_33_8_c1_pass :
    ∀ e ∈ certRowsW_17_33_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_33_8_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_17_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 8, 0, 27), (17, 8, 1, 27), (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27),
   (17, 8, 6, 27), (17, 9, 8, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_2_c0_pass :
    ∀ e ∈ certRowsW_17_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_17_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10), (17, 13, 4, 10),
   (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10), (17, 13, 9, 10),
   (17, 13, 10, 10), (17, 13, 11, 10), (17, 14, 13, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_2_c1_pass :
    ∀ e ∈ certRowsW_17_9_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_17_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 10, 9, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_5_1_c0_pass :
    ∀ e ∈ certRowsW_17_5_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_5_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_5_1_c1_pass :
    ∀ e ∈ certRowsW_17_5_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_5_1_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_17_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 17), (17, 11, 1, 17), (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17),
   (17, 11, 5, 17), (17, 11, 6, 17), (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17),
   (17, 12, 11, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_11_2_c0_pass :
    ∀ e ∈ certRowsW_17_11_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 6, 2), (17, 15, 11, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_11_2_c1_pass :
    ∀ e ∈ certRowsW_17_11_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_17_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 6), (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6),
   (17, 14, 6, 6), (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6),
   (17, 14, 11, 6), (17, 15, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_6_1_c0_pass :
    ∀ e ∈ certRowsW_17_6_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_17_7_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 12, 0, 13), (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13),
   (17, 12, 5, 13), (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13),
   (17, 12, 10, 13), (17, 13, 12, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_7_1_c0_pass :
    ∀ e ∈ certRowsW_17_7_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_7_1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_1_c0_pass :
    ∀ e ∈ certRowsW_17_9_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24), (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34),
   (17, 4, 3, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_1_c1_pass :
    ∀ e ∈ certRowsW_17_9_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 5, 0, 33), (17, 5, 1, 33), (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31),
   (17, 6, 1, 31), (17, 6, 2, 31), (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_1_c2_pass :
    ∀ e ∈ certRowsW_17_9_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29), (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29),
   (17, 7, 6, 23), (17, 8, 0, 26), (17, 8, 1, 26), (17, 8, 2, 26), (17, 8, 3, 26), (17, 8, 4, 26),
   (17, 8, 5, 26), (17, 8, 6, 26), (17, 8, 7, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_1_c3_pass :
    ∀ e ∈ certRowsW_17_9_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 9, 0, 23), (17, 9, 1, 23), (17, 9, 2, 23), (17, 9, 3, 23), (17, 9, 4, 23), (17, 9, 5, 23),
   (17, 9, 6, 23), (17, 9, 7, 23), (17, 9, 8, 18), (17, 10, 0, 20), (17, 10, 1, 20),
   (17, 10, 2, 20), (17, 10, 3, 20), (17, 10, 4, 20), (17, 10, 5, 20), (17, 10, 6, 20),
   (17, 10, 7, 20), (17, 10, 8, 20), (17, 10, 9, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_1_c4_pass :
    ∀ e ∈ certRowsW_17_9_1_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 11, 0, 16), (17, 11, 1, 16), (17, 11, 2, 16), (17, 11, 3, 16), (17, 11, 4, 16),
   (17, 11, 5, 16), (17, 11, 6, 16), (17, 11, 7, 16), (17, 11, 8, 16), (17, 11, 9, 16),
   (17, 11, 10, 12), (17, 12, 0, 12), (17, 12, 1, 12), (17, 12, 2, 12), (17, 12, 3, 12),
   (17, 12, 4, 12), (17, 12, 5, 12), (17, 12, 6, 12), (17, 12, 7, 12), (17, 12, 8, 12),
   (17, 12, 9, 12), (17, 12, 10, 12), (17, 12, 11, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_1_c5_pass :
    ∀ e ∈ certRowsW_17_9_1_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 9), (17, 13, 1, 9), (17, 13, 2, 9), (17, 13, 3, 9), (17, 13, 4, 9), (17, 13, 5, 9),
   (17, 13, 6, 9), (17, 13, 7, 9), (17, 13, 8, 9), (17, 13, 9, 9), (17, 13, 10, 9),
   (17, 13, 11, 9), (17, 13, 12, 4), (17, 14, 0, 5), (17, 14, 1, 5), (17, 14, 2, 5),
   (17, 14, 3, 5), (17, 14, 4, 5), (17, 14, 5, 5), (17, 14, 6, 5), (17, 14, 7, 5), (17, 14, 8, 5),
   (17, 14, 9, 5), (17, 14, 10, 5), (17, 14, 11, 5), (17, 14, 12, 4), (17, 14, 13, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_1_c6_pass :
    ∀ e ∈ certRowsW_17_9_1_c6, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_17_9_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2), (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 1),
   (17, 15, 6, 1), (17, 15, 7, 1), (17, 15, 8, 1), (17, 15, 9, 1), (17, 15, 10, 1),
   (17, 15, 11, 0), (17, 15, 12, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_17_9_1_c7_pass :
    ∀ e ∈ certRowsW_17_9_1_c7, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_17_9_1_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certTableW_17 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_17_5_8_c0),
  ((3 : ℚ) / 4, certRowsW_17_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_17_3_4_c1),
  ((3 : ℚ) / 4, certRowsW_17_3_4_c2),
  ((3 : ℚ) / 4, certRowsW_17_3_4_c3),
  ((3 : ℚ) / 4, certRowsW_17_3_4_c4),
  ((3 : ℚ) / 4, certRowsW_17_3_4_c5),
  ((7 : ℚ) / 8, certRowsW_17_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_17_7_8_c1),
  ((7 : ℚ) / 8, certRowsW_17_7_8_c2),
  ((7 : ℚ) / 8, certRowsW_17_7_8_c3),
  ((7 : ℚ) / 8, certRowsW_17_7_8_c4),
  ((1 : ℚ), certRowsW_17_1_1_c0),
  ((9 : ℚ) / 8, certRowsW_17_9_8_c0),
  ((5 : ℚ) / 4, certRowsW_17_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_17_5_4_c1),
  ((5 : ℚ) / 4, certRowsW_17_5_4_c2),
  ((11 : ℚ) / 8, certRowsW_17_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_17_11_8_c1),
  ((11 : ℚ) / 8, certRowsW_17_11_8_c2),
  ((11 : ℚ) / 8, certRowsW_17_11_8_c3),
  ((11 : ℚ) / 8, certRowsW_17_11_8_c4),
  ((3 : ℚ) / 2, certRowsW_17_3_2_c0),
  ((3 : ℚ) / 2, certRowsW_17_3_2_c1),
  ((3 : ℚ) / 2, certRowsW_17_3_2_c2),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_17_15_8_c2),
  ((2 : ℚ), certRowsW_17_2_1_c0),
  ((2 : ℚ), certRowsW_17_2_1_c1),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_17_17_8_c1),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c1),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c2),
  ((9 : ℚ) / 4, certRowsW_17_9_4_c3),
  ((19 : ℚ) / 8, certRowsW_17_19_8_c0),
  ((11 : ℚ) / 4, certRowsW_17_11_4_c0),
  ((45 : ℚ) / 16, certRowsW_17_45_16_c0),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_17_23_8_c1),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c0),
  ((47 : ℚ) / 16, certRowsW_17_47_16_c1),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c0),
  ((27 : ℚ) / 8, certRowsW_17_27_8_c1),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c0),
  ((55 : ℚ) / 16, certRowsW_17_55_16_c1),
  ((31 : ℚ) / 8, certRowsW_17_31_8_c0),
  ((63 : ℚ) / 16, certRowsW_17_63_16_c0),
  ((4 : ℚ), certRowsW_17_4_1_c0),
  ((33 : ℚ) / 8, certRowsW_17_33_8_c0),
  ((33 : ℚ) / 8, certRowsW_17_33_8_c1),
  ((9 : ℚ) / 2, certRowsW_17_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_17_9_2_c1),
  ((5 : ℚ), certRowsW_17_5_1_c0),
  ((5 : ℚ), certRowsW_17_5_1_c1),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_17_11_2_c1),
  ((6 : ℚ), certRowsW_17_6_1_c0),
  ((7 : ℚ), certRowsW_17_7_1_c0),
  ((9 : ℚ), certRowsW_17_9_1_c0),
  ((9 : ℚ), certRowsW_17_9_1_c1),
  ((9 : ℚ), certRowsW_17_9_1_c2),
  ((9 : ℚ), certRowsW_17_9_1_c3),
  ((9 : ℚ), certRowsW_17_9_1_c4),
  ((9 : ℚ), certRowsW_17_9_1_c5),
  ((9 : ℚ), certRowsW_17_9_1_c6),
  ((9 : ℚ), certRowsW_17_9_1_c7)
]

theorem certTableW_17_pass :
    ∀ p ∈ certTableW_17, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 p.1 := by
  intro p hp e he
  simp only [certTableW_17, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_17_5_8_c0_pass e he
  · exact certRowsW_17_3_4_c0_pass e he
  · exact certRowsW_17_3_4_c1_pass e he
  · exact certRowsW_17_3_4_c2_pass e he
  · exact certRowsW_17_3_4_c3_pass e he
  · exact certRowsW_17_3_4_c4_pass e he
  · exact certRowsW_17_3_4_c5_pass e he
  · exact certRowsW_17_7_8_c0_pass e he
  · exact certRowsW_17_7_8_c1_pass e he
  · exact certRowsW_17_7_8_c2_pass e he
  · exact certRowsW_17_7_8_c3_pass e he
  · exact certRowsW_17_7_8_c4_pass e he
  · exact certRowsW_17_1_1_c0_pass e he
  · exact certRowsW_17_9_8_c0_pass e he
  · exact certRowsW_17_5_4_c0_pass e he
  · exact certRowsW_17_5_4_c1_pass e he
  · exact certRowsW_17_5_4_c2_pass e he
  · exact certRowsW_17_11_8_c0_pass e he
  · exact certRowsW_17_11_8_c1_pass e he
  · exact certRowsW_17_11_8_c2_pass e he
  · exact certRowsW_17_11_8_c3_pass e he
  · exact certRowsW_17_11_8_c4_pass e he
  · exact certRowsW_17_3_2_c0_pass e he
  · exact certRowsW_17_3_2_c1_pass e he
  · exact certRowsW_17_3_2_c2_pass e he
  · exact certRowsW_17_15_8_c0_pass e he
  · exact certRowsW_17_15_8_c1_pass e he
  · exact certRowsW_17_15_8_c2_pass e he
  · exact certRowsW_17_2_1_c0_pass e he
  · exact certRowsW_17_2_1_c1_pass e he
  · exact certRowsW_17_17_8_c0_pass e he
  · exact certRowsW_17_17_8_c1_pass e he
  · exact certRowsW_17_9_4_c0_pass e he
  · exact certRowsW_17_9_4_c1_pass e he
  · exact certRowsW_17_9_4_c2_pass e he
  · exact certRowsW_17_9_4_c3_pass e he
  · exact certRowsW_17_19_8_c0_pass e he
  · exact certRowsW_17_11_4_c0_pass e he
  · exact certRowsW_17_45_16_c0_pass e he
  · exact certRowsW_17_23_8_c0_pass e he
  · exact certRowsW_17_23_8_c1_pass e he
  · exact certRowsW_17_47_16_c0_pass e he
  · exact certRowsW_17_47_16_c1_pass e he
  · exact certRowsW_17_27_8_c0_pass e he
  · exact certRowsW_17_27_8_c1_pass e he
  · exact certRowsW_17_55_16_c0_pass e he
  · exact certRowsW_17_55_16_c1_pass e he
  · exact certRowsW_17_31_8_c0_pass e he
  · exact certRowsW_17_63_16_c0_pass e he
  · exact certRowsW_17_4_1_c0_pass e he
  · exact certRowsW_17_33_8_c0_pass e he
  · exact certRowsW_17_33_8_c1_pass e he
  · exact certRowsW_17_9_2_c0_pass e he
  · exact certRowsW_17_9_2_c1_pass e he
  · exact certRowsW_17_5_1_c0_pass e he
  · exact certRowsW_17_5_1_c1_pass e he
  · exact certRowsW_17_11_2_c0_pass e he
  · exact certRowsW_17_11_2_c1_pass e he
  · exact certRowsW_17_6_1_c0_pass e he
  · exact certRowsW_17_7_1_c0_pass e he
  · exact certRowsW_17_9_1_c0_pass e he
  · exact certRowsW_17_9_1_c1_pass e he
  · exact certRowsW_17_9_1_c2_pass e he
  · exact certRowsW_17_9_1_c3_pass e he
  · exact certRowsW_17_9_1_c4_pass e he
  · exact certRowsW_17_9_1_c5_pass e he
  · exact certRowsW_17_9_1_c6_pass e he
  · exact certRowsW_17_9_1_c7_pass e he

/-! ## Per-Slice Tables (`n = 17`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 5/8`, `M = 128`. -/
def tableRppW_17_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 33), (17, 2, 1, 20), (17, 3, 0, 36), (17, 3, 1, 36), (17, 3, 2, 25),
   (17, 4, 0, 37), (17, 4, 1, 37), (17, 4, 2, 37), (17, 4, 3, 28), (17, 5, 0, 37), (17, 5, 1, 37),
   (17, 5, 2, 37), (17, 5, 3, 37), (17, 5, 4, 29), (17, 6, 0, 36), (17, 6, 1, 36), (17, 6, 2, 36),
   (17, 6, 3, 36), (17, 6, 4, 36), (17, 6, 5, 29), (17, 7, 0, 34), (17, 7, 1, 34), (17, 7, 2, 34),
   (17, 7, 3, 34), (17, 7, 4, 34), (17, 7, 5, 34), (17, 7, 6, 28), (17, 8, 0, 31), (17, 8, 1, 31),
   (17, 8, 2, 31), (17, 8, 3, 31), (17, 8, 4, 31), (17, 8, 5, 31), (17, 8, 6, 31), (17, 8, 7, 26),
   (17, 9, 0, 28), (17, 9, 1, 28), (17, 9, 2, 28), (17, 9, 3, 28), (17, 9, 4, 28), (17, 9, 5, 28),
   (17, 9, 6, 28), (17, 9, 7, 28), (17, 9, 8, 23), (17, 10, 0, 25), (17, 10, 1, 25),
   (17, 10, 2, 25), (17, 10, 3, 25), (17, 10, 4, 25), (17, 10, 5, 25), (17, 10, 6, 25),
   (17, 10, 7, 25), (17, 10, 8, 25), (17, 10, 9, 20), (17, 11, 0, 21), (17, 11, 1, 21),
   (17, 11, 2, 21), (17, 11, 3, 21), (17, 11, 4, 21), (17, 11, 5, 21), (17, 11, 6, 21),
   (17, 11, 7, 21), (17, 11, 8, 21), (17, 11, 9, 21), (17, 11, 10, 17), (17, 12, 0, 17),
   (17, 12, 1, 17), (17, 12, 2, 17), (17, 12, 3, 17), (17, 12, 4, 17), (17, 12, 5, 17),
   (17, 12, 6, 17), (17, 12, 7, 17), (17, 12, 8, 17), (17, 12, 9, 17), (17, 12, 10, 17),
   (17, 12, 11, 13), (17, 13, 0, 13), (17, 13, 1, 13), (17, 13, 2, 13), (17, 13, 3, 13),
   (17, 13, 4, 13), (17, 13, 5, 13), (17, 13, 6, 13), (17, 13, 7, 13), (17, 13, 8, 13),
   (17, 13, 9, 13), (17, 13, 10, 13), (17, 13, 11, 13), (17, 13, 12, 9), (17, 14, 0, 9),
   (17, 14, 1, 9), (17, 14, 2, 9), (17, 14, 3, 9), (17, 14, 4, 9), (17, 14, 5, 9), (17, 14, 6, 9),
   (17, 14, 7, 9), (17, 14, 8, 9), (17, 14, 9, 9), (17, 14, 10, 9), (17, 14, 11, 9),
   (17, 14, 12, 8), (17, 14, 13, 5), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 2), (17, 15, 13, 2),
   (17, 15, 14, 1)]

theorem tableRppW_17_5_8_pass :
    ∀ e ∈ tableRppW_17_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 3/4`, `M = 128`. -/
def tableRppW_17_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 33), (17, 2, 1, 20), (17, 3, 0, 36), (17, 3, 1, 36), (17, 3, 2, 25),
   (17, 4, 0, 37), (17, 4, 1, 37), (17, 4, 2, 37), (17, 4, 3, 28), (17, 5, 0, 37), (17, 5, 1, 37),
   (17, 5, 2, 37), (17, 5, 3, 37), (17, 5, 4, 29), (17, 6, 0, 36), (17, 6, 1, 36), (17, 6, 2, 36),
   (17, 6, 3, 36), (17, 6, 4, 36), (17, 6, 5, 29), (17, 7, 0, 34), (17, 7, 1, 34), (17, 7, 2, 34),
   (17, 7, 3, 34), (17, 7, 4, 34), (17, 7, 5, 34), (17, 7, 6, 28), (17, 8, 0, 31), (17, 8, 1, 31),
   (17, 8, 2, 31), (17, 8, 3, 31), (17, 8, 4, 31), (17, 8, 5, 31), (17, 8, 6, 31), (17, 8, 7, 26),
   (17, 9, 0, 28), (17, 9, 1, 28), (17, 9, 2, 28), (17, 9, 3, 28), (17, 9, 4, 28), (17, 9, 5, 28),
   (17, 9, 6, 28), (17, 9, 7, 28), (17, 9, 8, 23), (17, 10, 0, 25), (17, 10, 1, 25),
   (17, 10, 2, 25), (17, 10, 3, 25), (17, 10, 4, 25), (17, 10, 5, 25), (17, 10, 6, 25),
   (17, 10, 7, 25), (17, 10, 8, 25), (17, 10, 9, 20), (17, 11, 0, 21), (17, 11, 1, 21),
   (17, 11, 2, 21), (17, 11, 3, 21), (17, 11, 4, 21), (17, 11, 5, 21), (17, 11, 6, 21),
   (17, 11, 7, 21), (17, 11, 8, 21), (17, 11, 9, 21), (17, 11, 10, 17), (17, 12, 0, 17),
   (17, 12, 1, 17), (17, 12, 2, 17), (17, 12, 3, 17), (17, 12, 4, 17), (17, 12, 5, 17),
   (17, 12, 6, 17), (17, 12, 7, 17), (17, 12, 8, 17), (17, 12, 9, 17), (17, 12, 10, 17),
   (17, 12, 11, 13), (17, 13, 0, 13), (17, 13, 1, 13), (17, 13, 2, 13), (17, 13, 3, 13),
   (17, 13, 4, 13), (17, 13, 5, 13), (17, 13, 6, 13), (17, 13, 7, 13), (17, 13, 8, 13),
   (17, 13, 9, 13), (17, 13, 10, 13), (17, 13, 11, 13), (17, 13, 12, 9), (17, 14, 0, 9),
   (17, 14, 1, 9), (17, 14, 2, 9), (17, 14, 3, 9), (17, 14, 4, 9), (17, 14, 5, 9), (17, 14, 6, 9),
   (17, 14, 7, 9), (17, 14, 8, 9), (17, 14, 9, 9), (17, 14, 10, 9), (17, 14, 11, 9),
   (17, 14, 12, 7), (17, 14, 13, 5), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 2), (17, 15, 13, 2),
   (17, 15, 14, 1)]

theorem tableRppW_17_3_4_pass :
    ∀ e ∈ tableRppW_17_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 7/8`, `M = 128`. -/
def tableRppW_17_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 33), (17, 2, 1, 20), (17, 3, 0, 35), (17, 3, 1, 35), (17, 3, 2, 25),
   (17, 4, 0, 37), (17, 4, 1, 37), (17, 4, 2, 37), (17, 4, 3, 27), (17, 5, 0, 36), (17, 5, 1, 36),
   (17, 5, 2, 36), (17, 5, 3, 36), (17, 5, 4, 29), (17, 6, 0, 35), (17, 6, 1, 35), (17, 6, 2, 35),
   (17, 6, 3, 35), (17, 6, 4, 35), (17, 6, 5, 28), (17, 7, 0, 33), (17, 7, 1, 33), (17, 7, 2, 33),
   (17, 7, 3, 33), (17, 7, 4, 33), (17, 7, 5, 33), (17, 7, 6, 27), (17, 8, 0, 31), (17, 8, 1, 31),
   (17, 8, 2, 31), (17, 8, 3, 31), (17, 8, 4, 31), (17, 8, 5, 31), (17, 8, 6, 31), (17, 8, 7, 25),
   (17, 9, 0, 28), (17, 9, 1, 28), (17, 9, 2, 28), (17, 9, 3, 28), (17, 9, 4, 28), (17, 9, 5, 28),
   (17, 9, 6, 28), (17, 9, 7, 28), (17, 9, 8, 23), (17, 10, 0, 24), (17, 10, 1, 24),
   (17, 10, 2, 24), (17, 10, 3, 24), (17, 10, 4, 24), (17, 10, 5, 24), (17, 10, 6, 24),
   (17, 10, 7, 24), (17, 10, 8, 24), (17, 10, 9, 20), (17, 11, 0, 21), (17, 11, 1, 21),
   (17, 11, 2, 21), (17, 11, 3, 21), (17, 11, 4, 21), (17, 11, 5, 21), (17, 11, 6, 21),
   (17, 11, 7, 21), (17, 11, 8, 21), (17, 11, 9, 21), (17, 11, 10, 16), (17, 12, 0, 17),
   (17, 12, 1, 17), (17, 12, 2, 17), (17, 12, 3, 17), (17, 12, 4, 17), (17, 12, 5, 17),
   (17, 12, 6, 17), (17, 12, 7, 17), (17, 12, 8, 17), (17, 12, 9, 17), (17, 12, 10, 17),
   (17, 12, 11, 13), (17, 13, 0, 12), (17, 13, 1, 12), (17, 13, 2, 12), (17, 13, 3, 12),
   (17, 13, 4, 12), (17, 13, 5, 12), (17, 13, 6, 12), (17, 13, 7, 12), (17, 13, 8, 12),
   (17, 13, 9, 12), (17, 13, 10, 12), (17, 13, 11, 12), (17, 13, 12, 9), (17, 14, 0, 8),
   (17, 14, 1, 8), (17, 14, 2, 8), (17, 14, 3, 8), (17, 14, 4, 8), (17, 14, 5, 8), (17, 14, 6, 8),
   (17, 14, 7, 8), (17, 14, 8, 8), (17, 14, 9, 8), (17, 14, 10, 8), (17, 14, 11, 8),
   (17, 14, 12, 7), (17, 14, 13, 4), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 2), (17, 15, 13, 2),
   (17, 15, 14, 0)]

theorem tableRppW_17_7_8_pass :
    ∀ e ∈ tableRppW_17_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 1/1`, `M = 128`. -/
def tableRppW_17_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 35), (17, 3, 1, 35), (17, 3, 2, 24),
   (17, 4, 0, 36), (17, 4, 1, 36), (17, 4, 2, 36), (17, 4, 3, 27), (17, 5, 0, 36), (17, 5, 1, 36),
   (17, 5, 2, 36), (17, 5, 3, 36), (17, 5, 4, 28), (17, 6, 0, 35), (17, 6, 1, 35), (17, 6, 2, 35),
   (17, 6, 3, 35), (17, 6, 4, 35), (17, 6, 5, 28), (17, 7, 0, 33), (17, 7, 1, 33), (17, 7, 2, 33),
   (17, 7, 3, 33), (17, 7, 4, 33), (17, 7, 5, 33), (17, 7, 6, 27), (17, 8, 0, 31), (17, 8, 1, 31),
   (17, 8, 2, 31), (17, 8, 3, 31), (17, 8, 4, 31), (17, 8, 5, 31), (17, 8, 6, 31), (17, 8, 7, 25),
   (17, 9, 0, 27), (17, 9, 1, 27), (17, 9, 2, 27), (17, 9, 3, 27), (17, 9, 4, 27), (17, 9, 5, 27),
   (17, 9, 6, 27), (17, 9, 7, 27), (17, 9, 8, 23), (17, 10, 0, 24), (17, 10, 1, 24),
   (17, 10, 2, 24), (17, 10, 3, 24), (17, 10, 4, 24), (17, 10, 5, 24), (17, 10, 6, 24),
   (17, 10, 7, 24), (17, 10, 8, 24), (17, 10, 9, 19), (17, 11, 0, 20), (17, 11, 1, 20),
   (17, 11, 2, 20), (17, 11, 3, 20), (17, 11, 4, 20), (17, 11, 5, 20), (17, 11, 6, 20),
   (17, 11, 7, 20), (17, 11, 8, 20), (17, 11, 9, 20), (17, 11, 10, 16), (17, 12, 0, 16),
   (17, 12, 1, 16), (17, 12, 2, 16), (17, 12, 3, 16), (17, 12, 4, 16), (17, 12, 5, 16),
   (17, 12, 6, 16), (17, 12, 7, 16), (17, 12, 8, 16), (17, 12, 9, 16), (17, 12, 10, 16),
   (17, 12, 11, 12), (17, 13, 0, 12), (17, 13, 1, 12), (17, 13, 2, 12), (17, 13, 3, 12),
   (17, 13, 4, 12), (17, 13, 5, 12), (17, 13, 6, 12), (17, 13, 7, 12), (17, 13, 8, 12),
   (17, 13, 9, 12), (17, 13, 10, 12), (17, 13, 11, 12), (17, 13, 12, 8), (17, 14, 0, 8),
   (17, 14, 1, 8), (17, 14, 2, 8), (17, 14, 3, 8), (17, 14, 4, 8), (17, 14, 5, 8), (17, 14, 6, 8),
   (17, 14, 7, 8), (17, 14, 8, 8), (17, 14, 9, 8), (17, 14, 10, 8), (17, 14, 11, 8),
   (17, 14, 12, 7), (17, 14, 13, 4), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 2), (17, 15, 13, 1),
   (17, 15, 14, 0)]

theorem tableRppW_17_1_1_pass :
    ∀ e ∈ tableRppW_17_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 9/8`, `M = 128`. -/
def tableRppW_17_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 35), (17, 3, 1, 35), (17, 3, 2, 24),
   (17, 4, 0, 36), (17, 4, 1, 36), (17, 4, 2, 36), (17, 4, 3, 27), (17, 5, 0, 36), (17, 5, 1, 36),
   (17, 5, 2, 36), (17, 5, 3, 36), (17, 5, 4, 28), (17, 6, 0, 35), (17, 6, 1, 35), (17, 6, 2, 35),
   (17, 6, 3, 35), (17, 6, 4, 35), (17, 6, 5, 28), (17, 7, 0, 33), (17, 7, 1, 33), (17, 7, 2, 33),
   (17, 7, 3, 33), (17, 7, 4, 33), (17, 7, 5, 33), (17, 7, 6, 27), (17, 8, 0, 30), (17, 8, 1, 30),
   (17, 8, 2, 30), (17, 8, 3, 30), (17, 8, 4, 30), (17, 8, 5, 30), (17, 8, 6, 30), (17, 8, 7, 25),
   (17, 9, 0, 27), (17, 9, 1, 27), (17, 9, 2, 27), (17, 9, 3, 27), (17, 9, 4, 27), (17, 9, 5, 27),
   (17, 9, 6, 27), (17, 9, 7, 27), (17, 9, 8, 22), (17, 10, 0, 24), (17, 10, 1, 24),
   (17, 10, 2, 24), (17, 10, 3, 24), (17, 10, 4, 24), (17, 10, 5, 24), (17, 10, 6, 24),
   (17, 10, 7, 24), (17, 10, 8, 24), (17, 10, 9, 19), (17, 11, 0, 20), (17, 11, 1, 20),
   (17, 11, 2, 20), (17, 11, 3, 20), (17, 11, 4, 20), (17, 11, 5, 20), (17, 11, 6, 20),
   (17, 11, 7, 20), (17, 11, 8, 20), (17, 11, 9, 20), (17, 11, 10, 16), (17, 12, 0, 16),
   (17, 12, 1, 16), (17, 12, 2, 16), (17, 12, 3, 16), (17, 12, 4, 16), (17, 12, 5, 16),
   (17, 12, 6, 16), (17, 12, 7, 16), (17, 12, 8, 16), (17, 12, 9, 16), (17, 12, 10, 16),
   (17, 12, 11, 12), (17, 13, 0, 12), (17, 13, 1, 12), (17, 13, 2, 12), (17, 13, 3, 12),
   (17, 13, 4, 12), (17, 13, 5, 12), (17, 13, 6, 12), (17, 13, 7, 12), (17, 13, 8, 12),
   (17, 13, 9, 12), (17, 13, 10, 12), (17, 13, 11, 12), (17, 13, 12, 8), (17, 14, 0, 8),
   (17, 14, 1, 8), (17, 14, 2, 8), (17, 14, 3, 8), (17, 14, 4, 8), (17, 14, 5, 8), (17, 14, 6, 8),
   (17, 14, 7, 8), (17, 14, 8, 8), (17, 14, 9, 8), (17, 14, 10, 8), (17, 14, 11, 8),
   (17, 14, 12, 7), (17, 14, 13, 4), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 2), (17, 15, 13, 1),
   (17, 15, 14, 0)]

theorem tableRppW_17_9_8_pass :
    ∀ e ∈ tableRppW_17_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 5/4`, `M = 128`. -/
def tableRppW_17_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 35), (17, 3, 1, 35), (17, 3, 2, 24),
   (17, 4, 0, 36), (17, 4, 1, 36), (17, 4, 2, 36), (17, 4, 3, 27), (17, 5, 0, 36), (17, 5, 1, 36),
   (17, 5, 2, 36), (17, 5, 3, 36), (17, 5, 4, 28), (17, 6, 0, 35), (17, 6, 1, 35), (17, 6, 2, 35),
   (17, 6, 3, 35), (17, 6, 4, 35), (17, 6, 5, 28), (17, 7, 0, 33), (17, 7, 1, 33), (17, 7, 2, 33),
   (17, 7, 3, 33), (17, 7, 4, 33), (17, 7, 5, 33), (17, 7, 6, 27), (17, 8, 0, 30), (17, 8, 1, 30),
   (17, 8, 2, 30), (17, 8, 3, 30), (17, 8, 4, 30), (17, 8, 5, 30), (17, 8, 6, 30), (17, 8, 7, 25),
   (17, 9, 0, 27), (17, 9, 1, 27), (17, 9, 2, 27), (17, 9, 3, 27), (17, 9, 4, 27), (17, 9, 5, 27),
   (17, 9, 6, 27), (17, 9, 7, 27), (17, 9, 8, 22), (17, 10, 0, 24), (17, 10, 1, 24),
   (17, 10, 2, 24), (17, 10, 3, 24), (17, 10, 4, 24), (17, 10, 5, 24), (17, 10, 6, 24),
   (17, 10, 7, 24), (17, 10, 8, 24), (17, 10, 9, 19), (17, 11, 0, 20), (17, 11, 1, 20),
   (17, 11, 2, 20), (17, 11, 3, 20), (17, 11, 4, 20), (17, 11, 5, 20), (17, 11, 6, 20),
   (17, 11, 7, 20), (17, 11, 8, 20), (17, 11, 9, 20), (17, 11, 10, 16), (17, 12, 0, 16),
   (17, 12, 1, 16), (17, 12, 2, 16), (17, 12, 3, 16), (17, 12, 4, 16), (17, 12, 5, 16),
   (17, 12, 6, 16), (17, 12, 7, 16), (17, 12, 8, 16), (17, 12, 9, 16), (17, 12, 10, 16),
   (17, 12, 11, 12), (17, 13, 0, 12), (17, 13, 1, 12), (17, 13, 2, 12), (17, 13, 3, 12),
   (17, 13, 4, 12), (17, 13, 5, 12), (17, 13, 6, 12), (17, 13, 7, 12), (17, 13, 8, 12),
   (17, 13, 9, 12), (17, 13, 10, 12), (17, 13, 11, 12), (17, 13, 12, 8), (17, 14, 0, 8),
   (17, 14, 1, 8), (17, 14, 2, 8), (17, 14, 3, 8), (17, 14, 4, 8), (17, 14, 5, 8), (17, 14, 6, 8),
   (17, 14, 7, 8), (17, 14, 8, 8), (17, 14, 9, 8), (17, 14, 10, 8), (17, 14, 11, 8),
   (17, 14, 12, 6), (17, 14, 13, 4), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 2), (17, 15, 13, 1),
   (17, 15, 14, 0)]

theorem tableRppW_17_5_4_pass :
    ∀ e ∈ tableRppW_17_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 11/8`, `M = 128`. -/
def tableRppW_17_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 35), (17, 3, 1, 35), (17, 3, 2, 24),
   (17, 4, 0, 36), (17, 4, 1, 36), (17, 4, 2, 36), (17, 4, 3, 27), (17, 5, 0, 36), (17, 5, 1, 36),
   (17, 5, 2, 36), (17, 5, 3, 36), (17, 5, 4, 28), (17, 6, 0, 34), (17, 6, 1, 34), (17, 6, 2, 34),
   (17, 6, 3, 34), (17, 6, 4, 34), (17, 6, 5, 28), (17, 7, 0, 32), (17, 7, 1, 32), (17, 7, 2, 32),
   (17, 7, 3, 32), (17, 7, 4, 32), (17, 7, 5, 32), (17, 7, 6, 26), (17, 8, 0, 30), (17, 8, 1, 30),
   (17, 8, 2, 30), (17, 8, 3, 30), (17, 8, 4, 30), (17, 8, 5, 30), (17, 8, 6, 30), (17, 8, 7, 24),
   (17, 9, 0, 27), (17, 9, 1, 27), (17, 9, 2, 27), (17, 9, 3, 27), (17, 9, 4, 27), (17, 9, 5, 27),
   (17, 9, 6, 27), (17, 9, 7, 27), (17, 9, 8, 22), (17, 10, 0, 23), (17, 10, 1, 23),
   (17, 10, 2, 23), (17, 10, 3, 23), (17, 10, 4, 23), (17, 10, 5, 23), (17, 10, 6, 23),
   (17, 10, 7, 23), (17, 10, 8, 23), (17, 10, 9, 19), (17, 11, 0, 20), (17, 11, 1, 20),
   (17, 11, 2, 20), (17, 11, 3, 20), (17, 11, 4, 20), (17, 11, 5, 20), (17, 11, 6, 20),
   (17, 11, 7, 20), (17, 11, 8, 20), (17, 11, 9, 20), (17, 11, 10, 15), (17, 12, 0, 16),
   (17, 12, 1, 16), (17, 12, 2, 16), (17, 12, 3, 16), (17, 12, 4, 16), (17, 12, 5, 16),
   (17, 12, 6, 16), (17, 12, 7, 16), (17, 12, 8, 16), (17, 12, 9, 16), (17, 12, 10, 16),
   (17, 12, 11, 12), (17, 13, 0, 12), (17, 13, 1, 12), (17, 13, 2, 12), (17, 13, 3, 12),
   (17, 13, 4, 12), (17, 13, 5, 12), (17, 13, 6, 12), (17, 13, 7, 12), (17, 13, 8, 12),
   (17, 13, 9, 12), (17, 13, 10, 12), (17, 13, 11, 12), (17, 13, 12, 8), (17, 14, 0, 8),
   (17, 14, 1, 8), (17, 14, 2, 8), (17, 14, 3, 8), (17, 14, 4, 8), (17, 14, 5, 8), (17, 14, 6, 8),
   (17, 14, 7, 8), (17, 14, 8, 8), (17, 14, 9, 8), (17, 14, 10, 8), (17, 14, 11, 8),
   (17, 14, 12, 6), (17, 14, 13, 4), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 2), (17, 15, 13, 1),
   (17, 15, 14, 0)]

theorem tableRppW_17_11_8_pass :
    ∀ e ∈ tableRppW_17_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 3/2`, `M = 128`. -/
def tableRppW_17_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 36), (17, 4, 1, 36), (17, 4, 2, 36), (17, 4, 3, 26), (17, 5, 0, 35), (17, 5, 1, 35),
   (17, 5, 2, 35), (17, 5, 3, 35), (17, 5, 4, 28), (17, 6, 0, 34), (17, 6, 1, 34), (17, 6, 2, 34),
   (17, 6, 3, 34), (17, 6, 4, 34), (17, 6, 5, 27), (17, 7, 0, 32), (17, 7, 1, 32), (17, 7, 2, 32),
   (17, 7, 3, 32), (17, 7, 4, 32), (17, 7, 5, 32), (17, 7, 6, 26), (17, 8, 0, 30), (17, 8, 1, 30),
   (17, 8, 2, 30), (17, 8, 3, 30), (17, 8, 4, 30), (17, 8, 5, 30), (17, 8, 6, 30), (17, 8, 7, 24),
   (17, 9, 0, 27), (17, 9, 1, 27), (17, 9, 2, 27), (17, 9, 3, 27), (17, 9, 4, 27), (17, 9, 5, 27),
   (17, 9, 6, 27), (17, 9, 7, 27), (17, 9, 8, 22), (17, 10, 0, 23), (17, 10, 1, 23),
   (17, 10, 2, 23), (17, 10, 3, 23), (17, 10, 4, 23), (17, 10, 5, 23), (17, 10, 6, 23),
   (17, 10, 7, 23), (17, 10, 8, 23), (17, 10, 9, 19), (17, 11, 0, 19), (17, 11, 1, 19),
   (17, 11, 2, 19), (17, 11, 3, 19), (17, 11, 4, 19), (17, 11, 5, 19), (17, 11, 6, 19),
   (17, 11, 7, 19), (17, 11, 8, 19), (17, 11, 9, 19), (17, 11, 10, 15), (17, 12, 0, 15),
   (17, 12, 1, 15), (17, 12, 2, 15), (17, 12, 3, 15), (17, 12, 4, 15), (17, 12, 5, 15),
   (17, 12, 6, 15), (17, 12, 7, 15), (17, 12, 8, 15), (17, 12, 9, 15), (17, 12, 10, 15),
   (17, 12, 11, 11), (17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11),
   (17, 13, 4, 11), (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11),
   (17, 13, 9, 11), (17, 13, 10, 11), (17, 13, 11, 11), (17, 13, 12, 7), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 6), (17, 14, 13, 3), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 2), (17, 15, 13, 1)]

theorem tableRppW_17_3_2_pass :
    ∀ e ∈ tableRppW_17_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 13/8`, `M = 128`. -/
def tableRppW_17_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 35), (17, 4, 1, 35), (17, 4, 2, 35), (17, 4, 3, 26), (17, 5, 0, 35), (17, 5, 1, 35),
   (17, 5, 2, 35), (17, 5, 3, 35), (17, 5, 4, 27), (17, 6, 0, 34), (17, 6, 1, 34), (17, 6, 2, 34),
   (17, 6, 3, 34), (17, 6, 4, 34), (17, 6, 5, 27), (17, 7, 0, 32), (17, 7, 1, 32), (17, 7, 2, 32),
   (17, 7, 3, 32), (17, 7, 4, 32), (17, 7, 5, 32), (17, 7, 6, 26), (17, 8, 0, 29), (17, 8, 1, 29),
   (17, 8, 2, 29), (17, 8, 3, 29), (17, 8, 4, 29), (17, 8, 5, 29), (17, 8, 6, 29), (17, 8, 7, 24),
   (17, 9, 0, 26), (17, 9, 1, 26), (17, 9, 2, 26), (17, 9, 3, 26), (17, 9, 4, 26), (17, 9, 5, 26),
   (17, 9, 6, 26), (17, 9, 7, 26), (17, 9, 8, 21), (17, 10, 0, 23), (17, 10, 1, 23),
   (17, 10, 2, 23), (17, 10, 3, 23), (17, 10, 4, 23), (17, 10, 5, 23), (17, 10, 6, 23),
   (17, 10, 7, 23), (17, 10, 8, 23), (17, 10, 9, 18), (17, 11, 0, 19), (17, 11, 1, 19),
   (17, 11, 2, 19), (17, 11, 3, 19), (17, 11, 4, 19), (17, 11, 5, 19), (17, 11, 6, 19),
   (17, 11, 7, 19), (17, 11, 8, 19), (17, 11, 9, 19), (17, 11, 10, 15), (17, 12, 0, 15),
   (17, 12, 1, 15), (17, 12, 2, 15), (17, 12, 3, 15), (17, 12, 4, 15), (17, 12, 5, 15),
   (17, 12, 6, 15), (17, 12, 7, 15), (17, 12, 8, 15), (17, 12, 9, 15), (17, 12, 10, 15),
   (17, 12, 11, 11), (17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11),
   (17, 13, 4, 11), (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11),
   (17, 13, 9, 11), (17, 13, 10, 11), (17, 13, 11, 11), (17, 13, 12, 7), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 6), (17, 14, 13, 3), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 1), (17, 15, 13, 1)]

theorem tableRppW_17_13_8_pass :
    ∀ e ∈ tableRppW_17_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 7/4`, `M = 128`. -/
def tableRppW_17_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 35), (17, 4, 1, 35), (17, 4, 2, 35), (17, 4, 3, 26), (17, 5, 0, 35), (17, 5, 1, 35),
   (17, 5, 2, 35), (17, 5, 3, 35), (17, 5, 4, 27), (17, 6, 0, 34), (17, 6, 1, 34), (17, 6, 2, 34),
   (17, 6, 3, 34), (17, 6, 4, 34), (17, 6, 5, 27), (17, 7, 0, 32), (17, 7, 1, 32), (17, 7, 2, 32),
   (17, 7, 3, 32), (17, 7, 4, 32), (17, 7, 5, 32), (17, 7, 6, 26), (17, 8, 0, 29), (17, 8, 1, 29),
   (17, 8, 2, 29), (17, 8, 3, 29), (17, 8, 4, 29), (17, 8, 5, 29), (17, 8, 6, 29), (17, 8, 7, 24),
   (17, 9, 0, 26), (17, 9, 1, 26), (17, 9, 2, 26), (17, 9, 3, 26), (17, 9, 4, 26), (17, 9, 5, 26),
   (17, 9, 6, 26), (17, 9, 7, 26), (17, 9, 8, 21), (17, 10, 0, 23), (17, 10, 1, 23),
   (17, 10, 2, 23), (17, 10, 3, 23), (17, 10, 4, 23), (17, 10, 5, 23), (17, 10, 6, 23),
   (17, 10, 7, 23), (17, 10, 8, 23), (17, 10, 9, 18), (17, 11, 0, 19), (17, 11, 1, 19),
   (17, 11, 2, 19), (17, 11, 3, 19), (17, 11, 4, 19), (17, 11, 5, 19), (17, 11, 6, 19),
   (17, 11, 7, 19), (17, 11, 8, 19), (17, 11, 9, 19), (17, 11, 10, 15), (17, 12, 0, 15),
   (17, 12, 1, 15), (17, 12, 2, 15), (17, 12, 3, 15), (17, 12, 4, 15), (17, 12, 5, 15),
   (17, 12, 6, 15), (17, 12, 7, 15), (17, 12, 8, 15), (17, 12, 9, 15), (17, 12, 10, 15),
   (17, 12, 11, 11), (17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11),
   (17, 13, 4, 11), (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11),
   (17, 13, 9, 11), (17, 13, 10, 11), (17, 13, 11, 11), (17, 13, 12, 7), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 6), (17, 14, 13, 3), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 1), (17, 15, 13, 1)]

theorem tableRppW_17_7_4_pass :
    ∀ e ∈ tableRppW_17_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 15/8`, `M = 128`. -/
def tableRppW_17_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 35), (17, 4, 1, 35), (17, 4, 2, 35), (17, 4, 3, 26), (17, 5, 0, 35), (17, 5, 1, 35),
   (17, 5, 2, 35), (17, 5, 3, 35), (17, 5, 4, 27), (17, 6, 0, 34), (17, 6, 1, 34), (17, 6, 2, 34),
   (17, 6, 3, 34), (17, 6, 4, 34), (17, 6, 5, 27), (17, 7, 0, 32), (17, 7, 1, 32), (17, 7, 2, 32),
   (17, 7, 3, 32), (17, 7, 4, 32), (17, 7, 5, 32), (17, 7, 6, 26), (17, 8, 0, 29), (17, 8, 1, 29),
   (17, 8, 2, 29), (17, 8, 3, 29), (17, 8, 4, 29), (17, 8, 5, 29), (17, 8, 6, 29), (17, 8, 7, 24),
   (17, 9, 0, 26), (17, 9, 1, 26), (17, 9, 2, 26), (17, 9, 3, 26), (17, 9, 4, 26), (17, 9, 5, 26),
   (17, 9, 6, 26), (17, 9, 7, 26), (17, 9, 8, 21), (17, 10, 0, 23), (17, 10, 1, 23),
   (17, 10, 2, 23), (17, 10, 3, 23), (17, 10, 4, 23), (17, 10, 5, 23), (17, 10, 6, 23),
   (17, 10, 7, 23), (17, 10, 8, 23), (17, 10, 9, 18), (17, 11, 0, 19), (17, 11, 1, 19),
   (17, 11, 2, 19), (17, 11, 3, 19), (17, 11, 4, 19), (17, 11, 5, 19), (17, 11, 6, 19),
   (17, 11, 7, 19), (17, 11, 8, 19), (17, 11, 9, 19), (17, 11, 10, 15), (17, 12, 0, 15),
   (17, 12, 1, 15), (17, 12, 2, 15), (17, 12, 3, 15), (17, 12, 4, 15), (17, 12, 5, 15),
   (17, 12, 6, 15), (17, 12, 7, 15), (17, 12, 8, 15), (17, 12, 9, 15), (17, 12, 10, 15),
   (17, 12, 11, 11), (17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11),
   (17, 13, 4, 11), (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11),
   (17, 13, 9, 11), (17, 13, 10, 11), (17, 13, 11, 11), (17, 13, 12, 7), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 6), (17, 14, 13, 3), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 1), (17, 15, 13, 1)]

theorem tableRppW_17_15_8_pass :
    ∀ e ∈ tableRppW_17_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 2/1`, `M = 128`. -/
def tableRppW_17_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 35), (17, 4, 1, 35), (17, 4, 2, 35), (17, 4, 3, 26), (17, 5, 0, 35), (17, 5, 1, 35),
   (17, 5, 2, 35), (17, 5, 3, 35), (17, 5, 4, 27), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 27), (17, 7, 0, 32), (17, 7, 1, 32), (17, 7, 2, 32),
   (17, 7, 3, 32), (17, 7, 4, 32), (17, 7, 5, 32), (17, 7, 6, 25), (17, 8, 0, 29), (17, 8, 1, 29),
   (17, 8, 2, 29), (17, 8, 3, 29), (17, 8, 4, 29), (17, 8, 5, 29), (17, 8, 6, 29), (17, 8, 7, 24),
   (17, 9, 0, 26), (17, 9, 1, 26), (17, 9, 2, 26), (17, 9, 3, 26), (17, 9, 4, 26), (17, 9, 5, 26),
   (17, 9, 6, 26), (17, 9, 7, 26), (17, 9, 8, 21), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 18), (17, 11, 0, 19), (17, 11, 1, 19),
   (17, 11, 2, 19), (17, 11, 3, 19), (17, 11, 4, 19), (17, 11, 5, 19), (17, 11, 6, 19),
   (17, 11, 7, 19), (17, 11, 8, 19), (17, 11, 9, 19), (17, 11, 10, 14), (17, 12, 0, 15),
   (17, 12, 1, 15), (17, 12, 2, 15), (17, 12, 3, 15), (17, 12, 4, 15), (17, 12, 5, 15),
   (17, 12, 6, 15), (17, 12, 7, 15), (17, 12, 8, 15), (17, 12, 9, 15), (17, 12, 10, 15),
   (17, 12, 11, 11), (17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11),
   (17, 13, 4, 11), (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11),
   (17, 13, 9, 11), (17, 13, 10, 11), (17, 13, 11, 11), (17, 13, 12, 7), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 6), (17, 14, 13, 3), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_2_1_pass :
    ∀ e ∈ tableRppW_17_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 17/8`, `M = 128`. -/
def tableRppW_17_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 35), (17, 4, 1, 35), (17, 4, 2, 35), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 27), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 25), (17, 8, 0, 29), (17, 8, 1, 29),
   (17, 8, 2, 29), (17, 8, 3, 29), (17, 8, 4, 29), (17, 8, 5, 29), (17, 8, 6, 29), (17, 8, 7, 23),
   (17, 9, 0, 26), (17, 9, 1, 26), (17, 9, 2, 26), (17, 9, 3, 26), (17, 9, 4, 26), (17, 9, 5, 26),
   (17, 9, 6, 26), (17, 9, 7, 26), (17, 9, 8, 21), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 18), (17, 11, 0, 19), (17, 11, 1, 19),
   (17, 11, 2, 19), (17, 11, 3, 19), (17, 11, 4, 19), (17, 11, 5, 19), (17, 11, 6, 19),
   (17, 11, 7, 19), (17, 11, 8, 19), (17, 11, 9, 19), (17, 11, 10, 14), (17, 12, 0, 15),
   (17, 12, 1, 15), (17, 12, 2, 15), (17, 12, 3, 15), (17, 12, 4, 15), (17, 12, 5, 15),
   (17, 12, 6, 15), (17, 12, 7, 15), (17, 12, 8, 15), (17, 12, 9, 15), (17, 12, 10, 15),
   (17, 12, 11, 11), (17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11),
   (17, 13, 4, 11), (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11),
   (17, 13, 9, 11), (17, 13, 10, 11), (17, 13, 11, 11), (17, 13, 12, 7), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 6), (17, 14, 13, 3), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 2), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_17_8_pass :
    ∀ e ∈ tableRppW_17_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 9/4`, `M = 128`. -/
def tableRppW_17_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 35), (17, 4, 1, 35), (17, 4, 2, 35), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 27), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 25), (17, 8, 0, 29), (17, 8, 1, 29),
   (17, 8, 2, 29), (17, 8, 3, 29), (17, 8, 4, 29), (17, 8, 5, 29), (17, 8, 6, 29), (17, 8, 7, 23),
   (17, 9, 0, 26), (17, 9, 1, 26), (17, 9, 2, 26), (17, 9, 3, 26), (17, 9, 4, 26), (17, 9, 5, 26),
   (17, 9, 6, 26), (17, 9, 7, 26), (17, 9, 8, 21), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 18), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 15),
   (17, 12, 1, 15), (17, 12, 2, 15), (17, 12, 3, 15), (17, 12, 4, 15), (17, 12, 5, 15),
   (17, 12, 6, 15), (17, 12, 7, 15), (17, 12, 8, 15), (17, 12, 9, 15), (17, 12, 10, 15),
   (17, 12, 11, 10), (17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11),
   (17, 13, 4, 11), (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11),
   (17, 13, 9, 11), (17, 13, 10, 11), (17, 13, 11, 11), (17, 13, 12, 7), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 5), (17, 14, 13, 3), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_9_4_pass :
    ∀ e ∈ tableRppW_17_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 19/8`, `M = 128`. -/
def tableRppW_17_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 26), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 25), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 23),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 11), (17, 13, 1, 11), (17, 13, 2, 11), (17, 13, 3, 11),
   (17, 13, 4, 11), (17, 13, 5, 11), (17, 13, 6, 11), (17, 13, 7, 11), (17, 13, 8, 11),
   (17, 13, 9, 11), (17, 13, 10, 11), (17, 13, 11, 11), (17, 13, 12, 6), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 5), (17, 14, 13, 3), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_19_8_pass :
    ∀ e ∈ tableRppW_17_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 5/2`, `M = 128`. -/
def tableRppW_17_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 26), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 25), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 23),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_5_2_pass :
    ∀ e ∈ tableRppW_17_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 21/8`, `M = 128`. -/
def tableRppW_17_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 26), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 25), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 23),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_21_8_pass :
    ∀ e ∈ tableRppW_17_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 43/16`, `M = 128`. -/
def tableRppW_17_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 26), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 25), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 23),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_43_16_pass :
    ∀ e ∈ tableRppW_17_43_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 11/4`, `M = 128`. -/
def tableRppW_17_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 26), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 25), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 23),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 7),
   (17, 14, 1, 7), (17, 14, 2, 7), (17, 14, 3, 7), (17, 14, 4, 7), (17, 14, 5, 7), (17, 14, 6, 7),
   (17, 14, 7, 7), (17, 14, 8, 7), (17, 14, 9, 7), (17, 14, 10, 7), (17, 14, 11, 7),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 2), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_11_4_pass :
    ∀ e ∈ tableRppW_17_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 45/16`, `M = 128`. -/
def tableRppW_17_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 26), (17, 6, 0, 33), (17, 6, 1, 33), (17, 6, 2, 33),
   (17, 6, 3, 33), (17, 6, 4, 33), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 25), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 23),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_45_16_pass :
    ∀ e ∈ tableRppW_17_45_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 23/8`, `M = 128`. -/
def tableRppW_17_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 34), (17, 3, 1, 34), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 26), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 26), (17, 7, 0, 31), (17, 7, 1, 31), (17, 7, 2, 31),
   (17, 7, 3, 31), (17, 7, 4, 31), (17, 7, 5, 31), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 23),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_23_8_pass :
    ∀ e ∈ tableRppW_17_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 47/16`, `M = 128`. -/
def tableRppW_17_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 34), (17, 5, 1, 34),
   (17, 5, 2, 34), (17, 5, 3, 34), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 26), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 22),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 22), (17, 10, 1, 22),
   (17, 10, 2, 22), (17, 10, 3, 22), (17, 10, 4, 22), (17, 10, 5, 22), (17, 10, 6, 22),
   (17, 10, 7, 22), (17, 10, 8, 22), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 14), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_47_16_pass :
    ∀ e ∈ tableRppW_17_47_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 3/1`, `M = 128`. -/
def tableRppW_17_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 22),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_3_1_pass :
    ∀ e ∈ tableRppW_17_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 49/16`, `M = 128`. -/
def tableRppW_17_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 22),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_49_16_pass :
    ∀ e ∈ tableRppW_17_49_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 25/8`, `M = 128`. -/
def tableRppW_17_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 22),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_25_8_pass :
    ∀ e ∈ tableRppW_17_25_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 51/16`, `M = 128`. -/
def tableRppW_17_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 22),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_51_16_pass :
    ∀ e ∈ tableRppW_17_51_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 13/4`, `M = 128`. -/
def tableRppW_17_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 22),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_13_4_pass :
    ∀ e ∈ tableRppW_17_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 53/16`, `M = 128`. -/
def tableRppW_17_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 22),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_53_16_pass :
    ∀ e ∈ tableRppW_17_53_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 27/8`, `M = 128`. -/
def tableRppW_17_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 28), (17, 8, 1, 28),
   (17, 8, 2, 28), (17, 8, 3, 28), (17, 8, 4, 28), (17, 8, 5, 28), (17, 8, 6, 28), (17, 8, 7, 22),
   (17, 9, 0, 25), (17, 9, 1, 25), (17, 9, 2, 25), (17, 9, 3, 25), (17, 9, 4, 25), (17, 9, 5, 25),
   (17, 9, 6, 25), (17, 9, 7, 25), (17, 9, 8, 20), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 17), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 1), (17, 15, 13, 0)]

theorem tableRppW_17_27_8_pass :
    ∀ e ∈ tableRppW_17_27_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 55/16`, `M = 128`. -/
def tableRppW_17_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 18), (17, 11, 1, 18),
   (17, 11, 2, 18), (17, 11, 3, 18), (17, 11, 4, 18), (17, 11, 5, 18), (17, 11, 6, 18),
   (17, 11, 7, 18), (17, 11, 8, 18), (17, 11, 9, 18), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 10), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 2), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_55_16_pass :
    ∀ e ∈ tableRppW_17_55_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 7/2`, `M = 128`. -/
def tableRppW_17_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_7_2_pass :
    ∀ e ∈ tableRppW_17_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 57/16`, `M = 128`. -/
def tableRppW_17_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_57_16_pass :
    ∀ e ∈ tableRppW_17_57_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 29/8`, `M = 128`. -/
def tableRppW_17_29_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_29_8_pass :
    ∀ e ∈ tableRppW_17_29_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((29 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 59/16`, `M = 128`. -/
def tableRppW_17_59_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_59_16_pass :
    ∀ e ∈ tableRppW_17_59_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((59 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 15/4`, `M = 128`. -/
def tableRppW_17_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_15_4_pass :
    ∀ e ∈ tableRppW_17_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 61/16`, `M = 128`. -/
def tableRppW_17_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_61_16_pass :
    ∀ e ∈ tableRppW_17_61_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 31/8`, `M = 128`. -/
def tableRppW_17_31_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 14),
   (17, 12, 1, 14), (17, 12, 2, 14), (17, 12, 3, 14), (17, 12, 4, 14), (17, 12, 5, 14),
   (17, 12, 6, 14), (17, 12, 7, 14), (17, 12, 8, 14), (17, 12, 9, 14), (17, 12, 10, 14),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 6), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_31_8_pass :
    ∀ e ∈ tableRppW_17_31_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 63/16`, `M = 128`. -/
def tableRppW_17_63_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 32), (17, 6, 1, 32), (17, 6, 2, 32),
   (17, 6, 3, 32), (17, 6, 4, 32), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 24), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 5), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_63_16_pass :
    ∀ e ∈ tableRppW_17_63_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((63 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 4/1`, `M = 128`. -/
def tableRppW_17_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 30), (17, 7, 1, 30), (17, 7, 2, 30),
   (17, 7, 3, 30), (17, 7, 4, 30), (17, 7, 5, 30), (17, 7, 6, 23), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 22),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 5), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_4_1_pass :
    ∀ e ∈ tableRppW_17_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 65/16`, `M = 128`. -/
def tableRppW_17_65_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29),
   (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29), (17, 7, 6, 23), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 21),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 5), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_65_16_pass :
    ∀ e ∈ tableRppW_17_65_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 33/8`, `M = 128`. -/
def tableRppW_17_33_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29),
   (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29), (17, 7, 6, 23), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 21),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 21), (17, 10, 1, 21),
   (17, 10, 2, 21), (17, 10, 3, 21), (17, 10, 4, 21), (17, 10, 5, 21), (17, 10, 6, 21),
   (17, 10, 7, 21), (17, 10, 8, 21), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 13), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 5), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 5), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 2),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0), (17, 15, 13, 0)]

theorem tableRppW_17_33_8_pass :
    ∀ e ∈ tableRppW_17_33_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 9/2`, `M = 128`. -/
def tableRppW_17_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29),
   (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29), (17, 7, 6, 23), (17, 8, 0, 27), (17, 8, 1, 27),
   (17, 8, 2, 27), (17, 8, 3, 27), (17, 8, 4, 27), (17, 8, 5, 27), (17, 8, 6, 27), (17, 8, 7, 21),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 19), (17, 10, 0, 20), (17, 10, 1, 20),
   (17, 10, 2, 20), (17, 10, 3, 20), (17, 10, 4, 20), (17, 10, 5, 20), (17, 10, 6, 20),
   (17, 10, 7, 20), (17, 10, 8, 20), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 12), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 9), (17, 13, 0, 10), (17, 13, 1, 10), (17, 13, 2, 10), (17, 13, 3, 10),
   (17, 13, 4, 10), (17, 13, 5, 10), (17, 13, 6, 10), (17, 13, 7, 10), (17, 13, 8, 10),
   (17, 13, 9, 10), (17, 13, 10, 10), (17, 13, 11, 10), (17, 13, 12, 5), (17, 14, 0, 6),
   (17, 14, 1, 6), (17, 14, 2, 6), (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6),
   (17, 14, 7, 6), (17, 14, 8, 6), (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6),
   (17, 14, 12, 4), (17, 14, 13, 2), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2), (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 1),
   (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 1), (17, 15, 12, 0)]

theorem tableRppW_17_9_2_pass :
    ∀ e ∈ tableRppW_17_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 5/1`, `M = 128`. -/
def tableRppW_17_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29),
   (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29), (17, 7, 6, 23), (17, 8, 0, 26), (17, 8, 1, 26),
   (17, 8, 2, 26), (17, 8, 3, 26), (17, 8, 4, 26), (17, 8, 5, 26), (17, 8, 6, 26), (17, 8, 7, 21),
   (17, 9, 0, 24), (17, 9, 1, 24), (17, 9, 2, 24), (17, 9, 3, 24), (17, 9, 4, 24), (17, 9, 5, 24),
   (17, 9, 6, 24), (17, 9, 7, 24), (17, 9, 8, 18), (17, 10, 0, 20), (17, 10, 1, 20),
   (17, 10, 2, 20), (17, 10, 3, 20), (17, 10, 4, 20), (17, 10, 5, 20), (17, 10, 6, 20),
   (17, 10, 7, 20), (17, 10, 8, 20), (17, 10, 9, 16), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 12), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 9), (17, 13, 0, 9), (17, 13, 1, 9), (17, 13, 2, 9), (17, 13, 3, 9), (17, 13, 4, 9),
   (17, 13, 5, 9), (17, 13, 6, 9), (17, 13, 7, 9), (17, 13, 8, 9), (17, 13, 9, 9), (17, 13, 10, 9),
   (17, 13, 11, 9), (17, 13, 12, 5), (17, 14, 0, 6), (17, 14, 1, 6), (17, 14, 2, 6),
   (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6), (17, 14, 7, 6), (17, 14, 8, 6),
   (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6), (17, 14, 12, 4), (17, 14, 13, 1),
   (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2), (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2),
   (17, 15, 6, 2), (17, 15, 7, 2), (17, 15, 8, 1), (17, 15, 9, 1), (17, 15, 10, 1),
   (17, 15, 11, 1), (17, 15, 12, 0)]

theorem tableRppW_17_5_1_pass :
    ∀ e ∈ tableRppW_17_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 11/2`, `M = 128`. -/
def tableRppW_17_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29),
   (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29), (17, 7, 6, 23), (17, 8, 0, 26), (17, 8, 1, 26),
   (17, 8, 2, 26), (17, 8, 3, 26), (17, 8, 4, 26), (17, 8, 5, 26), (17, 8, 6, 26), (17, 8, 7, 21),
   (17, 9, 0, 23), (17, 9, 1, 23), (17, 9, 2, 23), (17, 9, 3, 23), (17, 9, 4, 23), (17, 9, 5, 23),
   (17, 9, 6, 23), (17, 9, 7, 23), (17, 9, 8, 18), (17, 10, 0, 20), (17, 10, 1, 20),
   (17, 10, 2, 20), (17, 10, 3, 20), (17, 10, 4, 20), (17, 10, 5, 20), (17, 10, 6, 20),
   (17, 10, 7, 20), (17, 10, 8, 20), (17, 10, 9, 15), (17, 11, 0, 17), (17, 11, 1, 17),
   (17, 11, 2, 17), (17, 11, 3, 17), (17, 11, 4, 17), (17, 11, 5, 17), (17, 11, 6, 17),
   (17, 11, 7, 17), (17, 11, 8, 17), (17, 11, 9, 17), (17, 11, 10, 12), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 9), (17, 13, 0, 9), (17, 13, 1, 9), (17, 13, 2, 9), (17, 13, 3, 9), (17, 13, 4, 9),
   (17, 13, 5, 9), (17, 13, 6, 9), (17, 13, 7, 9), (17, 13, 8, 9), (17, 13, 9, 9), (17, 13, 10, 9),
   (17, 13, 11, 9), (17, 13, 12, 5), (17, 14, 0, 6), (17, 14, 1, 6), (17, 14, 2, 6),
   (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6), (17, 14, 7, 6), (17, 14, 8, 6),
   (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6), (17, 14, 12, 4), (17, 14, 13, 1),
   (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2), (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2),
   (17, 15, 6, 2), (17, 15, 7, 1), (17, 15, 8, 1), (17, 15, 9, 1), (17, 15, 10, 1),
   (17, 15, 11, 1), (17, 15, 12, 0)]

theorem tableRppW_17_11_2_pass :
    ∀ e ∈ tableRppW_17_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 6/1`, `M = 128`. -/
def tableRppW_17_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29),
   (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29), (17, 7, 6, 23), (17, 8, 0, 26), (17, 8, 1, 26),
   (17, 8, 2, 26), (17, 8, 3, 26), (17, 8, 4, 26), (17, 8, 5, 26), (17, 8, 6, 26), (17, 8, 7, 21),
   (17, 9, 0, 23), (17, 9, 1, 23), (17, 9, 2, 23), (17, 9, 3, 23), (17, 9, 4, 23), (17, 9, 5, 23),
   (17, 9, 6, 23), (17, 9, 7, 23), (17, 9, 8, 18), (17, 10, 0, 20), (17, 10, 1, 20),
   (17, 10, 2, 20), (17, 10, 3, 20), (17, 10, 4, 20), (17, 10, 5, 20), (17, 10, 6, 20),
   (17, 10, 7, 20), (17, 10, 8, 20), (17, 10, 9, 15), (17, 11, 0, 16), (17, 11, 1, 16),
   (17, 11, 2, 16), (17, 11, 3, 16), (17, 11, 4, 16), (17, 11, 5, 16), (17, 11, 6, 16),
   (17, 11, 7, 16), (17, 11, 8, 16), (17, 11, 9, 16), (17, 11, 10, 12), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 8), (17, 13, 0, 9), (17, 13, 1, 9), (17, 13, 2, 9), (17, 13, 3, 9), (17, 13, 4, 9),
   (17, 13, 5, 9), (17, 13, 6, 9), (17, 13, 7, 9), (17, 13, 8, 9), (17, 13, 9, 9), (17, 13, 10, 9),
   (17, 13, 11, 9), (17, 13, 12, 5), (17, 14, 0, 6), (17, 14, 1, 6), (17, 14, 2, 6),
   (17, 14, 3, 6), (17, 14, 4, 6), (17, 14, 5, 6), (17, 14, 6, 6), (17, 14, 7, 6), (17, 14, 8, 6),
   (17, 14, 9, 6), (17, 14, 10, 6), (17, 14, 11, 6), (17, 14, 12, 4), (17, 14, 13, 1),
   (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2), (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 2),
   (17, 15, 6, 1), (17, 15, 7, 1), (17, 15, 8, 1), (17, 15, 9, 1), (17, 15, 10, 1),
   (17, 15, 11, 0), (17, 15, 12, 0)]

theorem tableRppW_17_6_1_pass :
    ∀ e ∈ tableRppW_17_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 7/1`, `M = 128`. -/
def tableRppW_17_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29),
   (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29), (17, 7, 6, 23), (17, 8, 0, 26), (17, 8, 1, 26),
   (17, 8, 2, 26), (17, 8, 3, 26), (17, 8, 4, 26), (17, 8, 5, 26), (17, 8, 6, 26), (17, 8, 7, 21),
   (17, 9, 0, 23), (17, 9, 1, 23), (17, 9, 2, 23), (17, 9, 3, 23), (17, 9, 4, 23), (17, 9, 5, 23),
   (17, 9, 6, 23), (17, 9, 7, 23), (17, 9, 8, 18), (17, 10, 0, 20), (17, 10, 1, 20),
   (17, 10, 2, 20), (17, 10, 3, 20), (17, 10, 4, 20), (17, 10, 5, 20), (17, 10, 6, 20),
   (17, 10, 7, 20), (17, 10, 8, 20), (17, 10, 9, 15), (17, 11, 0, 16), (17, 11, 1, 16),
   (17, 11, 2, 16), (17, 11, 3, 16), (17, 11, 4, 16), (17, 11, 5, 16), (17, 11, 6, 16),
   (17, 11, 7, 16), (17, 11, 8, 16), (17, 11, 9, 16), (17, 11, 10, 12), (17, 12, 0, 13),
   (17, 12, 1, 13), (17, 12, 2, 13), (17, 12, 3, 13), (17, 12, 4, 13), (17, 12, 5, 13),
   (17, 12, 6, 13), (17, 12, 7, 13), (17, 12, 8, 13), (17, 12, 9, 13), (17, 12, 10, 13),
   (17, 12, 11, 8), (17, 13, 0, 9), (17, 13, 1, 9), (17, 13, 2, 9), (17, 13, 3, 9), (17, 13, 4, 9),
   (17, 13, 5, 9), (17, 13, 6, 9), (17, 13, 7, 9), (17, 13, 8, 9), (17, 13, 9, 9), (17, 13, 10, 9),
   (17, 13, 11, 9), (17, 13, 12, 5), (17, 14, 0, 5), (17, 14, 1, 5), (17, 14, 2, 5),
   (17, 14, 3, 5), (17, 14, 4, 5), (17, 14, 5, 5), (17, 14, 6, 5), (17, 14, 7, 5), (17, 14, 8, 5),
   (17, 14, 9, 5), (17, 14, 10, 5), (17, 14, 11, 5), (17, 14, 12, 4), (17, 14, 13, 1),
   (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2), (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 1),
   (17, 15, 6, 1), (17, 15, 7, 1), (17, 15, 8, 1), (17, 15, 9, 1), (17, 15, 10, 1),
   (17, 15, 11, 0), (17, 15, 12, 0)]

theorem tableRppW_17_7_1_pass :
    ∀ e ∈ tableRppW_17_7_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 17`, `W_hi = 9/1`, `M = 128`. -/
def tableRppW_17_9_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 32), (17, 2, 1, 20), (17, 3, 0, 33), (17, 3, 1, 33), (17, 3, 2, 24),
   (17, 4, 0, 34), (17, 4, 1, 34), (17, 4, 2, 34), (17, 4, 3, 25), (17, 5, 0, 33), (17, 5, 1, 33),
   (17, 5, 2, 33), (17, 5, 3, 33), (17, 5, 4, 26), (17, 6, 0, 31), (17, 6, 1, 31), (17, 6, 2, 31),
   (17, 6, 3, 31), (17, 6, 4, 31), (17, 6, 5, 25), (17, 7, 0, 29), (17, 7, 1, 29), (17, 7, 2, 29),
   (17, 7, 3, 29), (17, 7, 4, 29), (17, 7, 5, 29), (17, 7, 6, 23), (17, 8, 0, 26), (17, 8, 1, 26),
   (17, 8, 2, 26), (17, 8, 3, 26), (17, 8, 4, 26), (17, 8, 5, 26), (17, 8, 6, 26), (17, 8, 7, 21),
   (17, 9, 0, 23), (17, 9, 1, 23), (17, 9, 2, 23), (17, 9, 3, 23), (17, 9, 4, 23), (17, 9, 5, 23),
   (17, 9, 6, 23), (17, 9, 7, 23), (17, 9, 8, 18), (17, 10, 0, 20), (17, 10, 1, 20),
   (17, 10, 2, 20), (17, 10, 3, 20), (17, 10, 4, 20), (17, 10, 5, 20), (17, 10, 6, 20),
   (17, 10, 7, 20), (17, 10, 8, 20), (17, 10, 9, 15), (17, 11, 0, 16), (17, 11, 1, 16),
   (17, 11, 2, 16), (17, 11, 3, 16), (17, 11, 4, 16), (17, 11, 5, 16), (17, 11, 6, 16),
   (17, 11, 7, 16), (17, 11, 8, 16), (17, 11, 9, 16), (17, 11, 10, 12), (17, 12, 0, 12),
   (17, 12, 1, 12), (17, 12, 2, 12), (17, 12, 3, 12), (17, 12, 4, 12), (17, 12, 5, 12),
   (17, 12, 6, 12), (17, 12, 7, 12), (17, 12, 8, 12), (17, 12, 9, 12), (17, 12, 10, 12),
   (17, 12, 11, 8), (17, 13, 0, 9), (17, 13, 1, 9), (17, 13, 2, 9), (17, 13, 3, 9), (17, 13, 4, 9),
   (17, 13, 5, 9), (17, 13, 6, 9), (17, 13, 7, 9), (17, 13, 8, 9), (17, 13, 9, 9), (17, 13, 10, 9),
   (17, 13, 11, 9), (17, 13, 12, 4), (17, 14, 0, 5), (17, 14, 1, 5), (17, 14, 2, 5),
   (17, 14, 3, 5), (17, 14, 4, 5), (17, 14, 5, 5), (17, 14, 6, 5), (17, 14, 7, 5), (17, 14, 8, 5),
   (17, 14, 9, 5), (17, 14, 10, 5), (17, 14, 11, 5), (17, 14, 12, 4), (17, 14, 13, 1),
   (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2), (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 1),
   (17, 15, 6, 1), (17, 15, 7, 1), (17, 15, 8, 1), (17, 15, 9, 1), (17, 15, 10, 1),
   (17, 15, 11, 0), (17, 15, 12, 0)]

theorem tableRppW_17_9_1_pass :
    ∀ e ∈ tableRppW_17_9_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_17_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 18`) -/

def certRowsW_18_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 40), (18, 4, 1, 40), (18, 4, 2, 40), (18, 5, 4, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_5_8_c0_pass :
    ∀ e ∈ certRowsW_18_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_18_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_5_8_c1_pass :
    ∀ e ∈ certRowsW_18_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_18_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 35), (18, 3, 2, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_4_c0_pass :
    ∀ e ∈ certRowsW_18_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_18_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 40), (18, 5, 1, 40), (18, 5, 2, 40), (18, 5, 3, 40), (18, 6, 0, 39), (18, 6, 1, 39),
   (18, 6, 2, 39), (18, 6, 3, 39), (18, 6, 4, 39), (18, 6, 5, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_4_c1_pass :
    ∀ e ∈ certRowsW_18_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_18_3_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 6, 31), (18, 8, 0, 35), (18, 8, 1, 35), (18, 8, 2, 35), (18, 8, 3, 35), (18, 8, 4, 35),
   (18, 8, 5, 35), (18, 8, 6, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_4_c2_pass :
    ∀ e ∈ certRowsW_18_3_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_4_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_18_3_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 8, 27), (18, 10, 0, 29), (18, 10, 1, 29), (18, 10, 2, 29), (18, 10, 3, 29),
   (18, 10, 4, 29), (18, 10, 5, 29), (18, 10, 6, 29), (18, 10, 7, 29), (18, 10, 8, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_4_c3_pass :
    ∀ e ∈ certRowsW_18_3_4_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_4_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_18_3_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 10, 21), (18, 14, 0, 13), (18, 14, 1, 13), (18, 14, 2, 13), (18, 14, 3, 13),
   (18, 14, 4, 13), (18, 14, 5, 13), (18, 14, 6, 13), (18, 14, 7, 13), (18, 14, 8, 13),
   (18, 14, 9, 13), (18, 14, 10, 13), (18, 14, 11, 13), (18, 14, 12, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_4_c4_pass :
    ∀ e ∈ certRowsW_18_3_4_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_4_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_18_3_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 9), (18, 15, 1, 9), (18, 15, 2, 9), (18, 15, 3, 9), (18, 15, 4, 9), (18, 15, 5, 9),
   (18, 15, 6, 9), (18, 15, 7, 9), (18, 15, 8, 9), (18, 15, 9, 9), (18, 15, 10, 9),
   (18, 15, 11, 9), (18, 15, 12, 9), (18, 15, 14, 5), (18, 16, 15, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_4_c5_pass :
    ∀ e ∈ certRowsW_18_3_4_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_4_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_18_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 38), (18, 3, 1, 38), (18, 4, 3, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_7_8_c0_pass :
    ∀ e ∈ certRowsW_18_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_18_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 32), (18, 9, 1, 32), (18, 9, 2, 32), (18, 9, 3, 32), (18, 9, 4, 32), (18, 9, 5, 32),
   (18, 9, 6, 32), (18, 9, 7, 32), (18, 10, 9, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_7_8_c1_pass :
    ∀ e ∈ certRowsW_18_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_18_7_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 25), (18, 11, 1, 25), (18, 11, 2, 25), (18, 11, 3, 25), (18, 11, 4, 25),
   (18, 11, 5, 25), (18, 11, 6, 25), (18, 11, 7, 25), (18, 11, 8, 25), (18, 11, 9, 25),
   (18, 12, 11, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_7_8_c2_pass :
    ∀ e ∈ certRowsW_18_7_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_8_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_18_7_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 17), (18, 13, 1, 17), (18, 13, 2, 17), (18, 13, 3, 17), (18, 13, 4, 17),
   (18, 13, 5, 17), (18, 13, 6, 17), (18, 13, 7, 17), (18, 13, 8, 17), (18, 13, 9, 17),
   (18, 13, 10, 17), (18, 13, 11, 17), (18, 14, 13, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_7_8_c3_pass :
    ∀ e ∈ certRowsW_18_7_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_8_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_18_7_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 14, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_7_8_c4_pass :
    ∀ e ∈ certRowsW_18_7_8_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_8_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_18_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 37), (18, 7, 1, 37), (18, 7, 2, 37), (18, 7, 3, 37), (18, 7, 4, 37), (18, 7, 5, 37),
   (18, 8, 7, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_1_1_c0_pass :
    ∀ e ∈ certRowsW_18_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_18_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 21), (18, 12, 1, 21), (18, 12, 2, 21), (18, 12, 3, 21), (18, 12, 4, 21),
   (18, 12, 5, 21), (18, 12, 6, 21), (18, 12, 7, 21), (18, 12, 8, 21), (18, 12, 9, 21),
   (18, 12, 10, 21), (18, 13, 12, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_1_1_c1_pass :
    ∀ e ∈ certRowsW_18_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_18_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 39), (18, 4, 1, 39), (18, 4, 2, 39), (18, 5, 4, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_8_c0_pass :
    ∀ e ∈ certRowsW_18_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_18_9_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_8_c1_pass :
    ∀ e ∈ certRowsW_18_9_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_8_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_18_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 39), (18, 5, 1, 39), (18, 5, 2, 39), (18, 5, 3, 39), (18, 6, 5, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_5_4_c0_pass :
    ∀ e ∈ certRowsW_18_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_18_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 28), (18, 10, 1, 28), (18, 10, 2, 28), (18, 10, 3, 28), (18, 10, 4, 28),
   (18, 10, 5, 28), (18, 10, 6, 28), (18, 10, 7, 28), (18, 10, 8, 28), (18, 11, 10, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_5_4_c1_pass :
    ∀ e ∈ certRowsW_18_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 38), (18, 6, 1, 38), (18, 6, 2, 38), (18, 6, 3, 38), (18, 6, 4, 38), (18, 7, 6, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_11_8_c0_pass :
    ∀ e ∈ certRowsW_18_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_18_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 34), (18, 8, 1, 34), (18, 8, 2, 34), (18, 8, 3, 34), (18, 8, 4, 34), (18, 8, 5, 34),
   (18, 8, 6, 34), (18, 9, 0, 31), (18, 9, 1, 31), (18, 9, 2, 31), (18, 9, 3, 31), (18, 9, 4, 31),
   (18, 9, 5, 31), (18, 9, 6, 31), (18, 9, 7, 31), (18, 9, 8, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_11_8_c1_pass :
    ∀ e ∈ certRowsW_18_11_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_18_11_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 9, 23), (18, 14, 0, 12), (18, 14, 1, 12), (18, 14, 2, 12), (18, 14, 3, 12),
   (18, 14, 4, 12), (18, 14, 5, 12), (18, 14, 6, 12), (18, 14, 7, 12), (18, 14, 8, 12),
   (18, 14, 9, 12), (18, 14, 10, 12), (18, 14, 11, 12), (18, 14, 12, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_11_8_c2_pass :
    ∀ e ∈ certRowsW_18_11_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_8_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_18_11_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 8), (18, 15, 1, 8), (18, 15, 2, 8), (18, 15, 3, 8), (18, 15, 4, 8), (18, 15, 5, 8),
   (18, 15, 6, 8), (18, 15, 7, 8), (18, 15, 8, 8), (18, 15, 9, 8), (18, 15, 10, 8),
   (18, 15, 11, 8), (18, 15, 12, 8), (18, 15, 14, 4), (18, 16, 15, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_11_8_c3_pass :
    ∀ e ∈ certRowsW_18_11_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_8_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_18_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 37), (18, 3, 1, 37), (18, 4, 3, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_2_c0_pass :
    ∀ e ∈ certRowsW_18_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_18_3_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 36), (18, 7, 1, 36), (18, 7, 2, 36), (18, 7, 3, 36), (18, 7, 4, 36), (18, 7, 5, 36),
   (18, 8, 7, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_2_c1_pass :
    ∀ e ∈ certRowsW_18_3_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_2_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_18_3_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 24), (18, 11, 1, 24), (18, 11, 2, 24), (18, 11, 3, 24), (18, 11, 4, 24),
   (18, 11, 5, 24), (18, 11, 6, 24), (18, 11, 7, 24), (18, 11, 8, 24), (18, 11, 9, 24),
   (18, 12, 0, 20), (18, 12, 1, 20), (18, 12, 2, 20), (18, 12, 3, 20), (18, 12, 4, 20),
   (18, 12, 5, 20), (18, 12, 6, 20), (18, 12, 7, 20), (18, 12, 8, 20), (18, 12, 9, 20),
   (18, 12, 10, 20), (18, 12, 11, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_2_c2_pass :
    ∀ e ∈ certRowsW_18_3_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_2_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_18_3_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 16), (18, 13, 1, 16), (18, 13, 2, 16), (18, 13, 3, 16), (18, 13, 4, 16),
   (18, 13, 5, 16), (18, 13, 6, 16), (18, 13, 7, 16), (18, 13, 8, 16), (18, 13, 9, 16),
   (18, 13, 10, 16), (18, 13, 11, 16), (18, 13, 12, 12), (18, 14, 13, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_2_c3_pass :
    ∀ e ∈ certRowsW_18_3_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_2_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_18_3_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 13, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_3_2_c4_pass :
    ∀ e ∈ certRowsW_18_3_2_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_3_2_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_18_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 38), (18, 4, 1, 38), (18, 4, 2, 38), (18, 5, 4, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_15_8_c0_pass :
    ∀ e ∈ certRowsW_18_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 27), (18, 10, 1, 27), (18, 10, 2, 27), (18, 10, 3, 27), (18, 10, 4, 27),
   (18, 10, 5, 27), (18, 10, 6, 27), (18, 10, 7, 27), (18, 10, 8, 27), (18, 11, 10, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_15_8_c1_pass :
    ∀ e ∈ certRowsW_18_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 14, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_15_8_c2_pass :
    ∀ e ∈ certRowsW_18_15_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_18_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 38), (18, 5, 1, 38), (18, 5, 2, 38), (18, 5, 3, 38), (18, 6, 0, 37), (18, 6, 1, 37),
   (18, 6, 2, 37), (18, 6, 3, 37), (18, 6, 4, 37), (18, 6, 5, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_2_1_c0_pass :
    ∀ e ∈ certRowsW_18_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 6, 29), (18, 8, 0, 33), (18, 8, 1, 33), (18, 8, 2, 33), (18, 8, 3, 33), (18, 8, 4, 33),
   (18, 8, 5, 33), (18, 8, 6, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_2_1_c1_pass :
    ∀ e ∈ certRowsW_18_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 8, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_2_1_c2_pass :
    ∀ e ∈ certRowsW_18_2_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_18_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 30), (18, 9, 1, 30), (18, 9, 2, 30), (18, 9, 3, 30), (18, 9, 4, 30), (18, 9, 5, 30),
   (18, 9, 6, 30), (18, 9, 7, 30), (18, 10, 9, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_17_8_c0_pass :
    ∀ e ∈ certRowsW_18_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 13, 6), (18, 16, 12, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_17_8_c1_pass :
    ∀ e ∈ certRowsW_18_17_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_18_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 35), (18, 7, 1, 35), (18, 7, 2, 35), (18, 7, 3, 35), (18, 7, 4, 35), (18, 7, 5, 35),
   (18, 8, 7, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_4_c0_pass :
    ∀ e ∈ certRowsW_18_9_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 23), (18, 11, 1, 23), (18, 11, 2, 23), (18, 11, 3, 23), (18, 11, 4, 23),
   (18, 11, 5, 23), (18, 11, 6, 23), (18, 11, 7, 23), (18, 11, 8, 23), (18, 11, 9, 23),
   (18, 12, 11, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_4_c1_pass :
    ∀ e ∈ certRowsW_18_9_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_18_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 19), (18, 12, 1, 19), (18, 12, 2, 19), (18, 12, 3, 19), (18, 12, 4, 19),
   (18, 12, 5, 19), (18, 12, 6, 19), (18, 12, 7, 19), (18, 12, 8, 19), (18, 12, 9, 19),
   (18, 12, 10, 19), (18, 13, 12, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_19_8_c0_pass :
    ∀ e ∈ certRowsW_18_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_18_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15), (18, 13, 4, 15),
   (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15), (18, 13, 9, 15),
   (18, 13, 10, 15), (18, 13, 11, 15), (18, 14, 0, 11), (18, 14, 1, 11), (18, 14, 2, 11),
   (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11), (18, 14, 6, 11), (18, 14, 7, 11),
   (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11), (18, 14, 11, 11), (18, 14, 12, 11),
   (18, 14, 13, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_5_2_c0_pass :
    ∀ e ∈ certRowsW_18_5_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 14, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_5_2_c1_pass :
    ∀ e ∈ certRowsW_18_5_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_18_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 11, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_43_16_c0_pass :
    ∀ e ∈ certRowsW_18_43_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 43 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_18_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 5, 4, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_11_4_c0_pass :
    ∀ e ∈ certRowsW_18_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 7), (18, 15, 1, 7), (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7),
   (18, 15, 6, 7), (18, 15, 7, 7), (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7),
   (18, 15, 11, 7), (18, 15, 12, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_11_4_c1_pass :
    ∀ e ∈ certRowsW_18_11_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_18_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 37), (18, 5, 1, 37), (18, 5, 2, 37), (18, 5, 3, 37), (18, 6, 5, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_45_16_c0_pass :
    ∀ e ∈ certRowsW_18_45_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 45 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 26), (18, 10, 1, 26), (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26),
   (18, 10, 5, 26), (18, 10, 6, 26), (18, 10, 7, 26), (18, 10, 8, 26), (18, 11, 10, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_45_16_c1_pass :
    ∀ e ∈ certRowsW_18_45_16_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 45 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_18_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 32), (18, 8, 1, 32), (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32),
   (18, 8, 6, 32), (18, 9, 8, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_23_8_c0_pass :
    ∀ e ∈ certRowsW_18_23_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_18_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36), (18, 6, 3, 36), (18, 6, 4, 36), (18, 7, 6, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_47_16_c0_pass :
    ∀ e ∈ certRowsW_18_47_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 47 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_18_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 10, 9, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_49_16_c0_pass :
    ∀ e ∈ certRowsW_18_49_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 49 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_18_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34), (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34),
   (18, 8, 7, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_13_4_c0_pass :
    ∀ e ∈ certRowsW_18_13_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_18_53_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 10, 2), (18, 16, 13, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_53_16_c0_pass :
    ∀ e ∈ certRowsW_18_53_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 53 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_53_16_c0 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_18_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 22), (18, 11, 1, 22), (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22),
   (18, 11, 5, 22), (18, 11, 6, 22), (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22),
   (18, 12, 11, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_27_8_c0_pass :
    ∀ e ∈ certRowsW_18_27_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 27 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_18_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 18), (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18),
   (18, 12, 5, 18), (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18),
   (18, 12, 10, 18), (18, 13, 12, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_15_4_c0_pass :
    ∀ e ∈ certRowsW_18_15_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_18_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35), (18, 6, 3, 35), (18, 6, 4, 35), (18, 7, 6, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_4_1_c0_pass :
    ∀ e ∈ certRowsW_18_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_18_4_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 9, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_4_1_c1_pass :
    ∀ e ∈ certRowsW_18_4_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_4_1_c1 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_18_65_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 31), (18, 8, 1, 31), (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31),
   (18, 8, 6, 31), (18, 9, 8, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_65_16_c0_pass :
    ∀ e ∈ certRowsW_18_65_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 65 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_65_16_c0 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_18_65_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14), (18, 13, 4, 14),
   (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14), (18, 13, 9, 14),
   (18, 13, 10, 14), (18, 13, 11, 14), (18, 14, 13, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_65_16_c1_pass :
    ∀ e ∈ certRowsW_18_65_16_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 65 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_65_16_c1 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_18_65_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 14, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_65_16_c2_pass :
    ∀ e ∈ certRowsW_18_65_16_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 65 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_65_16_c2 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_18_33_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 10, 0, 25), (18, 10, 1, 25), (18, 10, 2, 25),
   (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25), (18, 10, 7, 25),
   (18, 10, 8, 25), (18, 10, 9, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_33_8_c0_pass :
    ∀ e ∈ certRowsW_18_33_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_8_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_18_33_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 10, 17), (18, 15, 13, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_33_8_c1_pass :
    ∀ e ∈ certRowsW_18_33_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_33_8_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_18_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33), (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33),
   (18, 8, 7, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_2_c0_pass :
    ∀ e ∈ certRowsW_18_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_18_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 10), (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10),
   (18, 14, 5, 10), (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10),
   (18, 14, 10, 10), (18, 14, 11, 10), (18, 14, 12, 10), (18, 15, 14, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_2_c1_pass :
    ∀ e ∈ certRowsW_18_9_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_18_9_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 8, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_2_c2_pass :
    ∀ e ∈ certRowsW_18_9_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_18_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 21), (18, 11, 1, 21), (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21),
   (18, 11, 5, 21), (18, 11, 6, 21), (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21),
   (18, 12, 11, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_5_1_c0_pass :
    ∀ e ∈ certRowsW_18_5_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_18_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 8, 0, 30), (18, 8, 1, 30), (18, 8, 2, 30), (18, 8, 3, 30), (18, 8, 4, 30), (18, 8, 5, 30),
   (18, 8, 6, 30), (18, 9, 8, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_11_2_c0_pass :
    ∀ e ∈ certRowsW_18_11_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 7, 2), (18, 16, 12, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_11_2_c1_pass :
    ∀ e ∈ certRowsW_18_11_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_18_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 10, 0, 24), (18, 10, 1, 24), (18, 10, 2, 24), (18, 10, 3, 24), (18, 10, 4, 24),
   (18, 10, 5, 24), (18, 10, 6, 24), (18, 10, 7, 24), (18, 10, 8, 24), (18, 11, 10, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_6_1_c0_pass :
    ∀ e ∈ certRowsW_18_6_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 12, 0, 17), (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17),
   (18, 12, 5, 17), (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17),
   (18, 12, 10, 17), (18, 13, 12, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_6_1_c1_pass :
    ∀ e ∈ certRowsW_18_6_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 6), (18, 15, 1, 6), (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6),
   (18, 15, 6, 6), (18, 15, 7, 6), (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6),
   (18, 15, 11, 6), (18, 15, 12, 6), (18, 16, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_6_1_c2_pass :
    ∀ e ∈ certRowsW_18_6_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 13), (18, 13, 1, 13), (18, 13, 2, 13), (18, 13, 3, 13), (18, 13, 4, 13),
   (18, 13, 5, 13), (18, 13, 6, 13), (18, 13, 7, 13), (18, 13, 8, 13), (18, 13, 9, 13),
   (18, 13, 10, 13), (18, 13, 11, 13), (18, 14, 13, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_7_1_c0_pass :
    ∀ e ∈ certRowsW_18_7_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_7_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 16, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_7_1_c1_pass :
    ∀ e ∈ certRowsW_18_7_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_7_1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_1_c0_pass :
    ∀ e ∈ certRowsW_18_9_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26), (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36),
   (18, 4, 3, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_1_c1_pass :
    ∀ e ∈ certRowsW_18_9_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 5, 0, 36), (18, 5, 1, 36), (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34),
   (18, 6, 1, 34), (18, 6, 2, 34), (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_1_c2_pass :
    ∀ e ∈ certRowsW_18_9_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 7, 0, 32), (18, 7, 1, 32), (18, 7, 2, 32), (18, 7, 3, 32), (18, 7, 4, 32), (18, 7, 5, 32),
   (18, 7, 6, 26), (18, 8, 0, 29), (18, 8, 1, 29), (18, 8, 2, 29), (18, 8, 3, 29), (18, 8, 4, 29),
   (18, 8, 5, 29), (18, 8, 6, 29), (18, 8, 7, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_1_c3_pass :
    ∀ e ∈ certRowsW_18_9_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 9, 0, 27), (18, 9, 1, 27), (18, 9, 2, 27), (18, 9, 3, 27), (18, 9, 4, 27), (18, 9, 5, 27),
   (18, 9, 6, 27), (18, 9, 7, 27), (18, 9, 8, 21), (18, 10, 0, 23), (18, 10, 1, 23),
   (18, 10, 2, 23), (18, 10, 3, 23), (18, 10, 4, 23), (18, 10, 5, 23), (18, 10, 6, 23),
   (18, 10, 7, 23), (18, 10, 8, 23), (18, 10, 9, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_1_c4_pass :
    ∀ e ∈ certRowsW_18_9_1_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 11, 0, 20), (18, 11, 1, 20), (18, 11, 2, 20), (18, 11, 3, 20), (18, 11, 4, 20),
   (18, 11, 5, 20), (18, 11, 6, 20), (18, 11, 7, 20), (18, 11, 8, 20), (18, 11, 9, 20),
   (18, 11, 10, 15), (18, 12, 0, 16), (18, 12, 1, 16), (18, 12, 2, 16), (18, 12, 3, 16),
   (18, 12, 4, 16), (18, 12, 5, 16), (18, 12, 6, 16), (18, 12, 7, 16), (18, 12, 8, 16),
   (18, 12, 9, 16), (18, 12, 10, 16), (18, 12, 11, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_1_c5_pass :
    ∀ e ∈ certRowsW_18_9_1_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 13, 0, 12), (18, 13, 1, 12), (18, 13, 2, 12), (18, 13, 3, 12), (18, 13, 4, 12),
   (18, 13, 5, 12), (18, 13, 6, 12), (18, 13, 7, 12), (18, 13, 8, 12), (18, 13, 9, 12),
   (18, 13, 10, 12), (18, 13, 11, 12), (18, 13, 12, 8), (18, 14, 0, 9), (18, 14, 1, 9),
   (18, 14, 2, 9), (18, 14, 3, 9), (18, 14, 4, 9), (18, 14, 5, 9), (18, 14, 6, 9), (18, 14, 7, 9),
   (18, 14, 8, 9), (18, 14, 9, 9), (18, 14, 10, 9), (18, 14, 11, 9), (18, 14, 12, 9),
   (18, 14, 13, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_1_c6_pass :
    ∀ e ∈ certRowsW_18_9_1_c6, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certRowsW_18_9_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 5), (18, 15, 1, 5), (18, 15, 2, 5), (18, 15, 3, 5), (18, 15, 4, 5), (18, 15, 5, 5),
   (18, 15, 6, 5), (18, 15, 7, 5), (18, 15, 8, 5), (18, 15, 9, 5), (18, 15, 10, 5),
   (18, 15, 11, 5), (18, 15, 12, 5), (18, 15, 13, 4), (18, 15, 14, 1), (18, 16, 0, 2),
   (18, 16, 1, 2), (18, 16, 2, 2), (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 1), (18, 16, 6, 1),
   (18, 16, 7, 1), (18, 16, 8, 1), (18, 16, 9, 1), (18, 16, 10, 1), (18, 16, 11, 1),
   (18, 16, 12, 0), (18, 16, 13, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_18_9_1_c7_pass :
    ∀ e ∈ certRowsW_18_9_1_c7, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 9 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_18_9_1_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((9 : ℚ)) by norm_num] at h

def certTableW_18 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_18_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_18_5_8_c1),
  ((3 : ℚ) / 4, certRowsW_18_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_18_3_4_c1),
  ((3 : ℚ) / 4, certRowsW_18_3_4_c2),
  ((3 : ℚ) / 4, certRowsW_18_3_4_c3),
  ((3 : ℚ) / 4, certRowsW_18_3_4_c4),
  ((3 : ℚ) / 4, certRowsW_18_3_4_c5),
  ((7 : ℚ) / 8, certRowsW_18_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_18_7_8_c1),
  ((7 : ℚ) / 8, certRowsW_18_7_8_c2),
  ((7 : ℚ) / 8, certRowsW_18_7_8_c3),
  ((7 : ℚ) / 8, certRowsW_18_7_8_c4),
  ((1 : ℚ), certRowsW_18_1_1_c0),
  ((1 : ℚ), certRowsW_18_1_1_c1),
  ((9 : ℚ) / 8, certRowsW_18_9_8_c0),
  ((9 : ℚ) / 8, certRowsW_18_9_8_c1),
  ((5 : ℚ) / 4, certRowsW_18_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_18_5_4_c1),
  ((11 : ℚ) / 8, certRowsW_18_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_18_11_8_c1),
  ((11 : ℚ) / 8, certRowsW_18_11_8_c2),
  ((11 : ℚ) / 8, certRowsW_18_11_8_c3),
  ((3 : ℚ) / 2, certRowsW_18_3_2_c0),
  ((3 : ℚ) / 2, certRowsW_18_3_2_c1),
  ((3 : ℚ) / 2, certRowsW_18_3_2_c2),
  ((3 : ℚ) / 2, certRowsW_18_3_2_c3),
  ((3 : ℚ) / 2, certRowsW_18_3_2_c4),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_18_15_8_c2),
  ((2 : ℚ), certRowsW_18_2_1_c0),
  ((2 : ℚ), certRowsW_18_2_1_c1),
  ((2 : ℚ), certRowsW_18_2_1_c2),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_18_17_8_c1),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_18_9_4_c1),
  ((19 : ℚ) / 8, certRowsW_18_19_8_c0),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_18_5_2_c1),
  ((43 : ℚ) / 16, certRowsW_18_43_16_c0),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c0),
  ((11 : ℚ) / 4, certRowsW_18_11_4_c1),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_18_45_16_c1),
  ((23 : ℚ) / 8, certRowsW_18_23_8_c0),
  ((47 : ℚ) / 16, certRowsW_18_47_16_c0),
  ((49 : ℚ) / 16, certRowsW_18_49_16_c0),
  ((13 : ℚ) / 4, certRowsW_18_13_4_c0),
  ((53 : ℚ) / 16, certRowsW_18_53_16_c0),
  ((27 : ℚ) / 8, certRowsW_18_27_8_c0),
  ((15 : ℚ) / 4, certRowsW_18_15_4_c0),
  ((4 : ℚ), certRowsW_18_4_1_c0),
  ((4 : ℚ), certRowsW_18_4_1_c1),
  ((65 : ℚ) / 16, certRowsW_18_65_16_c0),
  ((65 : ℚ) / 16, certRowsW_18_65_16_c1),
  ((65 : ℚ) / 16, certRowsW_18_65_16_c2),
  ((33 : ℚ) / 8, certRowsW_18_33_8_c0),
  ((33 : ℚ) / 8, certRowsW_18_33_8_c1),
  ((9 : ℚ) / 2, certRowsW_18_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_18_9_2_c1),
  ((9 : ℚ) / 2, certRowsW_18_9_2_c2),
  ((5 : ℚ), certRowsW_18_5_1_c0),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_18_11_2_c1),
  ((6 : ℚ), certRowsW_18_6_1_c0),
  ((6 : ℚ), certRowsW_18_6_1_c1),
  ((6 : ℚ), certRowsW_18_6_1_c2),
  ((7 : ℚ), certRowsW_18_7_1_c0),
  ((7 : ℚ), certRowsW_18_7_1_c1),
  ((9 : ℚ), certRowsW_18_9_1_c0),
  ((9 : ℚ), certRowsW_18_9_1_c1),
  ((9 : ℚ), certRowsW_18_9_1_c2),
  ((9 : ℚ), certRowsW_18_9_1_c3),
  ((9 : ℚ), certRowsW_18_9_1_c4),
  ((9 : ℚ), certRowsW_18_9_1_c5),
  ((9 : ℚ), certRowsW_18_9_1_c6),
  ((9 : ℚ), certRowsW_18_9_1_c7)
]

theorem certTableW_18_pass :
    ∀ p ∈ certTableW_18, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 p.1 := by
  intro p hp e he
  simp only [certTableW_18, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_18_5_8_c0_pass e he
  · exact certRowsW_18_5_8_c1_pass e he
  · exact certRowsW_18_3_4_c0_pass e he
  · exact certRowsW_18_3_4_c1_pass e he
  · exact certRowsW_18_3_4_c2_pass e he
  · exact certRowsW_18_3_4_c3_pass e he
  · exact certRowsW_18_3_4_c4_pass e he
  · exact certRowsW_18_3_4_c5_pass e he
  · exact certRowsW_18_7_8_c0_pass e he
  · exact certRowsW_18_7_8_c1_pass e he
  · exact certRowsW_18_7_8_c2_pass e he
  · exact certRowsW_18_7_8_c3_pass e he
  · exact certRowsW_18_7_8_c4_pass e he
  · exact certRowsW_18_1_1_c0_pass e he
  · exact certRowsW_18_1_1_c1_pass e he
  · exact certRowsW_18_9_8_c0_pass e he
  · exact certRowsW_18_9_8_c1_pass e he
  · exact certRowsW_18_5_4_c0_pass e he
  · exact certRowsW_18_5_4_c1_pass e he
  · exact certRowsW_18_11_8_c0_pass e he
  · exact certRowsW_18_11_8_c1_pass e he
  · exact certRowsW_18_11_8_c2_pass e he
  · exact certRowsW_18_11_8_c3_pass e he
  · exact certRowsW_18_3_2_c0_pass e he
  · exact certRowsW_18_3_2_c1_pass e he
  · exact certRowsW_18_3_2_c2_pass e he
  · exact certRowsW_18_3_2_c3_pass e he
  · exact certRowsW_18_3_2_c4_pass e he
  · exact certRowsW_18_15_8_c0_pass e he
  · exact certRowsW_18_15_8_c1_pass e he
  · exact certRowsW_18_15_8_c2_pass e he
  · exact certRowsW_18_2_1_c0_pass e he
  · exact certRowsW_18_2_1_c1_pass e he
  · exact certRowsW_18_2_1_c2_pass e he
  · exact certRowsW_18_17_8_c0_pass e he
  · exact certRowsW_18_17_8_c1_pass e he
  · exact certRowsW_18_9_4_c0_pass e he
  · exact certRowsW_18_9_4_c1_pass e he
  · exact certRowsW_18_19_8_c0_pass e he
  · exact certRowsW_18_5_2_c0_pass e he
  · exact certRowsW_18_5_2_c1_pass e he
  · exact certRowsW_18_43_16_c0_pass e he
  · exact certRowsW_18_11_4_c0_pass e he
  · exact certRowsW_18_11_4_c1_pass e he
  · exact certRowsW_18_45_16_c0_pass e he
  · exact certRowsW_18_45_16_c1_pass e he
  · exact certRowsW_18_23_8_c0_pass e he
  · exact certRowsW_18_47_16_c0_pass e he
  · exact certRowsW_18_49_16_c0_pass e he
  · exact certRowsW_18_13_4_c0_pass e he
  · exact certRowsW_18_53_16_c0_pass e he
  · exact certRowsW_18_27_8_c0_pass e he
  · exact certRowsW_18_15_4_c0_pass e he
  · exact certRowsW_18_4_1_c0_pass e he
  · exact certRowsW_18_4_1_c1_pass e he
  · exact certRowsW_18_65_16_c0_pass e he
  · exact certRowsW_18_65_16_c1_pass e he
  · exact certRowsW_18_65_16_c2_pass e he
  · exact certRowsW_18_33_8_c0_pass e he
  · exact certRowsW_18_33_8_c1_pass e he
  · exact certRowsW_18_9_2_c0_pass e he
  · exact certRowsW_18_9_2_c1_pass e he
  · exact certRowsW_18_9_2_c2_pass e he
  · exact certRowsW_18_5_1_c0_pass e he
  · exact certRowsW_18_11_2_c0_pass e he
  · exact certRowsW_18_11_2_c1_pass e he
  · exact certRowsW_18_6_1_c0_pass e he
  · exact certRowsW_18_6_1_c1_pass e he
  · exact certRowsW_18_6_1_c2_pass e he
  · exact certRowsW_18_7_1_c0_pass e he
  · exact certRowsW_18_7_1_c1_pass e he
  · exact certRowsW_18_9_1_c0_pass e he
  · exact certRowsW_18_9_1_c1_pass e he
  · exact certRowsW_18_9_1_c2_pass e he
  · exact certRowsW_18_9_1_c3_pass e he
  · exact certRowsW_18_9_1_c4_pass e he
  · exact certRowsW_18_9_1_c5_pass e he
  · exact certRowsW_18_9_1_c6_pass e he
  · exact certRowsW_18_9_1_c7_pass e he

/-! ## Per-Slice Tables (`n = 18`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 5/8`, `M = 128`. -/
def tableRppW_18_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 35), (18, 2, 1, 21), (18, 3, 0, 38), (18, 3, 1, 38), (18, 3, 2, 27),
   (18, 4, 0, 40), (18, 4, 1, 40), (18, 4, 2, 40), (18, 4, 3, 30), (18, 5, 0, 40), (18, 5, 1, 40),
   (18, 5, 2, 40), (18, 5, 3, 40), (18, 5, 4, 32), (18, 6, 0, 39), (18, 6, 1, 39), (18, 6, 2, 39),
   (18, 6, 3, 39), (18, 6, 4, 39), (18, 6, 5, 32), (18, 7, 0, 37), (18, 7, 1, 37), (18, 7, 2, 37),
   (18, 7, 3, 37), (18, 7, 4, 37), (18, 7, 5, 37), (18, 7, 6, 31), (18, 8, 0, 35), (18, 8, 1, 35),
   (18, 8, 2, 35), (18, 8, 3, 35), (18, 8, 4, 35), (18, 8, 5, 35), (18, 8, 6, 35), (18, 8, 7, 29),
   (18, 9, 0, 32), (18, 9, 1, 32), (18, 9, 2, 32), (18, 9, 3, 32), (18, 9, 4, 32), (18, 9, 5, 32),
   (18, 9, 6, 32), (18, 9, 7, 32), (18, 9, 8, 27), (18, 10, 0, 29), (18, 10, 1, 29),
   (18, 10, 2, 29), (18, 10, 3, 29), (18, 10, 4, 29), (18, 10, 5, 29), (18, 10, 6, 29),
   (18, 10, 7, 29), (18, 10, 8, 29), (18, 10, 9, 24), (18, 11, 0, 25), (18, 11, 1, 25),
   (18, 11, 2, 25), (18, 11, 3, 25), (18, 11, 4, 25), (18, 11, 5, 25), (18, 11, 6, 25),
   (18, 11, 7, 25), (18, 11, 8, 25), (18, 11, 9, 25), (18, 11, 10, 21), (18, 12, 0, 21),
   (18, 12, 1, 21), (18, 12, 2, 21), (18, 12, 3, 21), (18, 12, 4, 21), (18, 12, 5, 21),
   (18, 12, 6, 21), (18, 12, 7, 21), (18, 12, 8, 21), (18, 12, 9, 21), (18, 12, 10, 21),
   (18, 12, 11, 17), (18, 13, 0, 17), (18, 13, 1, 17), (18, 13, 2, 17), (18, 13, 3, 17),
   (18, 13, 4, 17), (18, 13, 5, 17), (18, 13, 6, 17), (18, 13, 7, 17), (18, 13, 8, 17),
   (18, 13, 9, 17), (18, 13, 10, 17), (18, 13, 11, 17), (18, 13, 12, 13), (18, 14, 0, 13),
   (18, 14, 1, 13), (18, 14, 2, 13), (18, 14, 3, 13), (18, 14, 4, 13), (18, 14, 5, 13),
   (18, 14, 6, 13), (18, 14, 7, 13), (18, 14, 8, 13), (18, 14, 9, 13), (18, 14, 10, 13),
   (18, 14, 11, 13), (18, 14, 12, 13), (18, 14, 13, 9), (18, 15, 0, 9), (18, 15, 1, 9),
   (18, 15, 2, 9), (18, 15, 3, 9), (18, 15, 4, 9), (18, 15, 5, 9), (18, 15, 6, 9), (18, 15, 7, 9),
   (18, 15, 8, 9), (18, 15, 9, 9), (18, 15, 10, 9), (18, 15, 11, 9), (18, 15, 12, 9),
   (18, 15, 13, 8), (18, 15, 14, 5), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 2),
   (18, 16, 14, 2), (18, 16, 15, 1)]

theorem tableRppW_18_5_8_pass :
    ∀ e ∈ tableRppW_18_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 3/4`, `M = 128`. -/
def tableRppW_18_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 35), (18, 2, 1, 21), (18, 3, 0, 38), (18, 3, 1, 38), (18, 3, 2, 27),
   (18, 4, 0, 39), (18, 4, 1, 39), (18, 4, 2, 39), (18, 4, 3, 30), (18, 5, 0, 40), (18, 5, 1, 40),
   (18, 5, 2, 40), (18, 5, 3, 40), (18, 5, 4, 31), (18, 6, 0, 39), (18, 6, 1, 39), (18, 6, 2, 39),
   (18, 6, 3, 39), (18, 6, 4, 39), (18, 6, 5, 32), (18, 7, 0, 37), (18, 7, 1, 37), (18, 7, 2, 37),
   (18, 7, 3, 37), (18, 7, 4, 37), (18, 7, 5, 37), (18, 7, 6, 31), (18, 8, 0, 35), (18, 8, 1, 35),
   (18, 8, 2, 35), (18, 8, 3, 35), (18, 8, 4, 35), (18, 8, 5, 35), (18, 8, 6, 35), (18, 8, 7, 29),
   (18, 9, 0, 32), (18, 9, 1, 32), (18, 9, 2, 32), (18, 9, 3, 32), (18, 9, 4, 32), (18, 9, 5, 32),
   (18, 9, 6, 32), (18, 9, 7, 32), (18, 9, 8, 27), (18, 10, 0, 29), (18, 10, 1, 29),
   (18, 10, 2, 29), (18, 10, 3, 29), (18, 10, 4, 29), (18, 10, 5, 29), (18, 10, 6, 29),
   (18, 10, 7, 29), (18, 10, 8, 29), (18, 10, 9, 24), (18, 11, 0, 25), (18, 11, 1, 25),
   (18, 11, 2, 25), (18, 11, 3, 25), (18, 11, 4, 25), (18, 11, 5, 25), (18, 11, 6, 25),
   (18, 11, 7, 25), (18, 11, 8, 25), (18, 11, 9, 25), (18, 11, 10, 21), (18, 12, 0, 21),
   (18, 12, 1, 21), (18, 12, 2, 21), (18, 12, 3, 21), (18, 12, 4, 21), (18, 12, 5, 21),
   (18, 12, 6, 21), (18, 12, 7, 21), (18, 12, 8, 21), (18, 12, 9, 21), (18, 12, 10, 21),
   (18, 12, 11, 17), (18, 13, 0, 17), (18, 13, 1, 17), (18, 13, 2, 17), (18, 13, 3, 17),
   (18, 13, 4, 17), (18, 13, 5, 17), (18, 13, 6, 17), (18, 13, 7, 17), (18, 13, 8, 17),
   (18, 13, 9, 17), (18, 13, 10, 17), (18, 13, 11, 17), (18, 13, 12, 13), (18, 14, 0, 13),
   (18, 14, 1, 13), (18, 14, 2, 13), (18, 14, 3, 13), (18, 14, 4, 13), (18, 14, 5, 13),
   (18, 14, 6, 13), (18, 14, 7, 13), (18, 14, 8, 13), (18, 14, 9, 13), (18, 14, 10, 13),
   (18, 14, 11, 13), (18, 14, 12, 13), (18, 14, 13, 9), (18, 15, 0, 9), (18, 15, 1, 9),
   (18, 15, 2, 9), (18, 15, 3, 9), (18, 15, 4, 9), (18, 15, 5, 9), (18, 15, 6, 9), (18, 15, 7, 9),
   (18, 15, 8, 9), (18, 15, 9, 9), (18, 15, 10, 9), (18, 15, 11, 9), (18, 15, 12, 9),
   (18, 15, 13, 7), (18, 15, 14, 5), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 2),
   (18, 16, 14, 2), (18, 16, 15, 1)]

theorem tableRppW_18_3_4_pass :
    ∀ e ∈ tableRppW_18_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 7/8`, `M = 128`. -/
def tableRppW_18_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 38), (18, 3, 1, 38), (18, 3, 2, 26),
   (18, 4, 0, 39), (18, 4, 1, 39), (18, 4, 2, 39), (18, 4, 3, 30), (18, 5, 0, 39), (18, 5, 1, 39),
   (18, 5, 2, 39), (18, 5, 3, 39), (18, 5, 4, 31), (18, 6, 0, 38), (18, 6, 1, 38), (18, 6, 2, 38),
   (18, 6, 3, 38), (18, 6, 4, 38), (18, 6, 5, 31), (18, 7, 0, 37), (18, 7, 1, 37), (18, 7, 2, 37),
   (18, 7, 3, 37), (18, 7, 4, 37), (18, 7, 5, 37), (18, 7, 6, 30), (18, 8, 0, 34), (18, 8, 1, 34),
   (18, 8, 2, 34), (18, 8, 3, 34), (18, 8, 4, 34), (18, 8, 5, 34), (18, 8, 6, 34), (18, 8, 7, 29),
   (18, 9, 0, 32), (18, 9, 1, 32), (18, 9, 2, 32), (18, 9, 3, 32), (18, 9, 4, 32), (18, 9, 5, 32),
   (18, 9, 6, 32), (18, 9, 7, 32), (18, 9, 8, 26), (18, 10, 0, 28), (18, 10, 1, 28),
   (18, 10, 2, 28), (18, 10, 3, 28), (18, 10, 4, 28), (18, 10, 5, 28), (18, 10, 6, 28),
   (18, 10, 7, 28), (18, 10, 8, 28), (18, 10, 9, 24), (18, 11, 0, 25), (18, 11, 1, 25),
   (18, 11, 2, 25), (18, 11, 3, 25), (18, 11, 4, 25), (18, 11, 5, 25), (18, 11, 6, 25),
   (18, 11, 7, 25), (18, 11, 8, 25), (18, 11, 9, 25), (18, 11, 10, 20), (18, 12, 0, 21),
   (18, 12, 1, 21), (18, 12, 2, 21), (18, 12, 3, 21), (18, 12, 4, 21), (18, 12, 5, 21),
   (18, 12, 6, 21), (18, 12, 7, 21), (18, 12, 8, 21), (18, 12, 9, 21), (18, 12, 10, 21),
   (18, 12, 11, 17), (18, 13, 0, 17), (18, 13, 1, 17), (18, 13, 2, 17), (18, 13, 3, 17),
   (18, 13, 4, 17), (18, 13, 5, 17), (18, 13, 6, 17), (18, 13, 7, 17), (18, 13, 8, 17),
   (18, 13, 9, 17), (18, 13, 10, 17), (18, 13, 11, 17), (18, 13, 12, 13), (18, 14, 0, 12),
   (18, 14, 1, 12), (18, 14, 2, 12), (18, 14, 3, 12), (18, 14, 4, 12), (18, 14, 5, 12),
   (18, 14, 6, 12), (18, 14, 7, 12), (18, 14, 8, 12), (18, 14, 9, 12), (18, 14, 10, 12),
   (18, 14, 11, 12), (18, 14, 12, 12), (18, 14, 13, 9), (18, 15, 0, 8), (18, 15, 1, 8),
   (18, 15, 2, 8), (18, 15, 3, 8), (18, 15, 4, 8), (18, 15, 5, 8), (18, 15, 6, 8), (18, 15, 7, 8),
   (18, 15, 8, 8), (18, 15, 9, 8), (18, 15, 10, 8), (18, 15, 11, 8), (18, 15, 12, 8),
   (18, 15, 13, 7), (18, 15, 14, 4), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 2),
   (18, 16, 14, 2), (18, 16, 15, 0)]

theorem tableRppW_18_7_8_pass :
    ∀ e ∈ tableRppW_18_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 1/1`, `M = 128`. -/
def tableRppW_18_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 37), (18, 3, 1, 37), (18, 3, 2, 26),
   (18, 4, 0, 39), (18, 4, 1, 39), (18, 4, 2, 39), (18, 4, 3, 29), (18, 5, 0, 39), (18, 5, 1, 39),
   (18, 5, 2, 39), (18, 5, 3, 39), (18, 5, 4, 31), (18, 6, 0, 38), (18, 6, 1, 38), (18, 6, 2, 38),
   (18, 6, 3, 38), (18, 6, 4, 38), (18, 6, 5, 31), (18, 7, 0, 37), (18, 7, 1, 37), (18, 7, 2, 37),
   (18, 7, 3, 37), (18, 7, 4, 37), (18, 7, 5, 37), (18, 7, 6, 30), (18, 8, 0, 34), (18, 8, 1, 34),
   (18, 8, 2, 34), (18, 8, 3, 34), (18, 8, 4, 34), (18, 8, 5, 34), (18, 8, 6, 34), (18, 8, 7, 29),
   (18, 9, 0, 31), (18, 9, 1, 31), (18, 9, 2, 31), (18, 9, 3, 31), (18, 9, 4, 31), (18, 9, 5, 31),
   (18, 9, 6, 31), (18, 9, 7, 31), (18, 9, 8, 26), (18, 10, 0, 28), (18, 10, 1, 28),
   (18, 10, 2, 28), (18, 10, 3, 28), (18, 10, 4, 28), (18, 10, 5, 28), (18, 10, 6, 28),
   (18, 10, 7, 28), (18, 10, 8, 28), (18, 10, 9, 23), (18, 11, 0, 24), (18, 11, 1, 24),
   (18, 11, 2, 24), (18, 11, 3, 24), (18, 11, 4, 24), (18, 11, 5, 24), (18, 11, 6, 24),
   (18, 11, 7, 24), (18, 11, 8, 24), (18, 11, 9, 24), (18, 11, 10, 20), (18, 12, 0, 21),
   (18, 12, 1, 21), (18, 12, 2, 21), (18, 12, 3, 21), (18, 12, 4, 21), (18, 12, 5, 21),
   (18, 12, 6, 21), (18, 12, 7, 21), (18, 12, 8, 21), (18, 12, 9, 21), (18, 12, 10, 21),
   (18, 12, 11, 16), (18, 13, 0, 16), (18, 13, 1, 16), (18, 13, 2, 16), (18, 13, 3, 16),
   (18, 13, 4, 16), (18, 13, 5, 16), (18, 13, 6, 16), (18, 13, 7, 16), (18, 13, 8, 16),
   (18, 13, 9, 16), (18, 13, 10, 16), (18, 13, 11, 16), (18, 13, 12, 13), (18, 14, 0, 12),
   (18, 14, 1, 12), (18, 14, 2, 12), (18, 14, 3, 12), (18, 14, 4, 12), (18, 14, 5, 12),
   (18, 14, 6, 12), (18, 14, 7, 12), (18, 14, 8, 12), (18, 14, 9, 12), (18, 14, 10, 12),
   (18, 14, 11, 12), (18, 14, 12, 12), (18, 14, 13, 8), (18, 15, 0, 8), (18, 15, 1, 8),
   (18, 15, 2, 8), (18, 15, 3, 8), (18, 15, 4, 8), (18, 15, 5, 8), (18, 15, 6, 8), (18, 15, 7, 8),
   (18, 15, 8, 8), (18, 15, 9, 8), (18, 15, 10, 8), (18, 15, 11, 8), (18, 15, 12, 8),
   (18, 15, 13, 7), (18, 15, 14, 4), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 2),
   (18, 16, 14, 1), (18, 16, 15, 0)]

theorem tableRppW_18_1_1_pass :
    ∀ e ∈ tableRppW_18_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 9/8`, `M = 128`. -/
def tableRppW_18_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 37), (18, 3, 1, 37), (18, 3, 2, 26),
   (18, 4, 0, 39), (18, 4, 1, 39), (18, 4, 2, 39), (18, 4, 3, 29), (18, 5, 0, 39), (18, 5, 1, 39),
   (18, 5, 2, 39), (18, 5, 3, 39), (18, 5, 4, 31), (18, 6, 0, 38), (18, 6, 1, 38), (18, 6, 2, 38),
   (18, 6, 3, 38), (18, 6, 4, 38), (18, 6, 5, 31), (18, 7, 0, 36), (18, 7, 1, 36), (18, 7, 2, 36),
   (18, 7, 3, 36), (18, 7, 4, 36), (18, 7, 5, 36), (18, 7, 6, 30), (18, 8, 0, 34), (18, 8, 1, 34),
   (18, 8, 2, 34), (18, 8, 3, 34), (18, 8, 4, 34), (18, 8, 5, 34), (18, 8, 6, 34), (18, 8, 7, 28),
   (18, 9, 0, 31), (18, 9, 1, 31), (18, 9, 2, 31), (18, 9, 3, 31), (18, 9, 4, 31), (18, 9, 5, 31),
   (18, 9, 6, 31), (18, 9, 7, 31), (18, 9, 8, 26), (18, 10, 0, 28), (18, 10, 1, 28),
   (18, 10, 2, 28), (18, 10, 3, 28), (18, 10, 4, 28), (18, 10, 5, 28), (18, 10, 6, 28),
   (18, 10, 7, 28), (18, 10, 8, 28), (18, 10, 9, 23), (18, 11, 0, 24), (18, 11, 1, 24),
   (18, 11, 2, 24), (18, 11, 3, 24), (18, 11, 4, 24), (18, 11, 5, 24), (18, 11, 6, 24),
   (18, 11, 7, 24), (18, 11, 8, 24), (18, 11, 9, 24), (18, 11, 10, 20), (18, 12, 0, 20),
   (18, 12, 1, 20), (18, 12, 2, 20), (18, 12, 3, 20), (18, 12, 4, 20), (18, 12, 5, 20),
   (18, 12, 6, 20), (18, 12, 7, 20), (18, 12, 8, 20), (18, 12, 9, 20), (18, 12, 10, 20),
   (18, 12, 11, 16), (18, 13, 0, 16), (18, 13, 1, 16), (18, 13, 2, 16), (18, 13, 3, 16),
   (18, 13, 4, 16), (18, 13, 5, 16), (18, 13, 6, 16), (18, 13, 7, 16), (18, 13, 8, 16),
   (18, 13, 9, 16), (18, 13, 10, 16), (18, 13, 11, 16), (18, 13, 12, 12), (18, 14, 0, 12),
   (18, 14, 1, 12), (18, 14, 2, 12), (18, 14, 3, 12), (18, 14, 4, 12), (18, 14, 5, 12),
   (18, 14, 6, 12), (18, 14, 7, 12), (18, 14, 8, 12), (18, 14, 9, 12), (18, 14, 10, 12),
   (18, 14, 11, 12), (18, 14, 12, 12), (18, 14, 13, 8), (18, 15, 0, 8), (18, 15, 1, 8),
   (18, 15, 2, 8), (18, 15, 3, 8), (18, 15, 4, 8), (18, 15, 5, 8), (18, 15, 6, 8), (18, 15, 7, 8),
   (18, 15, 8, 8), (18, 15, 9, 8), (18, 15, 10, 8), (18, 15, 11, 8), (18, 15, 12, 8),
   (18, 15, 13, 7), (18, 15, 14, 4), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 2),
   (18, 16, 14, 1), (18, 16, 15, 0)]

theorem tableRppW_18_9_8_pass :
    ∀ e ∈ tableRppW_18_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 5/4`, `M = 128`. -/
def tableRppW_18_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 37), (18, 3, 1, 37), (18, 3, 2, 26),
   (18, 4, 0, 38), (18, 4, 1, 38), (18, 4, 2, 38), (18, 4, 3, 29), (18, 5, 0, 39), (18, 5, 1, 39),
   (18, 5, 2, 39), (18, 5, 3, 39), (18, 5, 4, 30), (18, 6, 0, 38), (18, 6, 1, 38), (18, 6, 2, 38),
   (18, 6, 3, 38), (18, 6, 4, 38), (18, 6, 5, 31), (18, 7, 0, 36), (18, 7, 1, 36), (18, 7, 2, 36),
   (18, 7, 3, 36), (18, 7, 4, 36), (18, 7, 5, 36), (18, 7, 6, 30), (18, 8, 0, 34), (18, 8, 1, 34),
   (18, 8, 2, 34), (18, 8, 3, 34), (18, 8, 4, 34), (18, 8, 5, 34), (18, 8, 6, 34), (18, 8, 7, 28),
   (18, 9, 0, 31), (18, 9, 1, 31), (18, 9, 2, 31), (18, 9, 3, 31), (18, 9, 4, 31), (18, 9, 5, 31),
   (18, 9, 6, 31), (18, 9, 7, 31), (18, 9, 8, 26), (18, 10, 0, 28), (18, 10, 1, 28),
   (18, 10, 2, 28), (18, 10, 3, 28), (18, 10, 4, 28), (18, 10, 5, 28), (18, 10, 6, 28),
   (18, 10, 7, 28), (18, 10, 8, 28), (18, 10, 9, 23), (18, 11, 0, 24), (18, 11, 1, 24),
   (18, 11, 2, 24), (18, 11, 3, 24), (18, 11, 4, 24), (18, 11, 5, 24), (18, 11, 6, 24),
   (18, 11, 7, 24), (18, 11, 8, 24), (18, 11, 9, 24), (18, 11, 10, 20), (18, 12, 0, 20),
   (18, 12, 1, 20), (18, 12, 2, 20), (18, 12, 3, 20), (18, 12, 4, 20), (18, 12, 5, 20),
   (18, 12, 6, 20), (18, 12, 7, 20), (18, 12, 8, 20), (18, 12, 9, 20), (18, 12, 10, 20),
   (18, 12, 11, 16), (18, 13, 0, 16), (18, 13, 1, 16), (18, 13, 2, 16), (18, 13, 3, 16),
   (18, 13, 4, 16), (18, 13, 5, 16), (18, 13, 6, 16), (18, 13, 7, 16), (18, 13, 8, 16),
   (18, 13, 9, 16), (18, 13, 10, 16), (18, 13, 11, 16), (18, 13, 12, 12), (18, 14, 0, 12),
   (18, 14, 1, 12), (18, 14, 2, 12), (18, 14, 3, 12), (18, 14, 4, 12), (18, 14, 5, 12),
   (18, 14, 6, 12), (18, 14, 7, 12), (18, 14, 8, 12), (18, 14, 9, 12), (18, 14, 10, 12),
   (18, 14, 11, 12), (18, 14, 12, 12), (18, 14, 13, 8), (18, 15, 0, 8), (18, 15, 1, 8),
   (18, 15, 2, 8), (18, 15, 3, 8), (18, 15, 4, 8), (18, 15, 5, 8), (18, 15, 6, 8), (18, 15, 7, 8),
   (18, 15, 8, 8), (18, 15, 9, 8), (18, 15, 10, 8), (18, 15, 11, 8), (18, 15, 12, 8),
   (18, 15, 13, 6), (18, 15, 14, 4), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 2),
   (18, 16, 14, 1), (18, 16, 15, 0)]

theorem tableRppW_18_5_4_pass :
    ∀ e ∈ tableRppW_18_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 11/8`, `M = 128`. -/
def tableRppW_18_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 37), (18, 3, 1, 37), (18, 3, 2, 26),
   (18, 4, 0, 38), (18, 4, 1, 38), (18, 4, 2, 38), (18, 4, 3, 29), (18, 5, 0, 38), (18, 5, 1, 38),
   (18, 5, 2, 38), (18, 5, 3, 38), (18, 5, 4, 30), (18, 6, 0, 38), (18, 6, 1, 38), (18, 6, 2, 38),
   (18, 6, 3, 38), (18, 6, 4, 38), (18, 6, 5, 30), (18, 7, 0, 36), (18, 7, 1, 36), (18, 7, 2, 36),
   (18, 7, 3, 36), (18, 7, 4, 36), (18, 7, 5, 36), (18, 7, 6, 30), (18, 8, 0, 34), (18, 8, 1, 34),
   (18, 8, 2, 34), (18, 8, 3, 34), (18, 8, 4, 34), (18, 8, 5, 34), (18, 8, 6, 34), (18, 8, 7, 28),
   (18, 9, 0, 31), (18, 9, 1, 31), (18, 9, 2, 31), (18, 9, 3, 31), (18, 9, 4, 31), (18, 9, 5, 31),
   (18, 9, 6, 31), (18, 9, 7, 31), (18, 9, 8, 26), (18, 10, 0, 27), (18, 10, 1, 27),
   (18, 10, 2, 27), (18, 10, 3, 27), (18, 10, 4, 27), (18, 10, 5, 27), (18, 10, 6, 27),
   (18, 10, 7, 27), (18, 10, 8, 27), (18, 10, 9, 23), (18, 11, 0, 24), (18, 11, 1, 24),
   (18, 11, 2, 24), (18, 11, 3, 24), (18, 11, 4, 24), (18, 11, 5, 24), (18, 11, 6, 24),
   (18, 11, 7, 24), (18, 11, 8, 24), (18, 11, 9, 24), (18, 11, 10, 19), (18, 12, 0, 20),
   (18, 12, 1, 20), (18, 12, 2, 20), (18, 12, 3, 20), (18, 12, 4, 20), (18, 12, 5, 20),
   (18, 12, 6, 20), (18, 12, 7, 20), (18, 12, 8, 20), (18, 12, 9, 20), (18, 12, 10, 20),
   (18, 12, 11, 16), (18, 13, 0, 16), (18, 13, 1, 16), (18, 13, 2, 16), (18, 13, 3, 16),
   (18, 13, 4, 16), (18, 13, 5, 16), (18, 13, 6, 16), (18, 13, 7, 16), (18, 13, 8, 16),
   (18, 13, 9, 16), (18, 13, 10, 16), (18, 13, 11, 16), (18, 13, 12, 12), (18, 14, 0, 12),
   (18, 14, 1, 12), (18, 14, 2, 12), (18, 14, 3, 12), (18, 14, 4, 12), (18, 14, 5, 12),
   (18, 14, 6, 12), (18, 14, 7, 12), (18, 14, 8, 12), (18, 14, 9, 12), (18, 14, 10, 12),
   (18, 14, 11, 12), (18, 14, 12, 12), (18, 14, 13, 8), (18, 15, 0, 8), (18, 15, 1, 8),
   (18, 15, 2, 8), (18, 15, 3, 8), (18, 15, 4, 8), (18, 15, 5, 8), (18, 15, 6, 8), (18, 15, 7, 8),
   (18, 15, 8, 8), (18, 15, 9, 8), (18, 15, 10, 8), (18, 15, 11, 8), (18, 15, 12, 8),
   (18, 15, 13, 6), (18, 15, 14, 4), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 2),
   (18, 16, 14, 1), (18, 16, 15, 0)]

theorem tableRppW_18_11_8_pass :
    ∀ e ∈ tableRppW_18_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 3/2`, `M = 128`. -/
def tableRppW_18_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 37), (18, 3, 1, 37), (18, 3, 2, 26),
   (18, 4, 0, 38), (18, 4, 1, 38), (18, 4, 2, 38), (18, 4, 3, 29), (18, 5, 0, 38), (18, 5, 1, 38),
   (18, 5, 2, 38), (18, 5, 3, 38), (18, 5, 4, 30), (18, 6, 0, 37), (18, 6, 1, 37), (18, 6, 2, 37),
   (18, 6, 3, 37), (18, 6, 4, 37), (18, 6, 5, 30), (18, 7, 0, 36), (18, 7, 1, 36), (18, 7, 2, 36),
   (18, 7, 3, 36), (18, 7, 4, 36), (18, 7, 5, 36), (18, 7, 6, 29), (18, 8, 0, 33), (18, 8, 1, 33),
   (18, 8, 2, 33), (18, 8, 3, 33), (18, 8, 4, 33), (18, 8, 5, 33), (18, 8, 6, 33), (18, 8, 7, 28),
   (18, 9, 0, 30), (18, 9, 1, 30), (18, 9, 2, 30), (18, 9, 3, 30), (18, 9, 4, 30), (18, 9, 5, 30),
   (18, 9, 6, 30), (18, 9, 7, 30), (18, 9, 8, 25), (18, 10, 0, 27), (18, 10, 1, 27),
   (18, 10, 2, 27), (18, 10, 3, 27), (18, 10, 4, 27), (18, 10, 5, 27), (18, 10, 6, 27),
   (18, 10, 7, 27), (18, 10, 8, 27), (18, 10, 9, 22), (18, 11, 0, 24), (18, 11, 1, 24),
   (18, 11, 2, 24), (18, 11, 3, 24), (18, 11, 4, 24), (18, 11, 5, 24), (18, 11, 6, 24),
   (18, 11, 7, 24), (18, 11, 8, 24), (18, 11, 9, 24), (18, 11, 10, 19), (18, 12, 0, 20),
   (18, 12, 1, 20), (18, 12, 2, 20), (18, 12, 3, 20), (18, 12, 4, 20), (18, 12, 5, 20),
   (18, 12, 6, 20), (18, 12, 7, 20), (18, 12, 8, 20), (18, 12, 9, 20), (18, 12, 10, 20),
   (18, 12, 11, 16), (18, 13, 0, 16), (18, 13, 1, 16), (18, 13, 2, 16), (18, 13, 3, 16),
   (18, 13, 4, 16), (18, 13, 5, 16), (18, 13, 6, 16), (18, 13, 7, 16), (18, 13, 8, 16),
   (18, 13, 9, 16), (18, 13, 10, 16), (18, 13, 11, 16), (18, 13, 12, 12), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 8), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 6), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 2),
   (18, 16, 14, 1)]

theorem tableRppW_18_3_2_pass :
    ∀ e ∈ tableRppW_18_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 13/8`, `M = 128`. -/
def tableRppW_18_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 38), (18, 4, 1, 38), (18, 4, 2, 38), (18, 4, 3, 28), (18, 5, 0, 38), (18, 5, 1, 38),
   (18, 5, 2, 38), (18, 5, 3, 38), (18, 5, 4, 30), (18, 6, 0, 37), (18, 6, 1, 37), (18, 6, 2, 37),
   (18, 6, 3, 37), (18, 6, 4, 37), (18, 6, 5, 30), (18, 7, 0, 35), (18, 7, 1, 35), (18, 7, 2, 35),
   (18, 7, 3, 35), (18, 7, 4, 35), (18, 7, 5, 35), (18, 7, 6, 29), (18, 8, 0, 33), (18, 8, 1, 33),
   (18, 8, 2, 33), (18, 8, 3, 33), (18, 8, 4, 33), (18, 8, 5, 33), (18, 8, 6, 33), (18, 8, 7, 27),
   (18, 9, 0, 30), (18, 9, 1, 30), (18, 9, 2, 30), (18, 9, 3, 30), (18, 9, 4, 30), (18, 9, 5, 30),
   (18, 9, 6, 30), (18, 9, 7, 30), (18, 9, 8, 25), (18, 10, 0, 27), (18, 10, 1, 27),
   (18, 10, 2, 27), (18, 10, 3, 27), (18, 10, 4, 27), (18, 10, 5, 27), (18, 10, 6, 27),
   (18, 10, 7, 27), (18, 10, 8, 27), (18, 10, 9, 22), (18, 11, 0, 23), (18, 11, 1, 23),
   (18, 11, 2, 23), (18, 11, 3, 23), (18, 11, 4, 23), (18, 11, 5, 23), (18, 11, 6, 23),
   (18, 11, 7, 23), (18, 11, 8, 23), (18, 11, 9, 23), (18, 11, 10, 19), (18, 12, 0, 19),
   (18, 12, 1, 19), (18, 12, 2, 19), (18, 12, 3, 19), (18, 12, 4, 19), (18, 12, 5, 19),
   (18, 12, 6, 19), (18, 12, 7, 19), (18, 12, 8, 19), (18, 12, 9, 19), (18, 12, 10, 19),
   (18, 12, 11, 15), (18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15),
   (18, 13, 4, 15), (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15),
   (18, 13, 9, 15), (18, 13, 10, 15), (18, 13, 11, 15), (18, 13, 12, 11), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 7), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 6), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 1),
   (18, 16, 14, 1)]

theorem tableRppW_18_13_8_pass :
    ∀ e ∈ tableRppW_18_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 7/4`, `M = 128`. -/
def tableRppW_18_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 38), (18, 4, 1, 38), (18, 4, 2, 38), (18, 4, 3, 28), (18, 5, 0, 38), (18, 5, 1, 38),
   (18, 5, 2, 38), (18, 5, 3, 38), (18, 5, 4, 30), (18, 6, 0, 37), (18, 6, 1, 37), (18, 6, 2, 37),
   (18, 6, 3, 37), (18, 6, 4, 37), (18, 6, 5, 30), (18, 7, 0, 35), (18, 7, 1, 35), (18, 7, 2, 35),
   (18, 7, 3, 35), (18, 7, 4, 35), (18, 7, 5, 35), (18, 7, 6, 29), (18, 8, 0, 33), (18, 8, 1, 33),
   (18, 8, 2, 33), (18, 8, 3, 33), (18, 8, 4, 33), (18, 8, 5, 33), (18, 8, 6, 33), (18, 8, 7, 27),
   (18, 9, 0, 30), (18, 9, 1, 30), (18, 9, 2, 30), (18, 9, 3, 30), (18, 9, 4, 30), (18, 9, 5, 30),
   (18, 9, 6, 30), (18, 9, 7, 30), (18, 9, 8, 25), (18, 10, 0, 27), (18, 10, 1, 27),
   (18, 10, 2, 27), (18, 10, 3, 27), (18, 10, 4, 27), (18, 10, 5, 27), (18, 10, 6, 27),
   (18, 10, 7, 27), (18, 10, 8, 27), (18, 10, 9, 22), (18, 11, 0, 23), (18, 11, 1, 23),
   (18, 11, 2, 23), (18, 11, 3, 23), (18, 11, 4, 23), (18, 11, 5, 23), (18, 11, 6, 23),
   (18, 11, 7, 23), (18, 11, 8, 23), (18, 11, 9, 23), (18, 11, 10, 19), (18, 12, 0, 19),
   (18, 12, 1, 19), (18, 12, 2, 19), (18, 12, 3, 19), (18, 12, 4, 19), (18, 12, 5, 19),
   (18, 12, 6, 19), (18, 12, 7, 19), (18, 12, 8, 19), (18, 12, 9, 19), (18, 12, 10, 19),
   (18, 12, 11, 15), (18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15),
   (18, 13, 4, 15), (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15),
   (18, 13, 9, 15), (18, 13, 10, 15), (18, 13, 11, 15), (18, 13, 12, 11), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 7), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 6), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 1),
   (18, 16, 14, 1)]

theorem tableRppW_18_7_4_pass :
    ∀ e ∈ tableRppW_18_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 15/8`, `M = 128`. -/
def tableRppW_18_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 38), (18, 4, 1, 38), (18, 4, 2, 38), (18, 4, 3, 28), (18, 5, 0, 38), (18, 5, 1, 38),
   (18, 5, 2, 38), (18, 5, 3, 38), (18, 5, 4, 30), (18, 6, 0, 37), (18, 6, 1, 37), (18, 6, 2, 37),
   (18, 6, 3, 37), (18, 6, 4, 37), (18, 6, 5, 30), (18, 7, 0, 35), (18, 7, 1, 35), (18, 7, 2, 35),
   (18, 7, 3, 35), (18, 7, 4, 35), (18, 7, 5, 35), (18, 7, 6, 29), (18, 8, 0, 33), (18, 8, 1, 33),
   (18, 8, 2, 33), (18, 8, 3, 33), (18, 8, 4, 33), (18, 8, 5, 33), (18, 8, 6, 33), (18, 8, 7, 27),
   (18, 9, 0, 30), (18, 9, 1, 30), (18, 9, 2, 30), (18, 9, 3, 30), (18, 9, 4, 30), (18, 9, 5, 30),
   (18, 9, 6, 30), (18, 9, 7, 30), (18, 9, 8, 25), (18, 10, 0, 27), (18, 10, 1, 27),
   (18, 10, 2, 27), (18, 10, 3, 27), (18, 10, 4, 27), (18, 10, 5, 27), (18, 10, 6, 27),
   (18, 10, 7, 27), (18, 10, 8, 27), (18, 10, 9, 22), (18, 11, 0, 23), (18, 11, 1, 23),
   (18, 11, 2, 23), (18, 11, 3, 23), (18, 11, 4, 23), (18, 11, 5, 23), (18, 11, 6, 23),
   (18, 11, 7, 23), (18, 11, 8, 23), (18, 11, 9, 23), (18, 11, 10, 19), (18, 12, 0, 19),
   (18, 12, 1, 19), (18, 12, 2, 19), (18, 12, 3, 19), (18, 12, 4, 19), (18, 12, 5, 19),
   (18, 12, 6, 19), (18, 12, 7, 19), (18, 12, 8, 19), (18, 12, 9, 19), (18, 12, 10, 19),
   (18, 12, 11, 15), (18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15),
   (18, 13, 4, 15), (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15),
   (18, 13, 9, 15), (18, 13, 10, 15), (18, 13, 11, 15), (18, 13, 12, 11), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 7), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 6), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 1),
   (18, 16, 14, 1)]

theorem tableRppW_18_15_8_pass :
    ∀ e ∈ tableRppW_18_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 2/1`, `M = 128`. -/
def tableRppW_18_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 4, 3, 28), (18, 5, 0, 38), (18, 5, 1, 38),
   (18, 5, 2, 38), (18, 5, 3, 38), (18, 5, 4, 29), (18, 6, 0, 37), (18, 6, 1, 37), (18, 6, 2, 37),
   (18, 6, 3, 37), (18, 6, 4, 37), (18, 6, 5, 30), (18, 7, 0, 35), (18, 7, 1, 35), (18, 7, 2, 35),
   (18, 7, 3, 35), (18, 7, 4, 35), (18, 7, 5, 35), (18, 7, 6, 29), (18, 8, 0, 33), (18, 8, 1, 33),
   (18, 8, 2, 33), (18, 8, 3, 33), (18, 8, 4, 33), (18, 8, 5, 33), (18, 8, 6, 33), (18, 8, 7, 27),
   (18, 9, 0, 30), (18, 9, 1, 30), (18, 9, 2, 30), (18, 9, 3, 30), (18, 9, 4, 30), (18, 9, 5, 30),
   (18, 9, 6, 30), (18, 9, 7, 30), (18, 9, 8, 25), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 22), (18, 11, 0, 23), (18, 11, 1, 23),
   (18, 11, 2, 23), (18, 11, 3, 23), (18, 11, 4, 23), (18, 11, 5, 23), (18, 11, 6, 23),
   (18, 11, 7, 23), (18, 11, 8, 23), (18, 11, 9, 23), (18, 11, 10, 18), (18, 12, 0, 19),
   (18, 12, 1, 19), (18, 12, 2, 19), (18, 12, 3, 19), (18, 12, 4, 19), (18, 12, 5, 19),
   (18, 12, 6, 19), (18, 12, 7, 19), (18, 12, 8, 19), (18, 12, 9, 19), (18, 12, 10, 19),
   (18, 12, 11, 15), (18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15),
   (18, 13, 4, 15), (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15),
   (18, 13, 9, 15), (18, 13, 10, 15), (18, 13, 11, 15), (18, 13, 12, 11), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 7), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 6), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_2_1_pass :
    ∀ e ∈ tableRppW_18_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 17/8`, `M = 128`. -/
def tableRppW_18_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 4, 3, 28), (18, 5, 0, 37), (18, 5, 1, 37),
   (18, 5, 2, 37), (18, 5, 3, 37), (18, 5, 4, 29), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 29), (18, 7, 0, 35), (18, 7, 1, 35), (18, 7, 2, 35),
   (18, 7, 3, 35), (18, 7, 4, 35), (18, 7, 5, 35), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 27),
   (18, 9, 0, 30), (18, 9, 1, 30), (18, 9, 2, 30), (18, 9, 3, 30), (18, 9, 4, 30), (18, 9, 5, 30),
   (18, 9, 6, 30), (18, 9, 7, 30), (18, 9, 8, 24), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 22), (18, 11, 0, 23), (18, 11, 1, 23),
   (18, 11, 2, 23), (18, 11, 3, 23), (18, 11, 4, 23), (18, 11, 5, 23), (18, 11, 6, 23),
   (18, 11, 7, 23), (18, 11, 8, 23), (18, 11, 9, 23), (18, 11, 10, 18), (18, 12, 0, 19),
   (18, 12, 1, 19), (18, 12, 2, 19), (18, 12, 3, 19), (18, 12, 4, 19), (18, 12, 5, 19),
   (18, 12, 6, 19), (18, 12, 7, 19), (18, 12, 8, 19), (18, 12, 9, 19), (18, 12, 10, 19),
   (18, 12, 11, 15), (18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15),
   (18, 13, 4, 15), (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15),
   (18, 13, 9, 15), (18, 13, 10, 15), (18, 13, 11, 15), (18, 13, 12, 11), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 7), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 6), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 2), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_17_8_pass :
    ∀ e ∈ tableRppW_18_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 9/4`, `M = 128`. -/
def tableRppW_18_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 4, 3, 28), (18, 5, 0, 37), (18, 5, 1, 37),
   (18, 5, 2, 37), (18, 5, 3, 37), (18, 5, 4, 29), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 29), (18, 7, 0, 35), (18, 7, 1, 35), (18, 7, 2, 35),
   (18, 7, 3, 35), (18, 7, 4, 35), (18, 7, 5, 35), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 27),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 24), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 21), (18, 11, 0, 23), (18, 11, 1, 23),
   (18, 11, 2, 23), (18, 11, 3, 23), (18, 11, 4, 23), (18, 11, 5, 23), (18, 11, 6, 23),
   (18, 11, 7, 23), (18, 11, 8, 23), (18, 11, 9, 23), (18, 11, 10, 18), (18, 12, 0, 19),
   (18, 12, 1, 19), (18, 12, 2, 19), (18, 12, 3, 19), (18, 12, 4, 19), (18, 12, 5, 19),
   (18, 12, 6, 19), (18, 12, 7, 19), (18, 12, 8, 19), (18, 12, 9, 19), (18, 12, 10, 19),
   (18, 12, 11, 15), (18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15),
   (18, 13, 4, 15), (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15),
   (18, 13, 9, 15), (18, 13, 10, 15), (18, 13, 11, 15), (18, 13, 12, 11), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 7), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 5), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_9_4_pass :
    ∀ e ∈ tableRppW_18_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 19/8`, `M = 128`. -/
def tableRppW_18_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 4, 3, 28), (18, 5, 0, 37), (18, 5, 1, 37),
   (18, 5, 2, 37), (18, 5, 3, 37), (18, 5, 4, 29), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 29), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 24), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 18), (18, 12, 0, 19),
   (18, 12, 1, 19), (18, 12, 2, 19), (18, 12, 3, 19), (18, 12, 4, 19), (18, 12, 5, 19),
   (18, 12, 6, 19), (18, 12, 7, 19), (18, 12, 8, 19), (18, 12, 9, 19), (18, 12, 10, 19),
   (18, 12, 11, 14), (18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15),
   (18, 13, 4, 15), (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15),
   (18, 13, 9, 15), (18, 13, 10, 15), (18, 13, 11, 15), (18, 13, 12, 11), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 7), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 5), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_19_8_pass :
    ∀ e ∈ tableRppW_18_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 5/2`, `M = 128`. -/
def tableRppW_18_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 4, 3, 28), (18, 5, 0, 37), (18, 5, 1, 37),
   (18, 5, 2, 37), (18, 5, 3, 37), (18, 5, 4, 29), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 29), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 24), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 18), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 15), (18, 13, 1, 15), (18, 13, 2, 15), (18, 13, 3, 15),
   (18, 13, 4, 15), (18, 13, 5, 15), (18, 13, 6, 15), (18, 13, 7, 15), (18, 13, 8, 15),
   (18, 13, 9, 15), (18, 13, 10, 15), (18, 13, 11, 15), (18, 13, 12, 10), (18, 14, 0, 11),
   (18, 14, 1, 11), (18, 14, 2, 11), (18, 14, 3, 11), (18, 14, 4, 11), (18, 14, 5, 11),
   (18, 14, 6, 11), (18, 14, 7, 11), (18, 14, 8, 11), (18, 14, 9, 11), (18, 14, 10, 11),
   (18, 14, 11, 11), (18, 14, 12, 11), (18, 14, 13, 7), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 5), (18, 15, 14, 3), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_5_2_pass :
    ∀ e ∈ tableRppW_18_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 21/8`, `M = 128`. -/
def tableRppW_18_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 4, 3, 28), (18, 5, 0, 37), (18, 5, 1, 37),
   (18, 5, 2, 37), (18, 5, 3, 37), (18, 5, 4, 29), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 29), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 24), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 18), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_21_8_pass :
    ∀ e ∈ tableRppW_18_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 43/16`, `M = 128`. -/
def tableRppW_18_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 4, 3, 28), (18, 5, 0, 37), (18, 5, 1, 37),
   (18, 5, 2, 37), (18, 5, 3, 37), (18, 5, 4, 29), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 29), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 24), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 18), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 2), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_43_16_pass :
    ∀ e ∈ tableRppW_18_43_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 11/4`, `M = 128`. -/
def tableRppW_18_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 37), (18, 4, 1, 37), (18, 4, 2, 37), (18, 4, 3, 28), (18, 5, 0, 37), (18, 5, 1, 37),
   (18, 5, 2, 37), (18, 5, 3, 37), (18, 5, 4, 29), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 29), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 24), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 18), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 7), (18, 15, 1, 7),
   (18, 15, 2, 7), (18, 15, 3, 7), (18, 15, 4, 7), (18, 15, 5, 7), (18, 15, 6, 7), (18, 15, 7, 7),
   (18, 15, 8, 7), (18, 15, 9, 7), (18, 15, 10, 7), (18, 15, 11, 7), (18, 15, 12, 7),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_11_4_pass :
    ∀ e ∈ tableRppW_18_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 45/16`, `M = 128`. -/
def tableRppW_18_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 37), (18, 5, 1, 37),
   (18, 5, 2, 37), (18, 5, 3, 37), (18, 5, 4, 28), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 29), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 24), (18, 10, 0, 26), (18, 10, 1, 26),
   (18, 10, 2, 26), (18, 10, 3, 26), (18, 10, 4, 26), (18, 10, 5, 26), (18, 10, 6, 26),
   (18, 10, 7, 26), (18, 10, 8, 26), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 18), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_45_16_pass :
    ∀ e ∈ tableRppW_18_45_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 23/8`, `M = 128`. -/
def tableRppW_18_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 28), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 28), (18, 8, 0, 32), (18, 8, 1, 32),
   (18, 8, 2, 32), (18, 8, 3, 32), (18, 8, 4, 32), (18, 8, 5, 32), (18, 8, 6, 32), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 24), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_23_8_pass :
    ∀ e ∈ tableRppW_18_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 47/16`, `M = 128`. -/
def tableRppW_18_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 36), (18, 6, 1, 36), (18, 6, 2, 36),
   (18, 6, 3, 36), (18, 6, 4, 36), (18, 6, 5, 28), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 28), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_47_16_pass :
    ∀ e ∈ tableRppW_18_47_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 3/1`, `M = 128`. -/
def tableRppW_18_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_3_1_pass :
    ∀ e ∈ tableRppW_18_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 49/16`, `M = 128`. -/
def tableRppW_18_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 26),
   (18, 9, 0, 29), (18, 9, 1, 29), (18, 9, 2, 29), (18, 9, 3, 29), (18, 9, 4, 29), (18, 9, 5, 29),
   (18, 9, 6, 29), (18, 9, 7, 29), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 21), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_49_16_pass :
    ∀ e ∈ tableRppW_18_49_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 25/8`, `M = 128`. -/
def tableRppW_18_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 26),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_25_8_pass :
    ∀ e ∈ tableRppW_18_25_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 51/16`, `M = 128`. -/
def tableRppW_18_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 26),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_51_16_pass :
    ∀ e ∈ tableRppW_18_51_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 13/4`, `M = 128`. -/
def tableRppW_18_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 34), (18, 7, 1, 34), (18, 7, 2, 34),
   (18, 7, 3, 34), (18, 7, 4, 34), (18, 7, 5, 34), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 26),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_13_4_pass :
    ∀ e ∈ tableRppW_18_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 53/16`, `M = 128`. -/
def tableRppW_18_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 2), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 1),
   (18, 16, 14, 0)]

theorem tableRppW_18_53_16_pass :
    ∀ e ∈ tableRppW_18_53_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 27/8`, `M = 128`. -/
def tableRppW_18_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 22), (18, 11, 1, 22),
   (18, 11, 2, 22), (18, 11, 3, 22), (18, 11, 4, 22), (18, 11, 5, 22), (18, 11, 6, 22),
   (18, 11, 7, 22), (18, 11, 8, 22), (18, 11, 9, 22), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 14), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_27_8_pass :
    ∀ e ∈ tableRppW_18_27_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 55/16`, `M = 128`. -/
def tableRppW_18_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_55_16_pass :
    ∀ e ∈ tableRppW_18_55_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 7/2`, `M = 128`. -/
def tableRppW_18_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_7_2_pass :
    ∀ e ∈ tableRppW_18_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 57/16`, `M = 128`. -/
def tableRppW_18_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_57_16_pass :
    ∀ e ∈ tableRppW_18_57_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 29/8`, `M = 128`. -/
def tableRppW_18_29_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_29_8_pass :
    ∀ e ∈ tableRppW_18_29_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((29 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 59/16`, `M = 128`. -/
def tableRppW_18_59_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_59_16_pass :
    ∀ e ∈ tableRppW_18_59_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((59 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 15/4`, `M = 128`. -/
def tableRppW_18_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 18),
   (18, 12, 1, 18), (18, 12, 2, 18), (18, 12, 3, 18), (18, 12, 4, 18), (18, 12, 5, 18),
   (18, 12, 6, 18), (18, 12, 7, 18), (18, 12, 8, 18), (18, 12, 9, 18), (18, 12, 10, 18),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 10), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_15_4_pass :
    ∀ e ∈ tableRppW_18_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 61/16`, `M = 128`. -/
def tableRppW_18_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 9), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_61_16_pass :
    ∀ e ∈ tableRppW_18_61_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 31/8`, `M = 128`. -/
def tableRppW_18_31_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 9), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_31_8_pass :
    ∀ e ∈ tableRppW_18_31_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 63/16`, `M = 128`. -/
def tableRppW_18_63_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 9), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_63_16_pass :
    ∀ e ∈ tableRppW_18_63_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((63 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 4/1`, `M = 128`. -/
def tableRppW_18_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 35), (18, 6, 1, 35), (18, 6, 2, 35),
   (18, 6, 3, 35), (18, 6, 4, 35), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 27), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 9), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 2), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_4_1_pass :
    ∀ e ∈ tableRppW_18_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 65/16`, `M = 128`. -/
def tableRppW_18_65_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34), (18, 6, 1, 34), (18, 6, 2, 34),
   (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 26), (18, 8, 0, 31), (18, 8, 1, 31),
   (18, 8, 2, 31), (18, 8, 3, 31), (18, 8, 4, 31), (18, 8, 5, 31), (18, 8, 6, 31), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 23), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 13), (18, 13, 0, 14), (18, 13, 1, 14), (18, 13, 2, 14), (18, 13, 3, 14),
   (18, 13, 4, 14), (18, 13, 5, 14), (18, 13, 6, 14), (18, 13, 7, 14), (18, 13, 8, 14),
   (18, 13, 9, 14), (18, 13, 10, 14), (18, 13, 11, 14), (18, 13, 12, 9), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 6), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 1), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0),
   (18, 16, 14, 0)]

theorem tableRppW_18_65_16_pass :
    ∀ e ∈ tableRppW_18_65_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 33/8`, `M = 128`. -/
def tableRppW_18_33_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34), (18, 6, 1, 34), (18, 6, 2, 34),
   (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 26), (18, 8, 0, 30), (18, 8, 1, 30),
   (18, 8, 2, 30), (18, 8, 3, 30), (18, 8, 4, 30), (18, 8, 5, 30), (18, 8, 6, 30), (18, 8, 7, 25),
   (18, 9, 0, 28), (18, 9, 1, 28), (18, 9, 2, 28), (18, 9, 3, 28), (18, 9, 4, 28), (18, 9, 5, 28),
   (18, 9, 6, 28), (18, 9, 7, 28), (18, 9, 8, 22), (18, 10, 0, 25), (18, 10, 1, 25),
   (18, 10, 2, 25), (18, 10, 3, 25), (18, 10, 4, 25), (18, 10, 5, 25), (18, 10, 6, 25),
   (18, 10, 7, 25), (18, 10, 8, 25), (18, 10, 9, 20), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 17), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 13), (18, 13, 0, 13), (18, 13, 1, 13), (18, 13, 2, 13), (18, 13, 3, 13),
   (18, 13, 4, 13), (18, 13, 5, 13), (18, 13, 6, 13), (18, 13, 7, 13), (18, 13, 8, 13),
   (18, 13, 9, 13), (18, 13, 10, 13), (18, 13, 11, 13), (18, 13, 12, 9), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 5), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 5), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 1), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0)]

theorem tableRppW_18_33_8_pass :
    ∀ e ∈ tableRppW_18_33_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 9/2`, `M = 128`. -/
def tableRppW_18_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34), (18, 6, 1, 34), (18, 6, 2, 34),
   (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28), (18, 7, 0, 33), (18, 7, 1, 33), (18, 7, 2, 33),
   (18, 7, 3, 33), (18, 7, 4, 33), (18, 7, 5, 33), (18, 7, 6, 26), (18, 8, 0, 30), (18, 8, 1, 30),
   (18, 8, 2, 30), (18, 8, 3, 30), (18, 8, 4, 30), (18, 8, 5, 30), (18, 8, 6, 30), (18, 8, 7, 25),
   (18, 9, 0, 27), (18, 9, 1, 27), (18, 9, 2, 27), (18, 9, 3, 27), (18, 9, 4, 27), (18, 9, 5, 27),
   (18, 9, 6, 27), (18, 9, 7, 27), (18, 9, 8, 22), (18, 10, 0, 24), (18, 10, 1, 24),
   (18, 10, 2, 24), (18, 10, 3, 24), (18, 10, 4, 24), (18, 10, 5, 24), (18, 10, 6, 24),
   (18, 10, 7, 24), (18, 10, 8, 24), (18, 10, 9, 19), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 16), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 13), (18, 13, 0, 13), (18, 13, 1, 13), (18, 13, 2, 13), (18, 13, 3, 13),
   (18, 13, 4, 13), (18, 13, 5, 13), (18, 13, 6, 13), (18, 13, 7, 13), (18, 13, 8, 13),
   (18, 13, 9, 13), (18, 13, 10, 13), (18, 13, 11, 13), (18, 13, 12, 9), (18, 14, 0, 10),
   (18, 14, 1, 10), (18, 14, 2, 10), (18, 14, 3, 10), (18, 14, 4, 10), (18, 14, 5, 10),
   (18, 14, 6, 10), (18, 14, 7, 10), (18, 14, 8, 10), (18, 14, 9, 10), (18, 14, 10, 10),
   (18, 14, 11, 10), (18, 14, 12, 10), (18, 14, 13, 5), (18, 15, 0, 6), (18, 15, 1, 6),
   (18, 15, 2, 6), (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6),
   (18, 15, 8, 6), (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6),
   (18, 15, 13, 4), (18, 15, 14, 2), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2),
   (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 2),
   (18, 16, 9, 1), (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0)]

theorem tableRppW_18_9_2_pass :
    ∀ e ∈ tableRppW_18_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 5/1`, `M = 128`. -/
def tableRppW_18_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34), (18, 6, 1, 34), (18, 6, 2, 34),
   (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28), (18, 7, 0, 32), (18, 7, 1, 32), (18, 7, 2, 32),
   (18, 7, 3, 32), (18, 7, 4, 32), (18, 7, 5, 32), (18, 7, 6, 26), (18, 8, 0, 30), (18, 8, 1, 30),
   (18, 8, 2, 30), (18, 8, 3, 30), (18, 8, 4, 30), (18, 8, 5, 30), (18, 8, 6, 30), (18, 8, 7, 24),
   (18, 9, 0, 27), (18, 9, 1, 27), (18, 9, 2, 27), (18, 9, 3, 27), (18, 9, 4, 27), (18, 9, 5, 27),
   (18, 9, 6, 27), (18, 9, 7, 27), (18, 9, 8, 22), (18, 10, 0, 24), (18, 10, 1, 24),
   (18, 10, 2, 24), (18, 10, 3, 24), (18, 10, 4, 24), (18, 10, 5, 24), (18, 10, 6, 24),
   (18, 10, 7, 24), (18, 10, 8, 24), (18, 10, 9, 19), (18, 11, 0, 21), (18, 11, 1, 21),
   (18, 11, 2, 21), (18, 11, 3, 21), (18, 11, 4, 21), (18, 11, 5, 21), (18, 11, 6, 21),
   (18, 11, 7, 21), (18, 11, 8, 21), (18, 11, 9, 21), (18, 11, 10, 16), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 13), (18, 13, 0, 13), (18, 13, 1, 13), (18, 13, 2, 13), (18, 13, 3, 13),
   (18, 13, 4, 13), (18, 13, 5, 13), (18, 13, 6, 13), (18, 13, 7, 13), (18, 13, 8, 13),
   (18, 13, 9, 13), (18, 13, 10, 13), (18, 13, 11, 13), (18, 13, 12, 9), (18, 14, 0, 9),
   (18, 14, 1, 9), (18, 14, 2, 9), (18, 14, 3, 9), (18, 14, 4, 9), (18, 14, 5, 9), (18, 14, 6, 9),
   (18, 14, 7, 9), (18, 14, 8, 9), (18, 14, 9, 9), (18, 14, 10, 9), (18, 14, 11, 9),
   (18, 14, 12, 9), (18, 14, 13, 5), (18, 15, 0, 6), (18, 15, 1, 6), (18, 15, 2, 6),
   (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6), (18, 15, 8, 6),
   (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6), (18, 15, 13, 4),
   (18, 15, 14, 1), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2), (18, 16, 3, 2), (18, 16, 4, 2),
   (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 1), (18, 16, 9, 1), (18, 16, 10, 1),
   (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0)]

theorem tableRppW_18_5_1_pass :
    ∀ e ∈ tableRppW_18_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 11/2`, `M = 128`. -/
def tableRppW_18_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34), (18, 6, 1, 34), (18, 6, 2, 34),
   (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28), (18, 7, 0, 32), (18, 7, 1, 32), (18, 7, 2, 32),
   (18, 7, 3, 32), (18, 7, 4, 32), (18, 7, 5, 32), (18, 7, 6, 26), (18, 8, 0, 30), (18, 8, 1, 30),
   (18, 8, 2, 30), (18, 8, 3, 30), (18, 8, 4, 30), (18, 8, 5, 30), (18, 8, 6, 30), (18, 8, 7, 24),
   (18, 9, 0, 27), (18, 9, 1, 27), (18, 9, 2, 27), (18, 9, 3, 27), (18, 9, 4, 27), (18, 9, 5, 27),
   (18, 9, 6, 27), (18, 9, 7, 27), (18, 9, 8, 22), (18, 10, 0, 24), (18, 10, 1, 24),
   (18, 10, 2, 24), (18, 10, 3, 24), (18, 10, 4, 24), (18, 10, 5, 24), (18, 10, 6, 24),
   (18, 10, 7, 24), (18, 10, 8, 24), (18, 10, 9, 19), (18, 11, 0, 20), (18, 11, 1, 20),
   (18, 11, 2, 20), (18, 11, 3, 20), (18, 11, 4, 20), (18, 11, 5, 20), (18, 11, 6, 20),
   (18, 11, 7, 20), (18, 11, 8, 20), (18, 11, 9, 20), (18, 11, 10, 16), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 12), (18, 13, 0, 13), (18, 13, 1, 13), (18, 13, 2, 13), (18, 13, 3, 13),
   (18, 13, 4, 13), (18, 13, 5, 13), (18, 13, 6, 13), (18, 13, 7, 13), (18, 13, 8, 13),
   (18, 13, 9, 13), (18, 13, 10, 13), (18, 13, 11, 13), (18, 13, 12, 9), (18, 14, 0, 9),
   (18, 14, 1, 9), (18, 14, 2, 9), (18, 14, 3, 9), (18, 14, 4, 9), (18, 14, 5, 9), (18, 14, 6, 9),
   (18, 14, 7, 9), (18, 14, 8, 9), (18, 14, 9, 9), (18, 14, 10, 9), (18, 14, 11, 9),
   (18, 14, 12, 9), (18, 14, 13, 5), (18, 15, 0, 6), (18, 15, 1, 6), (18, 15, 2, 6),
   (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6), (18, 15, 8, 6),
   (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6), (18, 15, 13, 4),
   (18, 15, 14, 1), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2), (18, 16, 3, 2), (18, 16, 4, 2),
   (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 2), (18, 16, 8, 1), (18, 16, 9, 1), (18, 16, 10, 1),
   (18, 16, 11, 1), (18, 16, 12, 1), (18, 16, 13, 0)]

theorem tableRppW_18_11_2_pass :
    ∀ e ∈ tableRppW_18_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 6/1`, `M = 128`. -/
def tableRppW_18_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34), (18, 6, 1, 34), (18, 6, 2, 34),
   (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28), (18, 7, 0, 32), (18, 7, 1, 32), (18, 7, 2, 32),
   (18, 7, 3, 32), (18, 7, 4, 32), (18, 7, 5, 32), (18, 7, 6, 26), (18, 8, 0, 29), (18, 8, 1, 29),
   (18, 8, 2, 29), (18, 8, 3, 29), (18, 8, 4, 29), (18, 8, 5, 29), (18, 8, 6, 29), (18, 8, 7, 24),
   (18, 9, 0, 27), (18, 9, 1, 27), (18, 9, 2, 27), (18, 9, 3, 27), (18, 9, 4, 27), (18, 9, 5, 27),
   (18, 9, 6, 27), (18, 9, 7, 27), (18, 9, 8, 21), (18, 10, 0, 24), (18, 10, 1, 24),
   (18, 10, 2, 24), (18, 10, 3, 24), (18, 10, 4, 24), (18, 10, 5, 24), (18, 10, 6, 24),
   (18, 10, 7, 24), (18, 10, 8, 24), (18, 10, 9, 19), (18, 11, 0, 20), (18, 11, 1, 20),
   (18, 11, 2, 20), (18, 11, 3, 20), (18, 11, 4, 20), (18, 11, 5, 20), (18, 11, 6, 20),
   (18, 11, 7, 20), (18, 11, 8, 20), (18, 11, 9, 20), (18, 11, 10, 16), (18, 12, 0, 17),
   (18, 12, 1, 17), (18, 12, 2, 17), (18, 12, 3, 17), (18, 12, 4, 17), (18, 12, 5, 17),
   (18, 12, 6, 17), (18, 12, 7, 17), (18, 12, 8, 17), (18, 12, 9, 17), (18, 12, 10, 17),
   (18, 12, 11, 12), (18, 13, 0, 13), (18, 13, 1, 13), (18, 13, 2, 13), (18, 13, 3, 13),
   (18, 13, 4, 13), (18, 13, 5, 13), (18, 13, 6, 13), (18, 13, 7, 13), (18, 13, 8, 13),
   (18, 13, 9, 13), (18, 13, 10, 13), (18, 13, 11, 13), (18, 13, 12, 9), (18, 14, 0, 9),
   (18, 14, 1, 9), (18, 14, 2, 9), (18, 14, 3, 9), (18, 14, 4, 9), (18, 14, 5, 9), (18, 14, 6, 9),
   (18, 14, 7, 9), (18, 14, 8, 9), (18, 14, 9, 9), (18, 14, 10, 9), (18, 14, 11, 9),
   (18, 14, 12, 9), (18, 14, 13, 5), (18, 15, 0, 6), (18, 15, 1, 6), (18, 15, 2, 6),
   (18, 15, 3, 6), (18, 15, 4, 6), (18, 15, 5, 6), (18, 15, 6, 6), (18, 15, 7, 6), (18, 15, 8, 6),
   (18, 15, 9, 6), (18, 15, 10, 6), (18, 15, 11, 6), (18, 15, 12, 6), (18, 15, 13, 4),
   (18, 15, 14, 1), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2), (18, 16, 3, 2), (18, 16, 4, 2),
   (18, 16, 5, 2), (18, 16, 6, 2), (18, 16, 7, 1), (18, 16, 8, 1), (18, 16, 9, 1), (18, 16, 10, 1),
   (18, 16, 11, 1), (18, 16, 12, 0), (18, 16, 13, 0)]

theorem tableRppW_18_6_1_pass :
    ∀ e ∈ tableRppW_18_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 7/1`, `M = 128`. -/
def tableRppW_18_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34), (18, 6, 1, 34), (18, 6, 2, 34),
   (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28), (18, 7, 0, 32), (18, 7, 1, 32), (18, 7, 2, 32),
   (18, 7, 3, 32), (18, 7, 4, 32), (18, 7, 5, 32), (18, 7, 6, 26), (18, 8, 0, 29), (18, 8, 1, 29),
   (18, 8, 2, 29), (18, 8, 3, 29), (18, 8, 4, 29), (18, 8, 5, 29), (18, 8, 6, 29), (18, 8, 7, 24),
   (18, 9, 0, 27), (18, 9, 1, 27), (18, 9, 2, 27), (18, 9, 3, 27), (18, 9, 4, 27), (18, 9, 5, 27),
   (18, 9, 6, 27), (18, 9, 7, 27), (18, 9, 8, 21), (18, 10, 0, 23), (18, 10, 1, 23),
   (18, 10, 2, 23), (18, 10, 3, 23), (18, 10, 4, 23), (18, 10, 5, 23), (18, 10, 6, 23),
   (18, 10, 7, 23), (18, 10, 8, 23), (18, 10, 9, 19), (18, 11, 0, 20), (18, 11, 1, 20),
   (18, 11, 2, 20), (18, 11, 3, 20), (18, 11, 4, 20), (18, 11, 5, 20), (18, 11, 6, 20),
   (18, 11, 7, 20), (18, 11, 8, 20), (18, 11, 9, 20), (18, 11, 10, 15), (18, 12, 0, 16),
   (18, 12, 1, 16), (18, 12, 2, 16), (18, 12, 3, 16), (18, 12, 4, 16), (18, 12, 5, 16),
   (18, 12, 6, 16), (18, 12, 7, 16), (18, 12, 8, 16), (18, 12, 9, 16), (18, 12, 10, 16),
   (18, 12, 11, 12), (18, 13, 0, 13), (18, 13, 1, 13), (18, 13, 2, 13), (18, 13, 3, 13),
   (18, 13, 4, 13), (18, 13, 5, 13), (18, 13, 6, 13), (18, 13, 7, 13), (18, 13, 8, 13),
   (18, 13, 9, 13), (18, 13, 10, 13), (18, 13, 11, 13), (18, 13, 12, 8), (18, 14, 0, 9),
   (18, 14, 1, 9), (18, 14, 2, 9), (18, 14, 3, 9), (18, 14, 4, 9), (18, 14, 5, 9), (18, 14, 6, 9),
   (18, 14, 7, 9), (18, 14, 8, 9), (18, 14, 9, 9), (18, 14, 10, 9), (18, 14, 11, 9),
   (18, 14, 12, 9), (18, 14, 13, 5), (18, 15, 0, 5), (18, 15, 1, 5), (18, 15, 2, 5),
   (18, 15, 3, 5), (18, 15, 4, 5), (18, 15, 5, 5), (18, 15, 6, 5), (18, 15, 7, 5), (18, 15, 8, 5),
   (18, 15, 9, 5), (18, 15, 10, 5), (18, 15, 11, 5), (18, 15, 12, 5), (18, 15, 13, 4),
   (18, 15, 14, 1), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2), (18, 16, 3, 2), (18, 16, 4, 2),
   (18, 16, 5, 2), (18, 16, 6, 1), (18, 16, 7, 1), (18, 16, 8, 1), (18, 16, 9, 1), (18, 16, 10, 1),
   (18, 16, 11, 1), (18, 16, 12, 0), (18, 16, 13, 0)]

theorem tableRppW_18_7_1_pass :
    ∀ e ∈ tableRppW_18_7_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 18`, `W_hi = 9/1`, `M = 128`. -/
def tableRppW_18_9_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 34), (18, 2, 1, 21), (18, 3, 0, 36), (18, 3, 1, 36), (18, 3, 2, 26),
   (18, 4, 0, 36), (18, 4, 1, 36), (18, 4, 2, 36), (18, 4, 3, 28), (18, 5, 0, 36), (18, 5, 1, 36),
   (18, 5, 2, 36), (18, 5, 3, 36), (18, 5, 4, 28), (18, 6, 0, 34), (18, 6, 1, 34), (18, 6, 2, 34),
   (18, 6, 3, 34), (18, 6, 4, 34), (18, 6, 5, 28), (18, 7, 0, 32), (18, 7, 1, 32), (18, 7, 2, 32),
   (18, 7, 3, 32), (18, 7, 4, 32), (18, 7, 5, 32), (18, 7, 6, 26), (18, 8, 0, 29), (18, 8, 1, 29),
   (18, 8, 2, 29), (18, 8, 3, 29), (18, 8, 4, 29), (18, 8, 5, 29), (18, 8, 6, 29), (18, 8, 7, 24),
   (18, 9, 0, 27), (18, 9, 1, 27), (18, 9, 2, 27), (18, 9, 3, 27), (18, 9, 4, 27), (18, 9, 5, 27),
   (18, 9, 6, 27), (18, 9, 7, 27), (18, 9, 8, 21), (18, 10, 0, 23), (18, 10, 1, 23),
   (18, 10, 2, 23), (18, 10, 3, 23), (18, 10, 4, 23), (18, 10, 5, 23), (18, 10, 6, 23),
   (18, 10, 7, 23), (18, 10, 8, 23), (18, 10, 9, 19), (18, 11, 0, 20), (18, 11, 1, 20),
   (18, 11, 2, 20), (18, 11, 3, 20), (18, 11, 4, 20), (18, 11, 5, 20), (18, 11, 6, 20),
   (18, 11, 7, 20), (18, 11, 8, 20), (18, 11, 9, 20), (18, 11, 10, 15), (18, 12, 0, 16),
   (18, 12, 1, 16), (18, 12, 2, 16), (18, 12, 3, 16), (18, 12, 4, 16), (18, 12, 5, 16),
   (18, 12, 6, 16), (18, 12, 7, 16), (18, 12, 8, 16), (18, 12, 9, 16), (18, 12, 10, 16),
   (18, 12, 11, 12), (18, 13, 0, 12), (18, 13, 1, 12), (18, 13, 2, 12), (18, 13, 3, 12),
   (18, 13, 4, 12), (18, 13, 5, 12), (18, 13, 6, 12), (18, 13, 7, 12), (18, 13, 8, 12),
   (18, 13, 9, 12), (18, 13, 10, 12), (18, 13, 11, 12), (18, 13, 12, 8), (18, 14, 0, 9),
   (18, 14, 1, 9), (18, 14, 2, 9), (18, 14, 3, 9), (18, 14, 4, 9), (18, 14, 5, 9), (18, 14, 6, 9),
   (18, 14, 7, 9), (18, 14, 8, 9), (18, 14, 9, 9), (18, 14, 10, 9), (18, 14, 11, 9),
   (18, 14, 12, 9), (18, 14, 13, 4), (18, 15, 0, 5), (18, 15, 1, 5), (18, 15, 2, 5),
   (18, 15, 3, 5), (18, 15, 4, 5), (18, 15, 5, 5), (18, 15, 6, 5), (18, 15, 7, 5), (18, 15, 8, 5),
   (18, 15, 9, 5), (18, 15, 10, 5), (18, 15, 11, 5), (18, 15, 12, 5), (18, 15, 13, 4),
   (18, 15, 14, 1), (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2), (18, 16, 3, 2), (18, 16, 4, 2),
   (18, 16, 5, 1), (18, 16, 6, 1), (18, 16, 7, 1), (18, 16, 8, 1), (18, 16, 9, 1), (18, 16, 10, 1),
   (18, 16, 11, 1), (18, 16, 12, 0), (18, 16, 13, 0)]

theorem tableRppW_18_9_1_pass :
    ∀ e ∈ tableRppW_18_9_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_18_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 19`) -/

def certRowsW_19_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 43), (19, 5, 1, 43), (19, 5, 2, 43), (19, 5, 3, 43), (19, 6, 5, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_8_c0_pass :
    ∀ e ∈ certRowsW_19_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_19_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 39), (19, 8, 1, 39), (19, 8, 2, 39), (19, 8, 3, 39), (19, 8, 4, 39), (19, 8, 5, 39),
   (19, 8, 6, 39), (19, 9, 8, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_8_c1_pass :
    ∀ e ∈ certRowsW_19_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_19_5_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 26), (19, 12, 1, 26), (19, 12, 2, 26), (19, 12, 3, 26), (19, 12, 4, 26),
   (19, 12, 5, 26), (19, 12, 6, 26), (19, 12, 7, 26), (19, 12, 8, 26), (19, 12, 9, 26),
   (19, 12, 10, 26), (19, 13, 0, 22), (19, 13, 1, 22), (19, 13, 2, 22), (19, 13, 3, 22),
   (19, 13, 4, 22), (19, 13, 5, 22), (19, 13, 6, 22), (19, 13, 7, 22), (19, 13, 8, 22),
   (19, 13, 9, 22), (19, 13, 10, 22), (19, 13, 11, 22), (19, 13, 12, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_8_c2_pass :
    ∀ e ∈ certRowsW_19_5_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_8_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_19_5_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 13, 14), (19, 16, 14, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_8_c3_pass :
    ∀ e ∈ certRowsW_19_5_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_8_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_19_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 41), (19, 7, 1, 41), (19, 7, 2, 41), (19, 7, 3, 41), (19, 7, 4, 41), (19, 7, 5, 41),
   (19, 8, 7, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_4_c0_pass :
    ∀ e ∈ certRowsW_19_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_19_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 36), (19, 9, 1, 36), (19, 9, 2, 36), (19, 9, 3, 36), (19, 9, 4, 36), (19, 9, 5, 36),
   (19, 9, 6, 36), (19, 9, 7, 36), (19, 10, 0, 33), (19, 10, 1, 33), (19, 10, 2, 33),
   (19, 10, 3, 33), (19, 10, 4, 33), (19, 10, 5, 33), (19, 10, 6, 33), (19, 10, 7, 33),
   (19, 10, 8, 33), (19, 10, 9, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_4_c1_pass :
    ∀ e ∈ certRowsW_19_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_19_3_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 10, 25), (19, 16, 0, 9), (19, 16, 1, 9), (19, 16, 2, 9), (19, 16, 3, 9),
   (19, 16, 4, 9), (19, 16, 5, 9), (19, 16, 6, 9), (19, 16, 7, 9), (19, 16, 8, 9), (19, 16, 9, 9),
   (19, 16, 10, 9), (19, 16, 11, 9), (19, 16, 12, 9), (19, 16, 13, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_4_c2_pass :
    ∀ e ∈ certRowsW_19_3_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_4_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_19_3_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 16, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_4_c3_pass :
    ∀ e ∈ certRowsW_19_3_4_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_4_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_19_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 42), (19, 4, 1, 42), (19, 4, 2, 42), (19, 5, 4, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_8_c0_pass :
    ∀ e ∈ certRowsW_19_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_19_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 42), (19, 6, 1, 42), (19, 6, 2, 42), (19, 6, 3, 42), (19, 6, 4, 42), (19, 7, 6, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_8_c1_pass :
    ∀ e ∈ certRowsW_19_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_19_7_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 13), (19, 15, 1, 13), (19, 15, 2, 13), (19, 15, 3, 13), (19, 15, 4, 13),
   (19, 15, 5, 13), (19, 15, 6, 13), (19, 15, 7, 13), (19, 15, 8, 13), (19, 15, 9, 13),
   (19, 15, 10, 13), (19, 15, 11, 13), (19, 15, 12, 13), (19, 15, 13, 13), (19, 16, 15, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_8_c2_pass :
    ∀ e ∈ certRowsW_19_7_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_8_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_19_7_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 15, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_8_c3_pass :
    ∀ e ∈ certRowsW_19_7_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_8_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_19_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 40), (19, 3, 1, 40), (19, 4, 3, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_1_1_c0_pass :
    ∀ e ∈ certRowsW_19_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_19_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 29), (19, 11, 1, 29), (19, 11, 2, 29), (19, 11, 3, 29), (19, 11, 4, 29),
   (19, 11, 5, 29), (19, 11, 6, 29), (19, 11, 7, 29), (19, 11, 8, 29), (19, 11, 9, 29),
   (19, 12, 11, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_1_1_c1_pass :
    ∀ e ∈ certRowsW_19_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_19_1_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 21), (19, 13, 1, 21), (19, 13, 2, 21), (19, 13, 3, 21), (19, 13, 4, 21),
   (19, 13, 5, 21), (19, 13, 6, 21), (19, 13, 7, 21), (19, 13, 8, 21), (19, 13, 9, 21),
   (19, 13, 10, 21), (19, 13, 11, 21), (19, 14, 0, 17), (19, 14, 1, 17), (19, 14, 2, 17),
   (19, 14, 3, 17), (19, 14, 4, 17), (19, 14, 5, 17), (19, 14, 6, 17), (19, 14, 7, 17),
   (19, 14, 8, 17), (19, 14, 9, 17), (19, 14, 10, 17), (19, 14, 11, 17), (19, 14, 12, 17),
   (19, 14, 13, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_1_1_c2_pass :
    ∀ e ∈ certRowsW_19_1_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_1_1_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_19_1_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 14, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_1_1_c3_pass :
    ∀ e ∈ certRowsW_19_1_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_1_1_c3 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_19_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 42), (19, 5, 1, 42), (19, 5, 2, 42), (19, 5, 3, 42), (19, 6, 5, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_8_c0_pass :
    ∀ e ∈ certRowsW_19_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_19_9_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 38), (19, 8, 1, 38), (19, 8, 2, 38), (19, 8, 3, 38), (19, 8, 4, 38), (19, 8, 5, 38),
   (19, 8, 6, 38), (19, 9, 8, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_8_c1_pass :
    ∀ e ∈ certRowsW_19_9_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_8_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_19_9_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 25), (19, 12, 1, 25), (19, 12, 2, 25), (19, 12, 3, 25), (19, 12, 4, 25),
   (19, 12, 5, 25), (19, 12, 6, 25), (19, 12, 7, 25), (19, 12, 8, 25), (19, 12, 9, 25),
   (19, 12, 10, 25), (19, 13, 12, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_8_c2_pass :
    ∀ e ∈ certRowsW_19_9_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_8_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_19_9_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 14, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_8_c3_pass :
    ∀ e ∈ certRowsW_19_9_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_8_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_19_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 36), (19, 3, 2, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_4_c0_pass :
    ∀ e ∈ certRowsW_19_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_19_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 40), (19, 7, 1, 40), (19, 7, 2, 40), (19, 7, 3, 40), (19, 7, 4, 40), (19, 7, 5, 40),
   (19, 8, 7, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_4_c1_pass :
    ∀ e ∈ certRowsW_19_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_19_5_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 32), (19, 10, 1, 32), (19, 10, 2, 32), (19, 10, 3, 32), (19, 10, 4, 32),
   (19, 10, 5, 32), (19, 10, 6, 32), (19, 10, 7, 32), (19, 10, 8, 32), (19, 11, 10, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_4_c2_pass :
    ∀ e ∈ certRowsW_19_5_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_4_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_19_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 35), (19, 9, 1, 35), (19, 9, 2, 35), (19, 9, 3, 35), (19, 9, 4, 35), (19, 9, 5, 35),
   (19, 9, 6, 35), (19, 9, 7, 35), (19, 10, 9, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_11_8_c0_pass :
    ∀ e ∈ certRowsW_19_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_19_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 8), (19, 16, 1, 8), (19, 16, 2, 8), (19, 16, 3, 8), (19, 16, 4, 8), (19, 16, 5, 8),
   (19, 16, 6, 8), (19, 16, 7, 8), (19, 16, 8, 8), (19, 16, 9, 8), (19, 16, 10, 8),
   (19, 16, 11, 8), (19, 16, 12, 8), (19, 16, 13, 8), (19, 17, 16, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_11_8_c1_pass :
    ∀ e ∈ certRowsW_19_11_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_19_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 41), (19, 4, 1, 41), (19, 4, 2, 41), (19, 5, 4, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_2_c0_pass :
    ∀ e ∈ certRowsW_19_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_19_3_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 41), (19, 6, 1, 41), (19, 6, 2, 41), (19, 6, 3, 41), (19, 6, 4, 41), (19, 7, 6, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_2_c1_pass :
    ∀ e ∈ certRowsW_19_3_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_2_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_19_3_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 28), (19, 11, 1, 28), (19, 11, 2, 28), (19, 11, 3, 28), (19, 11, 4, 28),
   (19, 11, 5, 28), (19, 11, 6, 28), (19, 11, 7, 28), (19, 11, 8, 28), (19, 11, 9, 28),
   (19, 12, 11, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_2_c2_pass :
    ∀ e ∈ certRowsW_19_3_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_2_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_19_3_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 12), (19, 15, 1, 12), (19, 15, 2, 12), (19, 15, 3, 12), (19, 15, 4, 12),
   (19, 15, 5, 12), (19, 15, 6, 12), (19, 15, 7, 12), (19, 15, 8, 12), (19, 15, 9, 12),
   (19, 15, 10, 12), (19, 15, 11, 12), (19, 15, 12, 12), (19, 15, 13, 12), (19, 16, 15, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_2_c3_pass :
    ∀ e ∈ certRowsW_19_3_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_2_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_19_3_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 14, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_2_c4_pass :
    ∀ e ∈ certRowsW_19_3_2_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_2_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_19_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 39), (19, 3, 1, 39), (19, 4, 3, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_13_8_c0_pass :
    ∀ e ∈ certRowsW_19_13_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_19_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 24), (19, 12, 1, 24), (19, 12, 2, 24), (19, 12, 3, 24), (19, 12, 4, 24),
   (19, 12, 5, 24), (19, 12, 6, 24), (19, 12, 7, 24), (19, 12, 8, 24), (19, 12, 9, 24),
   (19, 12, 10, 24), (19, 13, 0, 20), (19, 13, 1, 20), (19, 13, 2, 20), (19, 13, 3, 20),
   (19, 13, 4, 20), (19, 13, 5, 20), (19, 13, 6, 20), (19, 13, 7, 20), (19, 13, 8, 20),
   (19, 13, 9, 20), (19, 13, 10, 20), (19, 13, 11, 20), (19, 13, 12, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_13_8_c1_pass :
    ∀ e ∈ certRowsW_19_13_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_19_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 16), (19, 14, 1, 16), (19, 14, 2, 16), (19, 14, 3, 16), (19, 14, 4, 16),
   (19, 14, 5, 16), (19, 14, 6, 16), (19, 14, 7, 16), (19, 14, 8, 16), (19, 14, 9, 16),
   (19, 14, 10, 16), (19, 14, 11, 16), (19, 14, 12, 16), (19, 14, 13, 12), (19, 15, 14, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_13_8_c2_pass :
    ∀ e ∈ certRowsW_19_13_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_19_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 39), (19, 7, 1, 39), (19, 7, 2, 39), (19, 7, 3, 39), (19, 7, 4, 39), (19, 7, 5, 39),
   (19, 8, 0, 37), (19, 8, 1, 37), (19, 8, 2, 37), (19, 8, 3, 37), (19, 8, 4, 37), (19, 8, 5, 37),
   (19, 8, 6, 37), (19, 8, 7, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_4_c0_pass :
    ∀ e ∈ certRowsW_19_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_19_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 8, 29), (19, 17, 15, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_4_c1_pass :
    ∀ e ∈ certRowsW_19_7_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_19_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 41), (19, 5, 1, 41), (19, 5, 2, 41), (19, 5, 3, 41), (19, 6, 5, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_15_8_c0_pass :
    ∀ e ∈ certRowsW_19_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_19_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 31), (19, 10, 1, 31), (19, 10, 2, 31), (19, 10, 3, 31), (19, 10, 4, 31),
   (19, 10, 5, 31), (19, 10, 6, 31), (19, 10, 7, 31), (19, 10, 8, 31), (19, 11, 10, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_15_8_c1_pass :
    ∀ e ∈ certRowsW_19_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_19_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 34), (19, 9, 1, 34), (19, 9, 2, 34), (19, 9, 3, 34), (19, 9, 4, 34), (19, 9, 5, 34),
   (19, 9, 6, 34), (19, 9, 7, 34), (19, 10, 9, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_2_1_c0_pass :
    ∀ e ∈ certRowsW_19_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_19_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 13, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_2_1_c1_pass :
    ∀ e ∈ certRowsW_19_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_19_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 40), (19, 6, 1, 40), (19, 6, 2, 40), (19, 6, 3, 40), (19, 6, 4, 40), (19, 7, 6, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_17_8_c0_pass :
    ∀ e ∈ certRowsW_19_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_19_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 14, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_17_8_c1_pass :
    ∀ e ∈ certRowsW_19_17_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_19_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 4, 0, 40), (19, 4, 1, 40), (19, 4, 2, 40), (19, 5, 4, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_4_c0_pass :
    ∀ e ∈ certRowsW_19_9_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_19_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 27), (19, 11, 1, 27), (19, 11, 2, 27), (19, 11, 3, 27), (19, 11, 4, 27),
   (19, 11, 5, 27), (19, 11, 6, 27), (19, 11, 7, 27), (19, 11, 8, 27), (19, 11, 9, 27),
   (19, 12, 11, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_4_c1_pass :
    ∀ e ∈ certRowsW_19_9_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_19_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 36), (19, 8, 1, 36), (19, 8, 2, 36), (19, 8, 3, 36), (19, 8, 4, 36), (19, 8, 5, 36),
   (19, 8, 6, 36), (19, 9, 8, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_2_c0_pass :
    ∀ e ∈ certRowsW_19_5_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_19_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 23), (19, 12, 1, 23), (19, 12, 2, 23), (19, 12, 3, 23), (19, 12, 4, 23),
   (19, 12, 5, 23), (19, 12, 6, 23), (19, 12, 7, 23), (19, 12, 8, 23), (19, 12, 9, 23),
   (19, 12, 10, 23), (19, 13, 12, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_2_c1_pass :
    ∀ e ∈ certRowsW_19_5_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_19_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 11), (19, 15, 1, 11), (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11),
   (19, 15, 5, 11), (19, 15, 6, 11), (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11),
   (19, 15, 10, 11), (19, 15, 11, 11), (19, 15, 12, 11), (19, 15, 13, 11), (19, 16, 15, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_2_c2_pass :
    ∀ e ∈ certRowsW_19_5_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_19_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 40), (19, 5, 1, 40), (19, 5, 2, 40), (19, 5, 3, 40), (19, 6, 5, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_21_8_c0_pass :
    ∀ e ∈ certRowsW_19_21_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_19_21_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 38), (19, 7, 1, 38), (19, 7, 2, 38), (19, 7, 3, 38), (19, 7, 4, 38), (19, 7, 5, 38),
   (19, 8, 7, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_21_8_c1_pass :
    ∀ e ∈ certRowsW_19_21_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_21_8_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_19_21_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19), (19, 13, 4, 19),
   (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19), (19, 13, 9, 19),
   (19, 13, 10, 19), (19, 13, 11, 19), (19, 14, 0, 15), (19, 14, 1, 15), (19, 14, 2, 15),
   (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15), (19, 14, 6, 15), (19, 14, 7, 15),
   (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15), (19, 14, 11, 15), (19, 14, 12, 15),
   (19, 14, 13, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_21_8_c2_pass :
    ∀ e ∈ certRowsW_19_21_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_21_8_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_19_21_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 14, 7), (19, 17, 12, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_21_8_c3_pass :
    ∀ e ∈ certRowsW_19_21_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_21_8_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_19_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 7), (19, 16, 1, 7), (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7),
   (19, 16, 6, 7), (19, 16, 7, 7), (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7),
   (19, 16, 11, 7), (19, 16, 12, 7), (19, 16, 13, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_43_16_c0_pass :
    ∀ e ∈ certRowsW_19_43_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 43 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_19_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 30), (19, 10, 1, 30), (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30),
   (19, 10, 5, 30), (19, 10, 6, 30), (19, 10, 7, 30), (19, 10, 8, 30), (19, 11, 10, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_11_4_c0_pass :
    ∀ e ∈ certRowsW_19_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_19_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 10, 9, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_45_16_c0_pass :
    ∀ e ∈ certRowsW_19_45_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 45 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_19_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39), (19, 6, 3, 39), (19, 6, 4, 39), (19, 7, 6, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_3_1_c0_pass :
    ∀ e ∈ certRowsW_19_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_19_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 11, 2), (19, 17, 14, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_13_4_c0_pass :
    ∀ e ∈ certRowsW_19_13_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_19_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 26), (19, 11, 1, 26), (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26),
   (19, 11, 5, 26), (19, 11, 6, 26), (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26),
   (19, 12, 11, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_27_8_c0_pass :
    ∀ e ∈ certRowsW_19_27_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 27 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_19_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 8, 0, 35), (19, 8, 1, 35), (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35),
   (19, 8, 6, 35), (19, 9, 8, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_2_c0_pass :
    ∀ e ∈ certRowsW_19_7_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_19_57_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37), (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37),
   (19, 8, 7, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_57_16_c0_pass :
    ∀ e ∈ certRowsW_19_57_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 57 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_57_16_c0 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_19_59_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 39), (19, 5, 1, 39), (19, 5, 2, 39), (19, 5, 3, 39), (19, 6, 5, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_59_16_c0_pass :
    ∀ e ∈ certRowsW_19_59_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 59 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_59_16_c0 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_19_61_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 0, 22), (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22),
   (19, 12, 5, 22), (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22),
   (19, 12, 10, 22), (19, 13, 12, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_61_16_c0_pass :
    ∀ e ∈ certRowsW_19_61_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 61 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_61_16_c0 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_19_31_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 10, 0, 29), (19, 10, 1, 29), (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29),
   (19, 10, 5, 29), (19, 10, 6, 29), (19, 10, 7, 29), (19, 10, 8, 29), (19, 11, 10, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_31_8_c0_pass :
    ∀ e ∈ certRowsW_19_31_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 31 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_31_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 10, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_31_8_c1_pass :
    ∀ e ∈ certRowsW_19_31_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 31 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_31_8_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_19_63_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 10, 9, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_63_16_c0_pass :
    ∀ e ∈ certRowsW_19_63_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 63 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_63_16_c0 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_19_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 15, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_4_1_c0_pass :
    ∀ e ∈ certRowsW_19_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_19_65_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38), (19, 6, 3, 38), (19, 6, 4, 38), (19, 7, 6, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_65_16_c0_pass :
    ∀ e ∈ certRowsW_19_65_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 65 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_65_16_c0 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_19_33_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18), (19, 13, 4, 18),
   (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18), (19, 13, 9, 18),
   (19, 13, 10, 18), (19, 13, 11, 18), (19, 14, 0, 14), (19, 14, 1, 14), (19, 14, 2, 14),
   (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14), (19, 14, 6, 14), (19, 14, 7, 14),
   (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14), (19, 14, 11, 14), (19, 14, 12, 14),
   (19, 14, 13, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_33_8_c0_pass :
    ∀ e ∈ certRowsW_19_33_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_33_8_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_19_33_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 14, 6), (19, 16, 14, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_33_8_c1_pass :
    ∀ e ∈ certRowsW_19_33_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_33_8_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_19_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36), (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36),
   (19, 8, 0, 34), (19, 8, 1, 34), (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34),
   (19, 8, 6, 34), (19, 8, 7, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_2_c0_pass :
    ∀ e ∈ certRowsW_19_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_19_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 8, 26), (19, 11, 0, 25), (19, 11, 1, 25), (19, 11, 2, 25), (19, 11, 3, 25),
   (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25), (19, 11, 7, 25), (19, 11, 8, 25),
   (19, 11, 9, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_2_c1_pass :
    ∀ e ∈ certRowsW_19_9_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_19_9_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 12, 11, 17), (19, 15, 0, 10), (19, 15, 1, 10), (19, 15, 2, 10), (19, 15, 3, 10),
   (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10), (19, 15, 7, 10), (19, 15, 8, 10),
   (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10), (19, 15, 12, 10), (19, 15, 13, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_2_c2_pass :
    ∀ e ∈ certRowsW_19_9_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_19_9_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 15, 2), (19, 17, 9, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_9_2_c3_pass :
    ∀ e ∈ certRowsW_19_9_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_9_2_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_19_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 8, 2), (19, 17, 13, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_5_1_c0_pass :
    ∀ e ∈ certRowsW_19_5_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_19_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 31), (19, 9, 1, 31), (19, 9, 2, 31), (19, 9, 3, 31), (19, 9, 4, 31), (19, 9, 5, 31),
   (19, 9, 6, 31), (19, 9, 7, 31), (19, 10, 0, 28), (19, 10, 1, 28), (19, 10, 2, 28),
   (19, 10, 3, 28), (19, 10, 4, 28), (19, 10, 5, 28), (19, 10, 6, 28), (19, 10, 7, 28),
   (19, 10, 8, 28), (19, 10, 9, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_11_2_c0_pass :
    ∀ e ∈ certRowsW_19_11_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 10, 20), (19, 12, 0, 21), (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21),
   (19, 12, 4, 21), (19, 12, 5, 21), (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21),
   (19, 12, 9, 21), (19, 12, 10, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_11_2_c1_pass :
    ∀ e ∈ certRowsW_19_11_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 12, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_11_2_c2_pass :
    ∀ e ∈ certRowsW_19_11_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_19_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 17), (19, 13, 1, 17), (19, 13, 2, 17), (19, 13, 3, 17), (19, 13, 4, 17),
   (19, 13, 5, 17), (19, 13, 6, 17), (19, 13, 7, 17), (19, 13, 8, 17), (19, 13, 9, 17),
   (19, 13, 10, 17), (19, 13, 11, 17), (19, 14, 13, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_6_1_c0_pass :
    ∀ e ∈ certRowsW_19_6_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 6), (19, 16, 1, 6), (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6),
   (19, 16, 6, 6), (19, 16, 7, 6), (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6),
   (19, 16, 11, 6), (19, 16, 12, 6), (19, 16, 13, 6), (19, 17, 6, 2), (19, 17, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_6_1_c1_pass :
    ∀ e ∈ certRowsW_19_6_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_19_7_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 24), (19, 11, 1, 24), (19, 11, 2, 24), (19, 11, 3, 24), (19, 11, 4, 24),
   (19, 11, 5, 24), (19, 11, 6, 24), (19, 11, 7, 24), (19, 11, 8, 24), (19, 11, 9, 24),
   (19, 12, 11, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_1_c0_pass :
    ∀ e ∈ certRowsW_19_7_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_19_7_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 14, 0, 13), (19, 14, 1, 13), (19, 14, 2, 13), (19, 14, 3, 13), (19, 14, 4, 13),
   (19, 14, 5, 13), (19, 14, 6, 13), (19, 14, 7, 13), (19, 14, 8, 13), (19, 14, 9, 13),
   (19, 14, 10, 13), (19, 14, 11, 13), (19, 14, 12, 13), (19, 15, 14, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_1_c1_pass :
    ∀ e ∈ certRowsW_19_7_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_19_7_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_7_1_c2_pass :
    ∀ e ∈ certRowsW_19_7_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_7_1_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_19_19_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c0_pass :
    ∀ e ∈ certRowsW_19_19_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27), (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39),
   (19, 4, 3, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c1_pass :
    ∀ e ∈ certRowsW_19_19_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 5, 0, 38), (19, 5, 1, 38), (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37),
   (19, 6, 1, 37), (19, 6, 2, 37), (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c2_pass :
    ∀ e ∈ certRowsW_19_19_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 7, 0, 35), (19, 7, 1, 35), (19, 7, 2, 35), (19, 7, 3, 35), (19, 7, 4, 35), (19, 7, 5, 35),
   (19, 7, 6, 29), (19, 8, 0, 33), (19, 8, 1, 33), (19, 8, 2, 33), (19, 8, 3, 33), (19, 8, 4, 33),
   (19, 8, 5, 33), (19, 8, 6, 33), (19, 8, 7, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c3_pass :
    ∀ e ∈ certRowsW_19_19_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 9, 0, 30), (19, 9, 1, 30), (19, 9, 2, 30), (19, 9, 3, 30), (19, 9, 4, 30), (19, 9, 5, 30),
   (19, 9, 6, 30), (19, 9, 7, 30), (19, 9, 8, 25), (19, 10, 0, 27), (19, 10, 1, 27),
   (19, 10, 2, 27), (19, 10, 3, 27), (19, 10, 4, 27), (19, 10, 5, 27), (19, 10, 6, 27),
   (19, 10, 7, 27), (19, 10, 8, 27), (19, 10, 9, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c4_pass :
    ∀ e ∈ certRowsW_19_19_2_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 11, 0, 23), (19, 11, 1, 23), (19, 11, 2, 23), (19, 11, 3, 23), (19, 11, 4, 23),
   (19, 11, 5, 23), (19, 11, 6, 23), (19, 11, 7, 23), (19, 11, 8, 23), (19, 11, 9, 23),
   (19, 11, 10, 19), (19, 12, 0, 20), (19, 12, 1, 20), (19, 12, 2, 20), (19, 12, 3, 20),
   (19, 12, 4, 20), (19, 12, 5, 20), (19, 12, 6, 20), (19, 12, 7, 20), (19, 12, 8, 20),
   (19, 12, 9, 20), (19, 12, 10, 20), (19, 12, 11, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c5_pass :
    ∀ e ∈ certRowsW_19_19_2_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 13, 0, 16), (19, 13, 1, 16), (19, 13, 2, 16), (19, 13, 3, 16), (19, 13, 4, 16),
   (19, 13, 5, 16), (19, 13, 6, 16), (19, 13, 7, 16), (19, 13, 8, 16), (19, 13, 9, 16),
   (19, 13, 10, 16), (19, 13, 11, 16), (19, 13, 12, 12), (19, 14, 0, 12), (19, 14, 1, 12),
   (19, 14, 2, 12), (19, 14, 3, 12), (19, 14, 4, 12), (19, 14, 5, 12), (19, 14, 6, 12),
   (19, 14, 7, 12), (19, 14, 8, 12), (19, 14, 9, 12), (19, 14, 10, 12), (19, 14, 11, 12),
   (19, 14, 12, 12), (19, 14, 13, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c6_pass :
    ∀ e ∈ certRowsW_19_19_2_c6, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 9), (19, 15, 1, 9), (19, 15, 2, 9), (19, 15, 3, 9), (19, 15, 4, 9), (19, 15, 5, 9),
   (19, 15, 6, 9), (19, 15, 7, 9), (19, 15, 8, 9), (19, 15, 9, 9), (19, 15, 10, 9),
   (19, 15, 11, 9), (19, 15, 12, 9), (19, 15, 13, 9), (19, 15, 14, 4), (19, 16, 0, 5),
   (19, 16, 1, 5), (19, 16, 2, 5), (19, 16, 3, 5), (19, 16, 4, 5), (19, 16, 5, 5), (19, 16, 6, 5),
   (19, 16, 7, 5), (19, 16, 8, 5), (19, 16, 9, 5), (19, 16, 10, 5), (19, 16, 11, 5),
   (19, 16, 12, 5), (19, 16, 13, 5), (19, 16, 14, 4), (19, 16, 15, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c7_pass :
    ∀ e ∈ certRowsW_19_19_2_c7, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certRowsW_19_19_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 1),
   (19, 17, 6, 1), (19, 17, 7, 1), (19, 17, 8, 1), (19, 17, 9, 1), (19, 17, 10, 1),
   (19, 17, 11, 1), (19, 17, 12, 1), (19, 17, 13, 0), (19, 17, 14, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_19_19_2_c8_pass :
    ∀ e ∈ certRowsW_19_19_2_c8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 19 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_19_19_2_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((19 : ℚ) / 2) by norm_num] at h

def certTableW_19 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_19_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_19_5_8_c1),
  ((5 : ℚ) / 8, certRowsW_19_5_8_c2),
  ((5 : ℚ) / 8, certRowsW_19_5_8_c3),
  ((3 : ℚ) / 4, certRowsW_19_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_19_3_4_c1),
  ((3 : ℚ) / 4, certRowsW_19_3_4_c2),
  ((3 : ℚ) / 4, certRowsW_19_3_4_c3),
  ((7 : ℚ) / 8, certRowsW_19_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_19_7_8_c1),
  ((7 : ℚ) / 8, certRowsW_19_7_8_c2),
  ((7 : ℚ) / 8, certRowsW_19_7_8_c3),
  ((1 : ℚ), certRowsW_19_1_1_c0),
  ((1 : ℚ), certRowsW_19_1_1_c1),
  ((1 : ℚ), certRowsW_19_1_1_c2),
  ((1 : ℚ), certRowsW_19_1_1_c3),
  ((9 : ℚ) / 8, certRowsW_19_9_8_c0),
  ((9 : ℚ) / 8, certRowsW_19_9_8_c1),
  ((9 : ℚ) / 8, certRowsW_19_9_8_c2),
  ((9 : ℚ) / 8, certRowsW_19_9_8_c3),
  ((5 : ℚ) / 4, certRowsW_19_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_19_5_4_c1),
  ((5 : ℚ) / 4, certRowsW_19_5_4_c2),
  ((11 : ℚ) / 8, certRowsW_19_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_19_11_8_c1),
  ((3 : ℚ) / 2, certRowsW_19_3_2_c0),
  ((3 : ℚ) / 2, certRowsW_19_3_2_c1),
  ((3 : ℚ) / 2, certRowsW_19_3_2_c2),
  ((3 : ℚ) / 2, certRowsW_19_3_2_c3),
  ((3 : ℚ) / 2, certRowsW_19_3_2_c4),
  ((13 : ℚ) / 8, certRowsW_19_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_19_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_19_13_8_c2),
  ((7 : ℚ) / 4, certRowsW_19_7_4_c0),
  ((7 : ℚ) / 4, certRowsW_19_7_4_c1),
  ((15 : ℚ) / 8, certRowsW_19_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_19_15_8_c1),
  ((2 : ℚ), certRowsW_19_2_1_c0),
  ((2 : ℚ), certRowsW_19_2_1_c1),
  ((17 : ℚ) / 8, certRowsW_19_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_19_17_8_c1),
  ((9 : ℚ) / 4, certRowsW_19_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_19_9_4_c1),
  ((5 : ℚ) / 2, certRowsW_19_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_19_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_19_5_2_c2),
  ((21 : ℚ) / 8, certRowsW_19_21_8_c0),
  ((21 : ℚ) / 8, certRowsW_19_21_8_c1),
  ((21 : ℚ) / 8, certRowsW_19_21_8_c2),
  ((21 : ℚ) / 8, certRowsW_19_21_8_c3),
  ((43 : ℚ) / 16, certRowsW_19_43_16_c0),
  ((11 : ℚ) / 4, certRowsW_19_11_4_c0),
  ((45 : ℚ) / 16, certRowsW_19_45_16_c0),
  ((3 : ℚ), certRowsW_19_3_1_c0),
  ((13 : ℚ) / 4, certRowsW_19_13_4_c0),
  ((27 : ℚ) / 8, certRowsW_19_27_8_c0),
  ((7 : ℚ) / 2, certRowsW_19_7_2_c0),
  ((57 : ℚ) / 16, certRowsW_19_57_16_c0),
  ((59 : ℚ) / 16, certRowsW_19_59_16_c0),
  ((61 : ℚ) / 16, certRowsW_19_61_16_c0),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c0),
  ((31 : ℚ) / 8, certRowsW_19_31_8_c1),
  ((63 : ℚ) / 16, certRowsW_19_63_16_c0),
  ((4 : ℚ), certRowsW_19_4_1_c0),
  ((65 : ℚ) / 16, certRowsW_19_65_16_c0),
  ((33 : ℚ) / 8, certRowsW_19_33_8_c0),
  ((33 : ℚ) / 8, certRowsW_19_33_8_c1),
  ((9 : ℚ) / 2, certRowsW_19_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_19_9_2_c1),
  ((9 : ℚ) / 2, certRowsW_19_9_2_c2),
  ((9 : ℚ) / 2, certRowsW_19_9_2_c3),
  ((5 : ℚ), certRowsW_19_5_1_c0),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c1),
  ((11 : ℚ) / 2, certRowsW_19_11_2_c2),
  ((6 : ℚ), certRowsW_19_6_1_c0),
  ((6 : ℚ), certRowsW_19_6_1_c1),
  ((7 : ℚ), certRowsW_19_7_1_c0),
  ((7 : ℚ), certRowsW_19_7_1_c1),
  ((7 : ℚ), certRowsW_19_7_1_c2),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c0),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c1),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c2),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c3),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c4),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c5),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c6),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c7),
  ((19 : ℚ) / 2, certRowsW_19_19_2_c8)
]

theorem certTableW_19_pass :
    ∀ p ∈ certTableW_19, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 p.1 := by
  intro p hp e he
  simp only [certTableW_19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_19_5_8_c0_pass e he
  · exact certRowsW_19_5_8_c1_pass e he
  · exact certRowsW_19_5_8_c2_pass e he
  · exact certRowsW_19_5_8_c3_pass e he
  · exact certRowsW_19_3_4_c0_pass e he
  · exact certRowsW_19_3_4_c1_pass e he
  · exact certRowsW_19_3_4_c2_pass e he
  · exact certRowsW_19_3_4_c3_pass e he
  · exact certRowsW_19_7_8_c0_pass e he
  · exact certRowsW_19_7_8_c1_pass e he
  · exact certRowsW_19_7_8_c2_pass e he
  · exact certRowsW_19_7_8_c3_pass e he
  · exact certRowsW_19_1_1_c0_pass e he
  · exact certRowsW_19_1_1_c1_pass e he
  · exact certRowsW_19_1_1_c2_pass e he
  · exact certRowsW_19_1_1_c3_pass e he
  · exact certRowsW_19_9_8_c0_pass e he
  · exact certRowsW_19_9_8_c1_pass e he
  · exact certRowsW_19_9_8_c2_pass e he
  · exact certRowsW_19_9_8_c3_pass e he
  · exact certRowsW_19_5_4_c0_pass e he
  · exact certRowsW_19_5_4_c1_pass e he
  · exact certRowsW_19_5_4_c2_pass e he
  · exact certRowsW_19_11_8_c0_pass e he
  · exact certRowsW_19_11_8_c1_pass e he
  · exact certRowsW_19_3_2_c0_pass e he
  · exact certRowsW_19_3_2_c1_pass e he
  · exact certRowsW_19_3_2_c2_pass e he
  · exact certRowsW_19_3_2_c3_pass e he
  · exact certRowsW_19_3_2_c4_pass e he
  · exact certRowsW_19_13_8_c0_pass e he
  · exact certRowsW_19_13_8_c1_pass e he
  · exact certRowsW_19_13_8_c2_pass e he
  · exact certRowsW_19_7_4_c0_pass e he
  · exact certRowsW_19_7_4_c1_pass e he
  · exact certRowsW_19_15_8_c0_pass e he
  · exact certRowsW_19_15_8_c1_pass e he
  · exact certRowsW_19_2_1_c0_pass e he
  · exact certRowsW_19_2_1_c1_pass e he
  · exact certRowsW_19_17_8_c0_pass e he
  · exact certRowsW_19_17_8_c1_pass e he
  · exact certRowsW_19_9_4_c0_pass e he
  · exact certRowsW_19_9_4_c1_pass e he
  · exact certRowsW_19_5_2_c0_pass e he
  · exact certRowsW_19_5_2_c1_pass e he
  · exact certRowsW_19_5_2_c2_pass e he
  · exact certRowsW_19_21_8_c0_pass e he
  · exact certRowsW_19_21_8_c1_pass e he
  · exact certRowsW_19_21_8_c2_pass e he
  · exact certRowsW_19_21_8_c3_pass e he
  · exact certRowsW_19_43_16_c0_pass e he
  · exact certRowsW_19_11_4_c0_pass e he
  · exact certRowsW_19_45_16_c0_pass e he
  · exact certRowsW_19_3_1_c0_pass e he
  · exact certRowsW_19_13_4_c0_pass e he
  · exact certRowsW_19_27_8_c0_pass e he
  · exact certRowsW_19_7_2_c0_pass e he
  · exact certRowsW_19_57_16_c0_pass e he
  · exact certRowsW_19_59_16_c0_pass e he
  · exact certRowsW_19_61_16_c0_pass e he
  · exact certRowsW_19_31_8_c0_pass e he
  · exact certRowsW_19_31_8_c1_pass e he
  · exact certRowsW_19_63_16_c0_pass e he
  · exact certRowsW_19_4_1_c0_pass e he
  · exact certRowsW_19_65_16_c0_pass e he
  · exact certRowsW_19_33_8_c0_pass e he
  · exact certRowsW_19_33_8_c1_pass e he
  · exact certRowsW_19_9_2_c0_pass e he
  · exact certRowsW_19_9_2_c1_pass e he
  · exact certRowsW_19_9_2_c2_pass e he
  · exact certRowsW_19_9_2_c3_pass e he
  · exact certRowsW_19_5_1_c0_pass e he
  · exact certRowsW_19_11_2_c0_pass e he
  · exact certRowsW_19_11_2_c1_pass e he
  · exact certRowsW_19_11_2_c2_pass e he
  · exact certRowsW_19_6_1_c0_pass e he
  · exact certRowsW_19_6_1_c1_pass e he
  · exact certRowsW_19_7_1_c0_pass e he
  · exact certRowsW_19_7_1_c1_pass e he
  · exact certRowsW_19_7_1_c2_pass e he
  · exact certRowsW_19_19_2_c0_pass e he
  · exact certRowsW_19_19_2_c1_pass e he
  · exact certRowsW_19_19_2_c2_pass e he
  · exact certRowsW_19_19_2_c3_pass e he
  · exact certRowsW_19_19_2_c4_pass e he
  · exact certRowsW_19_19_2_c5_pass e he
  · exact certRowsW_19_19_2_c6_pass e he
  · exact certRowsW_19_19_2_c7_pass e he
  · exact certRowsW_19_19_2_c8_pass e he

/-! ## Per-Slice Tables (`n = 19`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 5/8`, `M = 128`. -/
def tableRppW_19_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 36), (19, 2, 1, 22), (19, 3, 0, 40), (19, 3, 1, 40), (19, 3, 2, 28),
   (19, 4, 0, 42), (19, 4, 1, 42), (19, 4, 2, 42), (19, 4, 3, 32), (19, 5, 0, 43), (19, 5, 1, 43),
   (19, 5, 2, 43), (19, 5, 3, 43), (19, 5, 4, 34), (19, 6, 0, 42), (19, 6, 1, 42), (19, 6, 2, 42),
   (19, 6, 3, 42), (19, 6, 4, 42), (19, 6, 5, 35), (19, 7, 0, 41), (19, 7, 1, 41), (19, 7, 2, 41),
   (19, 7, 3, 41), (19, 7, 4, 41), (19, 7, 5, 41), (19, 7, 6, 34), (19, 8, 0, 39), (19, 8, 1, 39),
   (19, 8, 2, 39), (19, 8, 3, 39), (19, 8, 4, 39), (19, 8, 5, 39), (19, 8, 6, 39), (19, 8, 7, 33),
   (19, 9, 0, 36), (19, 9, 1, 36), (19, 9, 2, 36), (19, 9, 3, 36), (19, 9, 4, 36), (19, 9, 5, 36),
   (19, 9, 6, 36), (19, 9, 7, 36), (19, 9, 8, 31), (19, 10, 0, 33), (19, 10, 1, 33),
   (19, 10, 2, 33), (19, 10, 3, 33), (19, 10, 4, 33), (19, 10, 5, 33), (19, 10, 6, 33),
   (19, 10, 7, 33), (19, 10, 8, 33), (19, 10, 9, 28), (19, 11, 0, 29), (19, 11, 1, 29),
   (19, 11, 2, 29), (19, 11, 3, 29), (19, 11, 4, 29), (19, 11, 5, 29), (19, 11, 6, 29),
   (19, 11, 7, 29), (19, 11, 8, 29), (19, 11, 9, 29), (19, 11, 10, 25), (19, 12, 0, 26),
   (19, 12, 1, 26), (19, 12, 2, 26), (19, 12, 3, 26), (19, 12, 4, 26), (19, 12, 5, 26),
   (19, 12, 6, 26), (19, 12, 7, 26), (19, 12, 8, 26), (19, 12, 9, 26), (19, 12, 10, 26),
   (19, 12, 11, 21), (19, 13, 0, 22), (19, 13, 1, 22), (19, 13, 2, 22), (19, 13, 3, 22),
   (19, 13, 4, 22), (19, 13, 5, 22), (19, 13, 6, 22), (19, 13, 7, 22), (19, 13, 8, 22),
   (19, 13, 9, 22), (19, 13, 10, 22), (19, 13, 11, 22), (19, 13, 12, 18), (19, 14, 0, 17),
   (19, 14, 1, 17), (19, 14, 2, 17), (19, 14, 3, 17), (19, 14, 4, 17), (19, 14, 5, 17),
   (19, 14, 6, 17), (19, 14, 7, 17), (19, 14, 8, 17), (19, 14, 9, 17), (19, 14, 10, 17),
   (19, 14, 11, 17), (19, 14, 12, 17), (19, 14, 13, 14), (19, 15, 0, 13), (19, 15, 1, 13),
   (19, 15, 2, 13), (19, 15, 3, 13), (19, 15, 4, 13), (19, 15, 5, 13), (19, 15, 6, 13),
   (19, 15, 7, 13), (19, 15, 8, 13), (19, 15, 9, 13), (19, 15, 10, 13), (19, 15, 11, 13),
   (19, 15, 12, 13), (19, 15, 13, 13), (19, 15, 14, 9), (19, 16, 0, 9), (19, 16, 1, 9),
   (19, 16, 2, 9), (19, 16, 3, 9), (19, 16, 4, 9), (19, 16, 5, 9), (19, 16, 6, 9), (19, 16, 7, 9),
   (19, 16, 8, 9), (19, 16, 9, 9), (19, 16, 10, 9), (19, 16, 11, 9), (19, 16, 12, 9),
   (19, 16, 13, 9), (19, 16, 14, 8), (19, 16, 15, 5), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 2), (19, 17, 15, 2), (19, 17, 16, 1)]

theorem tableRppW_19_5_8_pass :
    ∀ e ∈ tableRppW_19_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 3/4`, `M = 128`. -/
def tableRppW_19_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 36), (19, 2, 1, 22), (19, 3, 0, 40), (19, 3, 1, 40), (19, 3, 2, 28),
   (19, 4, 0, 42), (19, 4, 1, 42), (19, 4, 2, 42), (19, 4, 3, 32), (19, 5, 0, 42), (19, 5, 1, 42),
   (19, 5, 2, 42), (19, 5, 3, 42), (19, 5, 4, 34), (19, 6, 0, 42), (19, 6, 1, 42), (19, 6, 2, 42),
   (19, 6, 3, 42), (19, 6, 4, 42), (19, 6, 5, 34), (19, 7, 0, 41), (19, 7, 1, 41), (19, 7, 2, 41),
   (19, 7, 3, 41), (19, 7, 4, 41), (19, 7, 5, 41), (19, 7, 6, 34), (19, 8, 0, 38), (19, 8, 1, 38),
   (19, 8, 2, 38), (19, 8, 3, 38), (19, 8, 4, 38), (19, 8, 5, 38), (19, 8, 6, 38), (19, 8, 7, 33),
   (19, 9, 0, 36), (19, 9, 1, 36), (19, 9, 2, 36), (19, 9, 3, 36), (19, 9, 4, 36), (19, 9, 5, 36),
   (19, 9, 6, 36), (19, 9, 7, 36), (19, 9, 8, 30), (19, 10, 0, 33), (19, 10, 1, 33),
   (19, 10, 2, 33), (19, 10, 3, 33), (19, 10, 4, 33), (19, 10, 5, 33), (19, 10, 6, 33),
   (19, 10, 7, 33), (19, 10, 8, 33), (19, 10, 9, 28), (19, 11, 0, 29), (19, 11, 1, 29),
   (19, 11, 2, 29), (19, 11, 3, 29), (19, 11, 4, 29), (19, 11, 5, 29), (19, 11, 6, 29),
   (19, 11, 7, 29), (19, 11, 8, 29), (19, 11, 9, 29), (19, 11, 10, 25), (19, 12, 0, 25),
   (19, 12, 1, 25), (19, 12, 2, 25), (19, 12, 3, 25), (19, 12, 4, 25), (19, 12, 5, 25),
   (19, 12, 6, 25), (19, 12, 7, 25), (19, 12, 8, 25), (19, 12, 9, 25), (19, 12, 10, 25),
   (19, 12, 11, 21), (19, 13, 0, 21), (19, 13, 1, 21), (19, 13, 2, 21), (19, 13, 3, 21),
   (19, 13, 4, 21), (19, 13, 5, 21), (19, 13, 6, 21), (19, 13, 7, 21), (19, 13, 8, 21),
   (19, 13, 9, 21), (19, 13, 10, 21), (19, 13, 11, 21), (19, 13, 12, 17), (19, 14, 0, 17),
   (19, 14, 1, 17), (19, 14, 2, 17), (19, 14, 3, 17), (19, 14, 4, 17), (19, 14, 5, 17),
   (19, 14, 6, 17), (19, 14, 7, 17), (19, 14, 8, 17), (19, 14, 9, 17), (19, 14, 10, 17),
   (19, 14, 11, 17), (19, 14, 12, 17), (19, 14, 13, 13), (19, 15, 0, 13), (19, 15, 1, 13),
   (19, 15, 2, 13), (19, 15, 3, 13), (19, 15, 4, 13), (19, 15, 5, 13), (19, 15, 6, 13),
   (19, 15, 7, 13), (19, 15, 8, 13), (19, 15, 9, 13), (19, 15, 10, 13), (19, 15, 11, 13),
   (19, 15, 12, 13), (19, 15, 13, 13), (19, 15, 14, 9), (19, 16, 0, 9), (19, 16, 1, 9),
   (19, 16, 2, 9), (19, 16, 3, 9), (19, 16, 4, 9), (19, 16, 5, 9), (19, 16, 6, 9), (19, 16, 7, 9),
   (19, 16, 8, 9), (19, 16, 9, 9), (19, 16, 10, 9), (19, 16, 11, 9), (19, 16, 12, 9),
   (19, 16, 13, 9), (19, 16, 14, 7), (19, 16, 15, 5), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 2), (19, 17, 15, 2), (19, 17, 16, 1)]

theorem tableRppW_19_3_4_pass :
    ∀ e ∈ tableRppW_19_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 7/8`, `M = 128`. -/
def tableRppW_19_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 36), (19, 2, 1, 22), (19, 3, 0, 40), (19, 3, 1, 40), (19, 3, 2, 28),
   (19, 4, 0, 42), (19, 4, 1, 42), (19, 4, 2, 42), (19, 4, 3, 32), (19, 5, 0, 42), (19, 5, 1, 42),
   (19, 5, 2, 42), (19, 5, 3, 42), (19, 5, 4, 34), (19, 6, 0, 42), (19, 6, 1, 42), (19, 6, 2, 42),
   (19, 6, 3, 42), (19, 6, 4, 42), (19, 6, 5, 34), (19, 7, 0, 40), (19, 7, 1, 40), (19, 7, 2, 40),
   (19, 7, 3, 40), (19, 7, 4, 40), (19, 7, 5, 40), (19, 7, 6, 34), (19, 8, 0, 38), (19, 8, 1, 38),
   (19, 8, 2, 38), (19, 8, 3, 38), (19, 8, 4, 38), (19, 8, 5, 38), (19, 8, 6, 38), (19, 8, 7, 32),
   (19, 9, 0, 35), (19, 9, 1, 35), (19, 9, 2, 35), (19, 9, 3, 35), (19, 9, 4, 35), (19, 9, 5, 35),
   (19, 9, 6, 35), (19, 9, 7, 35), (19, 9, 8, 30), (19, 10, 0, 32), (19, 10, 1, 32),
   (19, 10, 2, 32), (19, 10, 3, 32), (19, 10, 4, 32), (19, 10, 5, 32), (19, 10, 6, 32),
   (19, 10, 7, 32), (19, 10, 8, 32), (19, 10, 9, 27), (19, 11, 0, 29), (19, 11, 1, 29),
   (19, 11, 2, 29), (19, 11, 3, 29), (19, 11, 4, 29), (19, 11, 5, 29), (19, 11, 6, 29),
   (19, 11, 7, 29), (19, 11, 8, 29), (19, 11, 9, 29), (19, 11, 10, 24), (19, 12, 0, 25),
   (19, 12, 1, 25), (19, 12, 2, 25), (19, 12, 3, 25), (19, 12, 4, 25), (19, 12, 5, 25),
   (19, 12, 6, 25), (19, 12, 7, 25), (19, 12, 8, 25), (19, 12, 9, 25), (19, 12, 10, 25),
   (19, 12, 11, 21), (19, 13, 0, 21), (19, 13, 1, 21), (19, 13, 2, 21), (19, 13, 3, 21),
   (19, 13, 4, 21), (19, 13, 5, 21), (19, 13, 6, 21), (19, 13, 7, 21), (19, 13, 8, 21),
   (19, 13, 9, 21), (19, 13, 10, 21), (19, 13, 11, 21), (19, 13, 12, 17), (19, 14, 0, 17),
   (19, 14, 1, 17), (19, 14, 2, 17), (19, 14, 3, 17), (19, 14, 4, 17), (19, 14, 5, 17),
   (19, 14, 6, 17), (19, 14, 7, 17), (19, 14, 8, 17), (19, 14, 9, 17), (19, 14, 10, 17),
   (19, 14, 11, 17), (19, 14, 12, 17), (19, 14, 13, 13), (19, 15, 0, 13), (19, 15, 1, 13),
   (19, 15, 2, 13), (19, 15, 3, 13), (19, 15, 4, 13), (19, 15, 5, 13), (19, 15, 6, 13),
   (19, 15, 7, 13), (19, 15, 8, 13), (19, 15, 9, 13), (19, 15, 10, 13), (19, 15, 11, 13),
   (19, 15, 12, 13), (19, 15, 13, 13), (19, 15, 14, 9), (19, 16, 0, 8), (19, 16, 1, 8),
   (19, 16, 2, 8), (19, 16, 3, 8), (19, 16, 4, 8), (19, 16, 5, 8), (19, 16, 6, 8), (19, 16, 7, 8),
   (19, 16, 8, 8), (19, 16, 9, 8), (19, 16, 10, 8), (19, 16, 11, 8), (19, 16, 12, 8),
   (19, 16, 13, 8), (19, 16, 14, 7), (19, 16, 15, 5), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 2), (19, 17, 15, 2), (19, 17, 16, 0)]

theorem tableRppW_19_7_8_pass :
    ∀ e ∈ tableRppW_19_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 1/1`, `M = 128`. -/
def tableRppW_19_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 36), (19, 2, 1, 22), (19, 3, 0, 40), (19, 3, 1, 40), (19, 3, 2, 28),
   (19, 4, 0, 41), (19, 4, 1, 41), (19, 4, 2, 41), (19, 4, 3, 32), (19, 5, 0, 42), (19, 5, 1, 42),
   (19, 5, 2, 42), (19, 5, 3, 42), (19, 5, 4, 33), (19, 6, 0, 41), (19, 6, 1, 41), (19, 6, 2, 41),
   (19, 6, 3, 41), (19, 6, 4, 41), (19, 6, 5, 34), (19, 7, 0, 40), (19, 7, 1, 40), (19, 7, 2, 40),
   (19, 7, 3, 40), (19, 7, 4, 40), (19, 7, 5, 40), (19, 7, 6, 33), (19, 8, 0, 38), (19, 8, 1, 38),
   (19, 8, 2, 38), (19, 8, 3, 38), (19, 8, 4, 38), (19, 8, 5, 38), (19, 8, 6, 38), (19, 8, 7, 32),
   (19, 9, 0, 35), (19, 9, 1, 35), (19, 9, 2, 35), (19, 9, 3, 35), (19, 9, 4, 35), (19, 9, 5, 35),
   (19, 9, 6, 35), (19, 9, 7, 35), (19, 9, 8, 30), (19, 10, 0, 32), (19, 10, 1, 32),
   (19, 10, 2, 32), (19, 10, 3, 32), (19, 10, 4, 32), (19, 10, 5, 32), (19, 10, 6, 32),
   (19, 10, 7, 32), (19, 10, 8, 32), (19, 10, 9, 27), (19, 11, 0, 29), (19, 11, 1, 29),
   (19, 11, 2, 29), (19, 11, 3, 29), (19, 11, 4, 29), (19, 11, 5, 29), (19, 11, 6, 29),
   (19, 11, 7, 29), (19, 11, 8, 29), (19, 11, 9, 29), (19, 11, 10, 24), (19, 12, 0, 25),
   (19, 12, 1, 25), (19, 12, 2, 25), (19, 12, 3, 25), (19, 12, 4, 25), (19, 12, 5, 25),
   (19, 12, 6, 25), (19, 12, 7, 25), (19, 12, 8, 25), (19, 12, 9, 25), (19, 12, 10, 25),
   (19, 12, 11, 21), (19, 13, 0, 21), (19, 13, 1, 21), (19, 13, 2, 21), (19, 13, 3, 21),
   (19, 13, 4, 21), (19, 13, 5, 21), (19, 13, 6, 21), (19, 13, 7, 21), (19, 13, 8, 21),
   (19, 13, 9, 21), (19, 13, 10, 21), (19, 13, 11, 21), (19, 13, 12, 17), (19, 14, 0, 17),
   (19, 14, 1, 17), (19, 14, 2, 17), (19, 14, 3, 17), (19, 14, 4, 17), (19, 14, 5, 17),
   (19, 14, 6, 17), (19, 14, 7, 17), (19, 14, 8, 17), (19, 14, 9, 17), (19, 14, 10, 17),
   (19, 14, 11, 17), (19, 14, 12, 17), (19, 14, 13, 13), (19, 15, 0, 12), (19, 15, 1, 12),
   (19, 15, 2, 12), (19, 15, 3, 12), (19, 15, 4, 12), (19, 15, 5, 12), (19, 15, 6, 12),
   (19, 15, 7, 12), (19, 15, 8, 12), (19, 15, 9, 12), (19, 15, 10, 12), (19, 15, 11, 12),
   (19, 15, 12, 12), (19, 15, 13, 12), (19, 15, 14, 9), (19, 16, 0, 8), (19, 16, 1, 8),
   (19, 16, 2, 8), (19, 16, 3, 8), (19, 16, 4, 8), (19, 16, 5, 8), (19, 16, 6, 8), (19, 16, 7, 8),
   (19, 16, 8, 8), (19, 16, 9, 8), (19, 16, 10, 8), (19, 16, 11, 8), (19, 16, 12, 8),
   (19, 16, 13, 8), (19, 16, 14, 7), (19, 16, 15, 4), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 2), (19, 17, 15, 1), (19, 17, 16, 0)]

theorem tableRppW_19_1_1_pass :
    ∀ e ∈ tableRppW_19_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 9/8`, `M = 128`. -/
def tableRppW_19_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 36), (19, 2, 1, 22), (19, 3, 0, 39), (19, 3, 1, 39), (19, 3, 2, 28),
   (19, 4, 0, 41), (19, 4, 1, 41), (19, 4, 2, 41), (19, 4, 3, 31), (19, 5, 0, 42), (19, 5, 1, 42),
   (19, 5, 2, 42), (19, 5, 3, 42), (19, 5, 4, 33), (19, 6, 0, 41), (19, 6, 1, 41), (19, 6, 2, 41),
   (19, 6, 3, 41), (19, 6, 4, 41), (19, 6, 5, 34), (19, 7, 0, 40), (19, 7, 1, 40), (19, 7, 2, 40),
   (19, 7, 3, 40), (19, 7, 4, 40), (19, 7, 5, 40), (19, 7, 6, 33), (19, 8, 0, 38), (19, 8, 1, 38),
   (19, 8, 2, 38), (19, 8, 3, 38), (19, 8, 4, 38), (19, 8, 5, 38), (19, 8, 6, 38), (19, 8, 7, 32),
   (19, 9, 0, 35), (19, 9, 1, 35), (19, 9, 2, 35), (19, 9, 3, 35), (19, 9, 4, 35), (19, 9, 5, 35),
   (19, 9, 6, 35), (19, 9, 7, 35), (19, 9, 8, 30), (19, 10, 0, 32), (19, 10, 1, 32),
   (19, 10, 2, 32), (19, 10, 3, 32), (19, 10, 4, 32), (19, 10, 5, 32), (19, 10, 6, 32),
   (19, 10, 7, 32), (19, 10, 8, 32), (19, 10, 9, 27), (19, 11, 0, 28), (19, 11, 1, 28),
   (19, 11, 2, 28), (19, 11, 3, 28), (19, 11, 4, 28), (19, 11, 5, 28), (19, 11, 6, 28),
   (19, 11, 7, 28), (19, 11, 8, 28), (19, 11, 9, 28), (19, 11, 10, 24), (19, 12, 0, 25),
   (19, 12, 1, 25), (19, 12, 2, 25), (19, 12, 3, 25), (19, 12, 4, 25), (19, 12, 5, 25),
   (19, 12, 6, 25), (19, 12, 7, 25), (19, 12, 8, 25), (19, 12, 9, 25), (19, 12, 10, 25),
   (19, 12, 11, 20), (19, 13, 0, 20), (19, 13, 1, 20), (19, 13, 2, 20), (19, 13, 3, 20),
   (19, 13, 4, 20), (19, 13, 5, 20), (19, 13, 6, 20), (19, 13, 7, 20), (19, 13, 8, 20),
   (19, 13, 9, 20), (19, 13, 10, 20), (19, 13, 11, 20), (19, 13, 12, 17), (19, 14, 0, 16),
   (19, 14, 1, 16), (19, 14, 2, 16), (19, 14, 3, 16), (19, 14, 4, 16), (19, 14, 5, 16),
   (19, 14, 6, 16), (19, 14, 7, 16), (19, 14, 8, 16), (19, 14, 9, 16), (19, 14, 10, 16),
   (19, 14, 11, 16), (19, 14, 12, 16), (19, 14, 13, 12), (19, 15, 0, 12), (19, 15, 1, 12),
   (19, 15, 2, 12), (19, 15, 3, 12), (19, 15, 4, 12), (19, 15, 5, 12), (19, 15, 6, 12),
   (19, 15, 7, 12), (19, 15, 8, 12), (19, 15, 9, 12), (19, 15, 10, 12), (19, 15, 11, 12),
   (19, 15, 12, 12), (19, 15, 13, 12), (19, 15, 14, 8), (19, 16, 0, 8), (19, 16, 1, 8),
   (19, 16, 2, 8), (19, 16, 3, 8), (19, 16, 4, 8), (19, 16, 5, 8), (19, 16, 6, 8), (19, 16, 7, 8),
   (19, 16, 8, 8), (19, 16, 9, 8), (19, 16, 10, 8), (19, 16, 11, 8), (19, 16, 12, 8),
   (19, 16, 13, 8), (19, 16, 14, 7), (19, 16, 15, 4), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 2), (19, 17, 15, 1), (19, 17, 16, 0)]

theorem tableRppW_19_9_8_pass :
    ∀ e ∈ tableRppW_19_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 5/4`, `M = 128`. -/
def tableRppW_19_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 36), (19, 2, 1, 22), (19, 3, 0, 39), (19, 3, 1, 39), (19, 3, 2, 28),
   (19, 4, 0, 41), (19, 4, 1, 41), (19, 4, 2, 41), (19, 4, 3, 31), (19, 5, 0, 41), (19, 5, 1, 41),
   (19, 5, 2, 41), (19, 5, 3, 41), (19, 5, 4, 33), (19, 6, 0, 41), (19, 6, 1, 41), (19, 6, 2, 41),
   (19, 6, 3, 41), (19, 6, 4, 41), (19, 6, 5, 33), (19, 7, 0, 40), (19, 7, 1, 40), (19, 7, 2, 40),
   (19, 7, 3, 40), (19, 7, 4, 40), (19, 7, 5, 40), (19, 7, 6, 33), (19, 8, 0, 37), (19, 8, 1, 37),
   (19, 8, 2, 37), (19, 8, 3, 37), (19, 8, 4, 37), (19, 8, 5, 37), (19, 8, 6, 37), (19, 8, 7, 32),
   (19, 9, 0, 35), (19, 9, 1, 35), (19, 9, 2, 35), (19, 9, 3, 35), (19, 9, 4, 35), (19, 9, 5, 35),
   (19, 9, 6, 35), (19, 9, 7, 35), (19, 9, 8, 29), (19, 10, 0, 32), (19, 10, 1, 32),
   (19, 10, 2, 32), (19, 10, 3, 32), (19, 10, 4, 32), (19, 10, 5, 32), (19, 10, 6, 32),
   (19, 10, 7, 32), (19, 10, 8, 32), (19, 10, 9, 27), (19, 11, 0, 28), (19, 11, 1, 28),
   (19, 11, 2, 28), (19, 11, 3, 28), (19, 11, 4, 28), (19, 11, 5, 28), (19, 11, 6, 28),
   (19, 11, 7, 28), (19, 11, 8, 28), (19, 11, 9, 28), (19, 11, 10, 24), (19, 12, 0, 24),
   (19, 12, 1, 24), (19, 12, 2, 24), (19, 12, 3, 24), (19, 12, 4, 24), (19, 12, 5, 24),
   (19, 12, 6, 24), (19, 12, 7, 24), (19, 12, 8, 24), (19, 12, 9, 24), (19, 12, 10, 24),
   (19, 12, 11, 20), (19, 13, 0, 20), (19, 13, 1, 20), (19, 13, 2, 20), (19, 13, 3, 20),
   (19, 13, 4, 20), (19, 13, 5, 20), (19, 13, 6, 20), (19, 13, 7, 20), (19, 13, 8, 20),
   (19, 13, 9, 20), (19, 13, 10, 20), (19, 13, 11, 20), (19, 13, 12, 16), (19, 14, 0, 16),
   (19, 14, 1, 16), (19, 14, 2, 16), (19, 14, 3, 16), (19, 14, 4, 16), (19, 14, 5, 16),
   (19, 14, 6, 16), (19, 14, 7, 16), (19, 14, 8, 16), (19, 14, 9, 16), (19, 14, 10, 16),
   (19, 14, 11, 16), (19, 14, 12, 16), (19, 14, 13, 12), (19, 15, 0, 12), (19, 15, 1, 12),
   (19, 15, 2, 12), (19, 15, 3, 12), (19, 15, 4, 12), (19, 15, 5, 12), (19, 15, 6, 12),
   (19, 15, 7, 12), (19, 15, 8, 12), (19, 15, 9, 12), (19, 15, 10, 12), (19, 15, 11, 12),
   (19, 15, 12, 12), (19, 15, 13, 12), (19, 15, 14, 8), (19, 16, 0, 8), (19, 16, 1, 8),
   (19, 16, 2, 8), (19, 16, 3, 8), (19, 16, 4, 8), (19, 16, 5, 8), (19, 16, 6, 8), (19, 16, 7, 8),
   (19, 16, 8, 8), (19, 16, 9, 8), (19, 16, 10, 8), (19, 16, 11, 8), (19, 16, 12, 8),
   (19, 16, 13, 8), (19, 16, 14, 6), (19, 16, 15, 4), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 2), (19, 17, 15, 1), (19, 17, 16, 0)]

theorem tableRppW_19_5_4_pass :
    ∀ e ∈ tableRppW_19_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 11/8`, `M = 128`. -/
def tableRppW_19_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 39), (19, 3, 1, 39), (19, 3, 2, 27),
   (19, 4, 0, 41), (19, 4, 1, 41), (19, 4, 2, 41), (19, 4, 3, 31), (19, 5, 0, 41), (19, 5, 1, 41),
   (19, 5, 2, 41), (19, 5, 3, 41), (19, 5, 4, 33), (19, 6, 0, 41), (19, 6, 1, 41), (19, 6, 2, 41),
   (19, 6, 3, 41), (19, 6, 4, 41), (19, 6, 5, 33), (19, 7, 0, 39), (19, 7, 1, 39), (19, 7, 2, 39),
   (19, 7, 3, 39), (19, 7, 4, 39), (19, 7, 5, 39), (19, 7, 6, 33), (19, 8, 0, 37), (19, 8, 1, 37),
   (19, 8, 2, 37), (19, 8, 3, 37), (19, 8, 4, 37), (19, 8, 5, 37), (19, 8, 6, 37), (19, 8, 7, 31),
   (19, 9, 0, 35), (19, 9, 1, 35), (19, 9, 2, 35), (19, 9, 3, 35), (19, 9, 4, 35), (19, 9, 5, 35),
   (19, 9, 6, 35), (19, 9, 7, 35), (19, 9, 8, 29), (19, 10, 0, 31), (19, 10, 1, 31),
   (19, 10, 2, 31), (19, 10, 3, 31), (19, 10, 4, 31), (19, 10, 5, 31), (19, 10, 6, 31),
   (19, 10, 7, 31), (19, 10, 8, 31), (19, 10, 9, 27), (19, 11, 0, 28), (19, 11, 1, 28),
   (19, 11, 2, 28), (19, 11, 3, 28), (19, 11, 4, 28), (19, 11, 5, 28), (19, 11, 6, 28),
   (19, 11, 7, 28), (19, 11, 8, 28), (19, 11, 9, 28), (19, 11, 10, 23), (19, 12, 0, 24),
   (19, 12, 1, 24), (19, 12, 2, 24), (19, 12, 3, 24), (19, 12, 4, 24), (19, 12, 5, 24),
   (19, 12, 6, 24), (19, 12, 7, 24), (19, 12, 8, 24), (19, 12, 9, 24), (19, 12, 10, 24),
   (19, 12, 11, 20), (19, 13, 0, 20), (19, 13, 1, 20), (19, 13, 2, 20), (19, 13, 3, 20),
   (19, 13, 4, 20), (19, 13, 5, 20), (19, 13, 6, 20), (19, 13, 7, 20), (19, 13, 8, 20),
   (19, 13, 9, 20), (19, 13, 10, 20), (19, 13, 11, 20), (19, 13, 12, 16), (19, 14, 0, 16),
   (19, 14, 1, 16), (19, 14, 2, 16), (19, 14, 3, 16), (19, 14, 4, 16), (19, 14, 5, 16),
   (19, 14, 6, 16), (19, 14, 7, 16), (19, 14, 8, 16), (19, 14, 9, 16), (19, 14, 10, 16),
   (19, 14, 11, 16), (19, 14, 12, 16), (19, 14, 13, 12), (19, 15, 0, 12), (19, 15, 1, 12),
   (19, 15, 2, 12), (19, 15, 3, 12), (19, 15, 4, 12), (19, 15, 5, 12), (19, 15, 6, 12),
   (19, 15, 7, 12), (19, 15, 8, 12), (19, 15, 9, 12), (19, 15, 10, 12), (19, 15, 11, 12),
   (19, 15, 12, 12), (19, 15, 13, 12), (19, 15, 14, 8), (19, 16, 0, 8), (19, 16, 1, 8),
   (19, 16, 2, 8), (19, 16, 3, 8), (19, 16, 4, 8), (19, 16, 5, 8), (19, 16, 6, 8), (19, 16, 7, 8),
   (19, 16, 8, 8), (19, 16, 9, 8), (19, 16, 10, 8), (19, 16, 11, 8), (19, 16, 12, 8),
   (19, 16, 13, 8), (19, 16, 14, 6), (19, 16, 15, 4), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 2), (19, 17, 15, 1), (19, 17, 16, 0)]

theorem tableRppW_19_11_8_pass :
    ∀ e ∈ tableRppW_19_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 3/2`, `M = 128`. -/
def tableRppW_19_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 39), (19, 3, 1, 39), (19, 3, 2, 27),
   (19, 4, 0, 41), (19, 4, 1, 41), (19, 4, 2, 41), (19, 4, 3, 31), (19, 5, 0, 41), (19, 5, 1, 41),
   (19, 5, 2, 41), (19, 5, 3, 41), (19, 5, 4, 33), (19, 6, 0, 41), (19, 6, 1, 41), (19, 6, 2, 41),
   (19, 6, 3, 41), (19, 6, 4, 41), (19, 6, 5, 33), (19, 7, 0, 39), (19, 7, 1, 39), (19, 7, 2, 39),
   (19, 7, 3, 39), (19, 7, 4, 39), (19, 7, 5, 39), (19, 7, 6, 33), (19, 8, 0, 37), (19, 8, 1, 37),
   (19, 8, 2, 37), (19, 8, 3, 37), (19, 8, 4, 37), (19, 8, 5, 37), (19, 8, 6, 37), (19, 8, 7, 31),
   (19, 9, 0, 34), (19, 9, 1, 34), (19, 9, 2, 34), (19, 9, 3, 34), (19, 9, 4, 34), (19, 9, 5, 34),
   (19, 9, 6, 34), (19, 9, 7, 34), (19, 9, 8, 29), (19, 10, 0, 31), (19, 10, 1, 31),
   (19, 10, 2, 31), (19, 10, 3, 31), (19, 10, 4, 31), (19, 10, 5, 31), (19, 10, 6, 31),
   (19, 10, 7, 31), (19, 10, 8, 31), (19, 10, 9, 26), (19, 11, 0, 28), (19, 11, 1, 28),
   (19, 11, 2, 28), (19, 11, 3, 28), (19, 11, 4, 28), (19, 11, 5, 28), (19, 11, 6, 28),
   (19, 11, 7, 28), (19, 11, 8, 28), (19, 11, 9, 28), (19, 11, 10, 23), (19, 12, 0, 24),
   (19, 12, 1, 24), (19, 12, 2, 24), (19, 12, 3, 24), (19, 12, 4, 24), (19, 12, 5, 24),
   (19, 12, 6, 24), (19, 12, 7, 24), (19, 12, 8, 24), (19, 12, 9, 24), (19, 12, 10, 24),
   (19, 12, 11, 20), (19, 13, 0, 20), (19, 13, 1, 20), (19, 13, 2, 20), (19, 13, 3, 20),
   (19, 13, 4, 20), (19, 13, 5, 20), (19, 13, 6, 20), (19, 13, 7, 20), (19, 13, 8, 20),
   (19, 13, 9, 20), (19, 13, 10, 20), (19, 13, 11, 20), (19, 13, 12, 16), (19, 14, 0, 16),
   (19, 14, 1, 16), (19, 14, 2, 16), (19, 14, 3, 16), (19, 14, 4, 16), (19, 14, 5, 16),
   (19, 14, 6, 16), (19, 14, 7, 16), (19, 14, 8, 16), (19, 14, 9, 16), (19, 14, 10, 16),
   (19, 14, 11, 16), (19, 14, 12, 16), (19, 14, 13, 12), (19, 15, 0, 12), (19, 15, 1, 12),
   (19, 15, 2, 12), (19, 15, 3, 12), (19, 15, 4, 12), (19, 15, 5, 12), (19, 15, 6, 12),
   (19, 15, 7, 12), (19, 15, 8, 12), (19, 15, 9, 12), (19, 15, 10, 12), (19, 15, 11, 12),
   (19, 15, 12, 12), (19, 15, 13, 12), (19, 15, 14, 8), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 6), (19, 16, 15, 4), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 2), (19, 17, 15, 1)]

theorem tableRppW_19_3_2_pass :
    ∀ e ∈ tableRppW_19_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 13/8`, `M = 128`. -/
def tableRppW_19_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 39), (19, 3, 1, 39), (19, 3, 2, 27),
   (19, 4, 0, 40), (19, 4, 1, 40), (19, 4, 2, 40), (19, 4, 3, 31), (19, 5, 0, 41), (19, 5, 1, 41),
   (19, 5, 2, 41), (19, 5, 3, 41), (19, 5, 4, 32), (19, 6, 0, 40), (19, 6, 1, 40), (19, 6, 2, 40),
   (19, 6, 3, 40), (19, 6, 4, 40), (19, 6, 5, 33), (19, 7, 0, 39), (19, 7, 1, 39), (19, 7, 2, 39),
   (19, 7, 3, 39), (19, 7, 4, 39), (19, 7, 5, 39), (19, 7, 6, 32), (19, 8, 0, 37), (19, 8, 1, 37),
   (19, 8, 2, 37), (19, 8, 3, 37), (19, 8, 4, 37), (19, 8, 5, 37), (19, 8, 6, 37), (19, 8, 7, 31),
   (19, 9, 0, 34), (19, 9, 1, 34), (19, 9, 2, 34), (19, 9, 3, 34), (19, 9, 4, 34), (19, 9, 5, 34),
   (19, 9, 6, 34), (19, 9, 7, 34), (19, 9, 8, 29), (19, 10, 0, 31), (19, 10, 1, 31),
   (19, 10, 2, 31), (19, 10, 3, 31), (19, 10, 4, 31), (19, 10, 5, 31), (19, 10, 6, 31),
   (19, 10, 7, 31), (19, 10, 8, 31), (19, 10, 9, 26), (19, 11, 0, 27), (19, 11, 1, 27),
   (19, 11, 2, 27), (19, 11, 3, 27), (19, 11, 4, 27), (19, 11, 5, 27), (19, 11, 6, 27),
   (19, 11, 7, 27), (19, 11, 8, 27), (19, 11, 9, 27), (19, 11, 10, 23), (19, 12, 0, 24),
   (19, 12, 1, 24), (19, 12, 2, 24), (19, 12, 3, 24), (19, 12, 4, 24), (19, 12, 5, 24),
   (19, 12, 6, 24), (19, 12, 7, 24), (19, 12, 8, 24), (19, 12, 9, 24), (19, 12, 10, 24),
   (19, 12, 11, 19), (19, 13, 0, 20), (19, 13, 1, 20), (19, 13, 2, 20), (19, 13, 3, 20),
   (19, 13, 4, 20), (19, 13, 5, 20), (19, 13, 6, 20), (19, 13, 7, 20), (19, 13, 8, 20),
   (19, 13, 9, 20), (19, 13, 10, 20), (19, 13, 11, 20), (19, 13, 12, 16), (19, 14, 0, 16),
   (19, 14, 1, 16), (19, 14, 2, 16), (19, 14, 3, 16), (19, 14, 4, 16), (19, 14, 5, 16),
   (19, 14, 6, 16), (19, 14, 7, 16), (19, 14, 8, 16), (19, 14, 9, 16), (19, 14, 10, 16),
   (19, 14, 11, 16), (19, 14, 12, 16), (19, 14, 13, 12), (19, 15, 0, 11), (19, 15, 1, 11),
   (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11), (19, 15, 5, 11), (19, 15, 6, 11),
   (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11), (19, 15, 10, 11), (19, 15, 11, 11),
   (19, 15, 12, 11), (19, 15, 13, 11), (19, 15, 14, 8), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 6), (19, 16, 15, 3), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 1), (19, 17, 15, 1)]

theorem tableRppW_19_13_8_pass :
    ∀ e ∈ tableRppW_19_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 7/4`, `M = 128`. -/
def tableRppW_19_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 40), (19, 4, 1, 40), (19, 4, 2, 40), (19, 4, 3, 30), (19, 5, 0, 41), (19, 5, 1, 41),
   (19, 5, 2, 41), (19, 5, 3, 41), (19, 5, 4, 32), (19, 6, 0, 40), (19, 6, 1, 40), (19, 6, 2, 40),
   (19, 6, 3, 40), (19, 6, 4, 40), (19, 6, 5, 33), (19, 7, 0, 39), (19, 7, 1, 39), (19, 7, 2, 39),
   (19, 7, 3, 39), (19, 7, 4, 39), (19, 7, 5, 39), (19, 7, 6, 32), (19, 8, 0, 37), (19, 8, 1, 37),
   (19, 8, 2, 37), (19, 8, 3, 37), (19, 8, 4, 37), (19, 8, 5, 37), (19, 8, 6, 37), (19, 8, 7, 31),
   (19, 9, 0, 34), (19, 9, 1, 34), (19, 9, 2, 34), (19, 9, 3, 34), (19, 9, 4, 34), (19, 9, 5, 34),
   (19, 9, 6, 34), (19, 9, 7, 34), (19, 9, 8, 29), (19, 10, 0, 31), (19, 10, 1, 31),
   (19, 10, 2, 31), (19, 10, 3, 31), (19, 10, 4, 31), (19, 10, 5, 31), (19, 10, 6, 31),
   (19, 10, 7, 31), (19, 10, 8, 31), (19, 10, 9, 26), (19, 11, 0, 27), (19, 11, 1, 27),
   (19, 11, 2, 27), (19, 11, 3, 27), (19, 11, 4, 27), (19, 11, 5, 27), (19, 11, 6, 27),
   (19, 11, 7, 27), (19, 11, 8, 27), (19, 11, 9, 27), (19, 11, 10, 23), (19, 12, 0, 23),
   (19, 12, 1, 23), (19, 12, 2, 23), (19, 12, 3, 23), (19, 12, 4, 23), (19, 12, 5, 23),
   (19, 12, 6, 23), (19, 12, 7, 23), (19, 12, 8, 23), (19, 12, 9, 23), (19, 12, 10, 23),
   (19, 12, 11, 19), (19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19),
   (19, 13, 4, 19), (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19),
   (19, 13, 9, 19), (19, 13, 10, 19), (19, 13, 11, 19), (19, 13, 12, 15), (19, 14, 0, 15),
   (19, 14, 1, 15), (19, 14, 2, 15), (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15),
   (19, 14, 6, 15), (19, 14, 7, 15), (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15),
   (19, 14, 11, 15), (19, 14, 12, 15), (19, 14, 13, 11), (19, 15, 0, 11), (19, 15, 1, 11),
   (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11), (19, 15, 5, 11), (19, 15, 6, 11),
   (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11), (19, 15, 10, 11), (19, 15, 11, 11),
   (19, 15, 12, 11), (19, 15, 13, 11), (19, 15, 14, 7), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 6), (19, 16, 15, 3), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 1), (19, 17, 15, 1)]

theorem tableRppW_19_7_4_pass :
    ∀ e ∈ tableRppW_19_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 15/8`, `M = 128`. -/
def tableRppW_19_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 40), (19, 4, 1, 40), (19, 4, 2, 40), (19, 4, 3, 30), (19, 5, 0, 41), (19, 5, 1, 41),
   (19, 5, 2, 41), (19, 5, 3, 41), (19, 5, 4, 32), (19, 6, 0, 40), (19, 6, 1, 40), (19, 6, 2, 40),
   (19, 6, 3, 40), (19, 6, 4, 40), (19, 6, 5, 33), (19, 7, 0, 38), (19, 7, 1, 38), (19, 7, 2, 38),
   (19, 7, 3, 38), (19, 7, 4, 38), (19, 7, 5, 38), (19, 7, 6, 32), (19, 8, 0, 36), (19, 8, 1, 36),
   (19, 8, 2, 36), (19, 8, 3, 36), (19, 8, 4, 36), (19, 8, 5, 36), (19, 8, 6, 36), (19, 8, 7, 30),
   (19, 9, 0, 34), (19, 9, 1, 34), (19, 9, 2, 34), (19, 9, 3, 34), (19, 9, 4, 34), (19, 9, 5, 34),
   (19, 9, 6, 34), (19, 9, 7, 34), (19, 9, 8, 28), (19, 10, 0, 31), (19, 10, 1, 31),
   (19, 10, 2, 31), (19, 10, 3, 31), (19, 10, 4, 31), (19, 10, 5, 31), (19, 10, 6, 31),
   (19, 10, 7, 31), (19, 10, 8, 31), (19, 10, 9, 26), (19, 11, 0, 27), (19, 11, 1, 27),
   (19, 11, 2, 27), (19, 11, 3, 27), (19, 11, 4, 27), (19, 11, 5, 27), (19, 11, 6, 27),
   (19, 11, 7, 27), (19, 11, 8, 27), (19, 11, 9, 27), (19, 11, 10, 23), (19, 12, 0, 23),
   (19, 12, 1, 23), (19, 12, 2, 23), (19, 12, 3, 23), (19, 12, 4, 23), (19, 12, 5, 23),
   (19, 12, 6, 23), (19, 12, 7, 23), (19, 12, 8, 23), (19, 12, 9, 23), (19, 12, 10, 23),
   (19, 12, 11, 19), (19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19),
   (19, 13, 4, 19), (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19),
   (19, 13, 9, 19), (19, 13, 10, 19), (19, 13, 11, 19), (19, 13, 12, 15), (19, 14, 0, 15),
   (19, 14, 1, 15), (19, 14, 2, 15), (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15),
   (19, 14, 6, 15), (19, 14, 7, 15), (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15),
   (19, 14, 11, 15), (19, 14, 12, 15), (19, 14, 13, 11), (19, 15, 0, 11), (19, 15, 1, 11),
   (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11), (19, 15, 5, 11), (19, 15, 6, 11),
   (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11), (19, 15, 10, 11), (19, 15, 11, 11),
   (19, 15, 12, 11), (19, 15, 13, 11), (19, 15, 14, 7), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 6), (19, 16, 15, 3), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_15_8_pass :
    ∀ e ∈ tableRppW_19_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 2/1`, `M = 128`. -/
def tableRppW_19_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 40), (19, 4, 1, 40), (19, 4, 2, 40), (19, 4, 3, 30), (19, 5, 0, 40), (19, 5, 1, 40),
   (19, 5, 2, 40), (19, 5, 3, 40), (19, 5, 4, 32), (19, 6, 0, 40), (19, 6, 1, 40), (19, 6, 2, 40),
   (19, 6, 3, 40), (19, 6, 4, 40), (19, 6, 5, 32), (19, 7, 0, 38), (19, 7, 1, 38), (19, 7, 2, 38),
   (19, 7, 3, 38), (19, 7, 4, 38), (19, 7, 5, 38), (19, 7, 6, 32), (19, 8, 0, 36), (19, 8, 1, 36),
   (19, 8, 2, 36), (19, 8, 3, 36), (19, 8, 4, 36), (19, 8, 5, 36), (19, 8, 6, 36), (19, 8, 7, 30),
   (19, 9, 0, 34), (19, 9, 1, 34), (19, 9, 2, 34), (19, 9, 3, 34), (19, 9, 4, 34), (19, 9, 5, 34),
   (19, 9, 6, 34), (19, 9, 7, 34), (19, 9, 8, 28), (19, 10, 0, 30), (19, 10, 1, 30),
   (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30), (19, 10, 5, 30), (19, 10, 6, 30),
   (19, 10, 7, 30), (19, 10, 8, 30), (19, 10, 9, 26), (19, 11, 0, 27), (19, 11, 1, 27),
   (19, 11, 2, 27), (19, 11, 3, 27), (19, 11, 4, 27), (19, 11, 5, 27), (19, 11, 6, 27),
   (19, 11, 7, 27), (19, 11, 8, 27), (19, 11, 9, 27), (19, 11, 10, 22), (19, 12, 0, 23),
   (19, 12, 1, 23), (19, 12, 2, 23), (19, 12, 3, 23), (19, 12, 4, 23), (19, 12, 5, 23),
   (19, 12, 6, 23), (19, 12, 7, 23), (19, 12, 8, 23), (19, 12, 9, 23), (19, 12, 10, 23),
   (19, 12, 11, 19), (19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19),
   (19, 13, 4, 19), (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19),
   (19, 13, 9, 19), (19, 13, 10, 19), (19, 13, 11, 19), (19, 13, 12, 15), (19, 14, 0, 15),
   (19, 14, 1, 15), (19, 14, 2, 15), (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15),
   (19, 14, 6, 15), (19, 14, 7, 15), (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15),
   (19, 14, 11, 15), (19, 14, 12, 15), (19, 14, 13, 11), (19, 15, 0, 11), (19, 15, 1, 11),
   (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11), (19, 15, 5, 11), (19, 15, 6, 11),
   (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11), (19, 15, 10, 11), (19, 15, 11, 11),
   (19, 15, 12, 11), (19, 15, 13, 11), (19, 15, 14, 7), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 6), (19, 16, 15, 3), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 2), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_2_1_pass :
    ∀ e ∈ tableRppW_19_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 17/8`, `M = 128`. -/
def tableRppW_19_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 40), (19, 4, 1, 40), (19, 4, 2, 40), (19, 4, 3, 30), (19, 5, 0, 40), (19, 5, 1, 40),
   (19, 5, 2, 40), (19, 5, 3, 40), (19, 5, 4, 32), (19, 6, 0, 40), (19, 6, 1, 40), (19, 6, 2, 40),
   (19, 6, 3, 40), (19, 6, 4, 40), (19, 6, 5, 32), (19, 7, 0, 38), (19, 7, 1, 38), (19, 7, 2, 38),
   (19, 7, 3, 38), (19, 7, 4, 38), (19, 7, 5, 38), (19, 7, 6, 32), (19, 8, 0, 36), (19, 8, 1, 36),
   (19, 8, 2, 36), (19, 8, 3, 36), (19, 8, 4, 36), (19, 8, 5, 36), (19, 8, 6, 36), (19, 8, 7, 30),
   (19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 9, 8, 28), (19, 10, 0, 30), (19, 10, 1, 30),
   (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30), (19, 10, 5, 30), (19, 10, 6, 30),
   (19, 10, 7, 30), (19, 10, 8, 30), (19, 10, 9, 25), (19, 11, 0, 27), (19, 11, 1, 27),
   (19, 11, 2, 27), (19, 11, 3, 27), (19, 11, 4, 27), (19, 11, 5, 27), (19, 11, 6, 27),
   (19, 11, 7, 27), (19, 11, 8, 27), (19, 11, 9, 27), (19, 11, 10, 22), (19, 12, 0, 23),
   (19, 12, 1, 23), (19, 12, 2, 23), (19, 12, 3, 23), (19, 12, 4, 23), (19, 12, 5, 23),
   (19, 12, 6, 23), (19, 12, 7, 23), (19, 12, 8, 23), (19, 12, 9, 23), (19, 12, 10, 23),
   (19, 12, 11, 19), (19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19),
   (19, 13, 4, 19), (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19),
   (19, 13, 9, 19), (19, 13, 10, 19), (19, 13, 11, 19), (19, 13, 12, 15), (19, 14, 0, 15),
   (19, 14, 1, 15), (19, 14, 2, 15), (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15),
   (19, 14, 6, 15), (19, 14, 7, 15), (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15),
   (19, 14, 11, 15), (19, 14, 12, 15), (19, 14, 13, 11), (19, 15, 0, 11), (19, 15, 1, 11),
   (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11), (19, 15, 5, 11), (19, 15, 6, 11),
   (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11), (19, 15, 10, 11), (19, 15, 11, 11),
   (19, 15, 12, 11), (19, 15, 13, 11), (19, 15, 14, 7), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 6), (19, 16, 15, 3), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_17_8_pass :
    ∀ e ∈ tableRppW_19_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 9/4`, `M = 128`. -/
def tableRppW_19_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 40), (19, 4, 1, 40), (19, 4, 2, 40), (19, 4, 3, 30), (19, 5, 0, 40), (19, 5, 1, 40),
   (19, 5, 2, 40), (19, 5, 3, 40), (19, 5, 4, 32), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 32), (19, 7, 0, 38), (19, 7, 1, 38), (19, 7, 2, 38),
   (19, 7, 3, 38), (19, 7, 4, 38), (19, 7, 5, 38), (19, 7, 6, 31), (19, 8, 0, 36), (19, 8, 1, 36),
   (19, 8, 2, 36), (19, 8, 3, 36), (19, 8, 4, 36), (19, 8, 5, 36), (19, 8, 6, 36), (19, 8, 7, 30),
   (19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 9, 8, 28), (19, 10, 0, 30), (19, 10, 1, 30),
   (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30), (19, 10, 5, 30), (19, 10, 6, 30),
   (19, 10, 7, 30), (19, 10, 8, 30), (19, 10, 9, 25), (19, 11, 0, 27), (19, 11, 1, 27),
   (19, 11, 2, 27), (19, 11, 3, 27), (19, 11, 4, 27), (19, 11, 5, 27), (19, 11, 6, 27),
   (19, 11, 7, 27), (19, 11, 8, 27), (19, 11, 9, 27), (19, 11, 10, 22), (19, 12, 0, 23),
   (19, 12, 1, 23), (19, 12, 2, 23), (19, 12, 3, 23), (19, 12, 4, 23), (19, 12, 5, 23),
   (19, 12, 6, 23), (19, 12, 7, 23), (19, 12, 8, 23), (19, 12, 9, 23), (19, 12, 10, 23),
   (19, 12, 11, 19), (19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19),
   (19, 13, 4, 19), (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19),
   (19, 13, 9, 19), (19, 13, 10, 19), (19, 13, 11, 19), (19, 13, 12, 15), (19, 14, 0, 15),
   (19, 14, 1, 15), (19, 14, 2, 15), (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15),
   (19, 14, 6, 15), (19, 14, 7, 15), (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15),
   (19, 14, 11, 15), (19, 14, 12, 15), (19, 14, 13, 11), (19, 15, 0, 11), (19, 15, 1, 11),
   (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11), (19, 15, 5, 11), (19, 15, 6, 11),
   (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11), (19, 15, 10, 11), (19, 15, 11, 11),
   (19, 15, 12, 11), (19, 15, 13, 11), (19, 15, 14, 7), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 5), (19, 16, 15, 3), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_9_4_pass :
    ∀ e ∈ tableRppW_19_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 19/8`, `M = 128`. -/
def tableRppW_19_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 40), (19, 5, 1, 40),
   (19, 5, 2, 40), (19, 5, 3, 40), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 32), (19, 7, 0, 38), (19, 7, 1, 38), (19, 7, 2, 38),
   (19, 7, 3, 38), (19, 7, 4, 38), (19, 7, 5, 38), (19, 7, 6, 31), (19, 8, 0, 36), (19, 8, 1, 36),
   (19, 8, 2, 36), (19, 8, 3, 36), (19, 8, 4, 36), (19, 8, 5, 36), (19, 8, 6, 36), (19, 8, 7, 30),
   (19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 9, 8, 28), (19, 10, 0, 30), (19, 10, 1, 30),
   (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30), (19, 10, 5, 30), (19, 10, 6, 30),
   (19, 10, 7, 30), (19, 10, 8, 30), (19, 10, 9, 25), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 22), (19, 12, 0, 23),
   (19, 12, 1, 23), (19, 12, 2, 23), (19, 12, 3, 23), (19, 12, 4, 23), (19, 12, 5, 23),
   (19, 12, 6, 23), (19, 12, 7, 23), (19, 12, 8, 23), (19, 12, 9, 23), (19, 12, 10, 23),
   (19, 12, 11, 18), (19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19),
   (19, 13, 4, 19), (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19),
   (19, 13, 9, 19), (19, 13, 10, 19), (19, 13, 11, 19), (19, 13, 12, 15), (19, 14, 0, 15),
   (19, 14, 1, 15), (19, 14, 2, 15), (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15),
   (19, 14, 6, 15), (19, 14, 7, 15), (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15),
   (19, 14, 11, 15), (19, 14, 12, 15), (19, 14, 13, 11), (19, 15, 0, 11), (19, 15, 1, 11),
   (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11), (19, 15, 5, 11), (19, 15, 6, 11),
   (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11), (19, 15, 10, 11), (19, 15, 11, 11),
   (19, 15, 12, 11), (19, 15, 13, 11), (19, 15, 14, 7), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 5), (19, 16, 15, 3), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_19_8_pass :
    ∀ e ∈ tableRppW_19_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 5/2`, `M = 128`. -/
def tableRppW_19_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 40), (19, 5, 1, 40),
   (19, 5, 2, 40), (19, 5, 3, 40), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 32), (19, 7, 0, 38), (19, 7, 1, 38), (19, 7, 2, 38),
   (19, 7, 3, 38), (19, 7, 4, 38), (19, 7, 5, 38), (19, 7, 6, 31), (19, 8, 0, 36), (19, 8, 1, 36),
   (19, 8, 2, 36), (19, 8, 3, 36), (19, 8, 4, 36), (19, 8, 5, 36), (19, 8, 6, 36), (19, 8, 7, 30),
   (19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 9, 8, 28), (19, 10, 0, 30), (19, 10, 1, 30),
   (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30), (19, 10, 5, 30), (19, 10, 6, 30),
   (19, 10, 7, 30), (19, 10, 8, 30), (19, 10, 9, 25), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 22), (19, 12, 0, 23),
   (19, 12, 1, 23), (19, 12, 2, 23), (19, 12, 3, 23), (19, 12, 4, 23), (19, 12, 5, 23),
   (19, 12, 6, 23), (19, 12, 7, 23), (19, 12, 8, 23), (19, 12, 9, 23), (19, 12, 10, 23),
   (19, 12, 11, 18), (19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19),
   (19, 13, 4, 19), (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19),
   (19, 13, 9, 19), (19, 13, 10, 19), (19, 13, 11, 19), (19, 13, 12, 15), (19, 14, 0, 15),
   (19, 14, 1, 15), (19, 14, 2, 15), (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15),
   (19, 14, 6, 15), (19, 14, 7, 15), (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15),
   (19, 14, 11, 15), (19, 14, 12, 15), (19, 14, 13, 11), (19, 15, 0, 11), (19, 15, 1, 11),
   (19, 15, 2, 11), (19, 15, 3, 11), (19, 15, 4, 11), (19, 15, 5, 11), (19, 15, 6, 11),
   (19, 15, 7, 11), (19, 15, 8, 11), (19, 15, 9, 11), (19, 15, 10, 11), (19, 15, 11, 11),
   (19, 15, 12, 11), (19, 15, 13, 11), (19, 15, 14, 7), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 5), (19, 16, 15, 3), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_5_2_pass :
    ∀ e ∈ tableRppW_19_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 21/8`, `M = 128`. -/
def tableRppW_19_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 40), (19, 5, 1, 40),
   (19, 5, 2, 40), (19, 5, 3, 40), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 32), (19, 7, 0, 38), (19, 7, 1, 38), (19, 7, 2, 38),
   (19, 7, 3, 38), (19, 7, 4, 38), (19, 7, 5, 38), (19, 7, 6, 31), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 30),
   (19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 9, 8, 27), (19, 10, 0, 30), (19, 10, 1, 30),
   (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30), (19, 10, 5, 30), (19, 10, 6, 30),
   (19, 10, 7, 30), (19, 10, 8, 30), (19, 10, 9, 25), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 22), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 19), (19, 13, 1, 19), (19, 13, 2, 19), (19, 13, 3, 19),
   (19, 13, 4, 19), (19, 13, 5, 19), (19, 13, 6, 19), (19, 13, 7, 19), (19, 13, 8, 19),
   (19, 13, 9, 19), (19, 13, 10, 19), (19, 13, 11, 19), (19, 13, 12, 14), (19, 14, 0, 15),
   (19, 14, 1, 15), (19, 14, 2, 15), (19, 14, 3, 15), (19, 14, 4, 15), (19, 14, 5, 15),
   (19, 14, 6, 15), (19, 14, 7, 15), (19, 14, 8, 15), (19, 14, 9, 15), (19, 14, 10, 15),
   (19, 14, 11, 15), (19, 14, 12, 15), (19, 14, 13, 11), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 7), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 2),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_21_8_pass :
    ∀ e ∈ tableRppW_19_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 43/16`, `M = 128`. -/
def tableRppW_19_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 31), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 9, 8, 27), (19, 10, 0, 30), (19, 10, 1, 30),
   (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30), (19, 10, 5, 30), (19, 10, 6, 30),
   (19, 10, 7, 30), (19, 10, 8, 30), (19, 10, 9, 25), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 22), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 7), (19, 16, 1, 7),
   (19, 16, 2, 7), (19, 16, 3, 7), (19, 16, 4, 7), (19, 16, 5, 7), (19, 16, 6, 7), (19, 16, 7, 7),
   (19, 16, 8, 7), (19, 16, 9, 7), (19, 16, 10, 7), (19, 16, 11, 7), (19, 16, 12, 7),
   (19, 16, 13, 7), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_43_16_pass :
    ∀ e ∈ tableRppW_19_43_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 11/4`, `M = 128`. -/
def tableRppW_19_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 31), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 9, 8, 27), (19, 10, 0, 30), (19, 10, 1, 30),
   (19, 10, 2, 30), (19, 10, 3, 30), (19, 10, 4, 30), (19, 10, 5, 30), (19, 10, 6, 30),
   (19, 10, 7, 30), (19, 10, 8, 30), (19, 10, 9, 25), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 22), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_11_4_pass :
    ∀ e ∈ tableRppW_19_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 45/16`, `M = 128`. -/
def tableRppW_19_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 31), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 33), (19, 9, 1, 33), (19, 9, 2, 33), (19, 9, 3, 33), (19, 9, 4, 33), (19, 9, 5, 33),
   (19, 9, 6, 33), (19, 9, 7, 33), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 25), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_45_16_pass :
    ∀ e ∈ tableRppW_19_45_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 23/8`, `M = 128`. -/
def tableRppW_19_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 31), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_23_8_pass :
    ∀ e ∈ tableRppW_19_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 47/16`, `M = 128`. -/
def tableRppW_19_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 31), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_47_16_pass :
    ∀ e ∈ tableRppW_19_47_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 3/1`, `M = 128`. -/
def tableRppW_19_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 39), (19, 6, 1, 39), (19, 6, 2, 39),
   (19, 6, 3, 39), (19, 6, 4, 39), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 31), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_3_1_pass :
    ∀ e ∈ tableRppW_19_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 49/16`, `M = 128`. -/
def tableRppW_19_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_49_16_pass :
    ∀ e ∈ tableRppW_19_49_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 25/8`, `M = 128`. -/
def tableRppW_19_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_25_8_pass :
    ∀ e ∈ tableRppW_19_25_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 51/16`, `M = 128`. -/
def tableRppW_19_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_51_16_pass :
    ∀ e ∈ tableRppW_19_51_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 13/4`, `M = 128`. -/
def tableRppW_19_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 2), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 1), (19, 17, 15, 0)]

theorem tableRppW_19_13_4_pass :
    ∀ e ∈ tableRppW_19_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 53/16`, `M = 128`. -/
def tableRppW_19_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_53_16_pass :
    ∀ e ∈ tableRppW_19_53_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 27/8`, `M = 128`. -/
def tableRppW_19_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 26), (19, 11, 1, 26),
   (19, 11, 2, 26), (19, 11, 3, 26), (19, 11, 4, 26), (19, 11, 5, 26), (19, 11, 6, 26),
   (19, 11, 7, 26), (19, 11, 8, 26), (19, 11, 9, 26), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 18), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_27_8_pass :
    ∀ e ∈ tableRppW_19_27_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 55/16`, `M = 128`. -/
def tableRppW_19_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_55_16_pass :
    ∀ e ∈ tableRppW_19_55_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 7/2`, `M = 128`. -/
def tableRppW_19_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 35), (19, 8, 1, 35),
   (19, 8, 2, 35), (19, 8, 3, 35), (19, 8, 4, 35), (19, 8, 5, 35), (19, 8, 6, 35), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 27), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_7_2_pass :
    ∀ e ∈ tableRppW_19_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 57/16`, `M = 128`. -/
def tableRppW_19_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 37), (19, 7, 1, 37), (19, 7, 2, 37),
   (19, 7, 3, 37), (19, 7, 4, 37), (19, 7, 5, 37), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 29),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 26), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_57_16_pass :
    ∀ e ∈ tableRppW_19_57_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 29/8`, `M = 128`. -/
def tableRppW_19_29_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 26), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_29_8_pass :
    ∀ e ∈ tableRppW_19_29_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((29 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 59/16`, `M = 128`. -/
def tableRppW_19_59_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 39), (19, 5, 1, 39),
   (19, 5, 2, 39), (19, 5, 3, 39), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 31), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 26), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_59_16_pass :
    ∀ e ∈ tableRppW_19_59_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((59 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 15/4`, `M = 128`. -/
def tableRppW_19_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 30), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 26), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_15_4_pass :
    ∀ e ∈ tableRppW_19_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 61/16`, `M = 128`. -/
def tableRppW_19_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 30), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 26), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 21), (19, 12, 0, 22),
   (19, 12, 1, 22), (19, 12, 2, 22), (19, 12, 3, 22), (19, 12, 4, 22), (19, 12, 5, 22),
   (19, 12, 6, 22), (19, 12, 7, 22), (19, 12, 8, 22), (19, 12, 9, 22), (19, 12, 10, 22),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 14), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_61_16_pass :
    ∀ e ∈ tableRppW_19_61_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 31/8`, `M = 128`. -/
def tableRppW_19_31_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 30), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 26), (19, 10, 0, 29), (19, 10, 1, 29),
   (19, 10, 2, 29), (19, 10, 3, 29), (19, 10, 4, 29), (19, 10, 5, 29), (19, 10, 6, 29),
   (19, 10, 7, 29), (19, 10, 8, 29), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 21), (19, 12, 0, 21),
   (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21), (19, 12, 4, 21), (19, 12, 5, 21),
   (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21), (19, 12, 9, 21), (19, 12, 10, 21),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 13), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 2), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_31_8_pass :
    ∀ e ∈ tableRppW_19_31_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 63/16`, `M = 128`. -/
def tableRppW_19_63_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 30), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 32), (19, 9, 1, 32), (19, 9, 2, 32), (19, 9, 3, 32), (19, 9, 4, 32), (19, 9, 5, 32),
   (19, 9, 6, 32), (19, 9, 7, 32), (19, 9, 8, 26), (19, 10, 0, 28), (19, 10, 1, 28),
   (19, 10, 2, 28), (19, 10, 3, 28), (19, 10, 4, 28), (19, 10, 5, 28), (19, 10, 6, 28),
   (19, 10, 7, 28), (19, 10, 8, 28), (19, 10, 9, 24), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 20), (19, 12, 0, 21),
   (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21), (19, 12, 4, 21), (19, 12, 5, 21),
   (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21), (19, 12, 9, 21), (19, 12, 10, 21),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 13), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_63_16_pass :
    ∀ e ∈ tableRppW_19_63_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((63 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 4/1`, `M = 128`. -/
def tableRppW_19_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 30), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 31), (19, 9, 1, 31), (19, 9, 2, 31), (19, 9, 3, 31), (19, 9, 4, 31), (19, 9, 5, 31),
   (19, 9, 6, 31), (19, 9, 7, 31), (19, 9, 8, 26), (19, 10, 0, 28), (19, 10, 1, 28),
   (19, 10, 2, 28), (19, 10, 3, 28), (19, 10, 4, 28), (19, 10, 5, 28), (19, 10, 6, 28),
   (19, 10, 7, 28), (19, 10, 8, 28), (19, 10, 9, 23), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 20), (19, 12, 0, 21),
   (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21), (19, 12, 4, 21), (19, 12, 5, 21),
   (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21), (19, 12, 9, 21), (19, 12, 10, 21),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 13), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0), (19, 17, 15, 0)]

theorem tableRppW_19_4_1_pass :
    ∀ e ∈ tableRppW_19_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 65/16`, `M = 128`. -/
def tableRppW_19_65_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 38), (19, 6, 1, 38), (19, 6, 2, 38),
   (19, 6, 3, 38), (19, 6, 4, 38), (19, 6, 5, 30), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 30), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 31), (19, 9, 1, 31), (19, 9, 2, 31), (19, 9, 3, 31), (19, 9, 4, 31), (19, 9, 5, 31),
   (19, 9, 6, 31), (19, 9, 7, 31), (19, 9, 8, 26), (19, 10, 0, 28), (19, 10, 1, 28),
   (19, 10, 2, 28), (19, 10, 3, 28), (19, 10, 4, 28), (19, 10, 5, 28), (19, 10, 6, 28),
   (19, 10, 7, 28), (19, 10, 8, 28), (19, 10, 9, 23), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 20), (19, 12, 0, 21),
   (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21), (19, 12, 4, 21), (19, 12, 5, 21),
   (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21), (19, 12, 9, 21), (19, 12, 10, 21),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 13), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0)]

theorem tableRppW_19_65_16_pass :
    ∀ e ∈ tableRppW_19_65_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 33/8`, `M = 128`. -/
def tableRppW_19_33_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37), (19, 6, 1, 37), (19, 6, 2, 37),
   (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 29), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 31), (19, 9, 1, 31), (19, 9, 2, 31), (19, 9, 3, 31), (19, 9, 4, 31), (19, 9, 5, 31),
   (19, 9, 6, 31), (19, 9, 7, 31), (19, 9, 8, 26), (19, 10, 0, 28), (19, 10, 1, 28),
   (19, 10, 2, 28), (19, 10, 3, 28), (19, 10, 4, 28), (19, 10, 5, 28), (19, 10, 6, 28),
   (19, 10, 7, 28), (19, 10, 8, 28), (19, 10, 9, 23), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 20), (19, 12, 0, 21),
   (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21), (19, 12, 4, 21), (19, 12, 5, 21),
   (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21), (19, 12, 9, 21), (19, 12, 10, 21),
   (19, 12, 11, 17), (19, 13, 0, 18), (19, 13, 1, 18), (19, 13, 2, 18), (19, 13, 3, 18),
   (19, 13, 4, 18), (19, 13, 5, 18), (19, 13, 6, 18), (19, 13, 7, 18), (19, 13, 8, 18),
   (19, 13, 9, 18), (19, 13, 10, 18), (19, 13, 11, 18), (19, 13, 12, 13), (19, 14, 0, 14),
   (19, 14, 1, 14), (19, 14, 2, 14), (19, 14, 3, 14), (19, 14, 4, 14), (19, 14, 5, 14),
   (19, 14, 6, 14), (19, 14, 7, 14), (19, 14, 8, 14), (19, 14, 9, 14), (19, 14, 10, 14),
   (19, 14, 11, 14), (19, 14, 12, 14), (19, 14, 13, 10), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 6), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 5), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0)]

theorem tableRppW_19_33_8_pass :
    ∀ e ∈ tableRppW_19_33_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 9/2`, `M = 128`. -/
def tableRppW_19_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37), (19, 6, 1, 37), (19, 6, 2, 37),
   (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30), (19, 7, 0, 36), (19, 7, 1, 36), (19, 7, 2, 36),
   (19, 7, 3, 36), (19, 7, 4, 36), (19, 7, 5, 36), (19, 7, 6, 29), (19, 8, 0, 34), (19, 8, 1, 34),
   (19, 8, 2, 34), (19, 8, 3, 34), (19, 8, 4, 34), (19, 8, 5, 34), (19, 8, 6, 34), (19, 8, 7, 28),
   (19, 9, 0, 31), (19, 9, 1, 31), (19, 9, 2, 31), (19, 9, 3, 31), (19, 9, 4, 31), (19, 9, 5, 31),
   (19, 9, 6, 31), (19, 9, 7, 31), (19, 9, 8, 26), (19, 10, 0, 28), (19, 10, 1, 28),
   (19, 10, 2, 28), (19, 10, 3, 28), (19, 10, 4, 28), (19, 10, 5, 28), (19, 10, 6, 28),
   (19, 10, 7, 28), (19, 10, 8, 28), (19, 10, 9, 23), (19, 11, 0, 25), (19, 11, 1, 25),
   (19, 11, 2, 25), (19, 11, 3, 25), (19, 11, 4, 25), (19, 11, 5, 25), (19, 11, 6, 25),
   (19, 11, 7, 25), (19, 11, 8, 25), (19, 11, 9, 25), (19, 11, 10, 20), (19, 12, 0, 21),
   (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21), (19, 12, 4, 21), (19, 12, 5, 21),
   (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21), (19, 12, 9, 21), (19, 12, 10, 21),
   (19, 12, 11, 17), (19, 13, 0, 17), (19, 13, 1, 17), (19, 13, 2, 17), (19, 13, 3, 17),
   (19, 13, 4, 17), (19, 13, 5, 17), (19, 13, 6, 17), (19, 13, 7, 17), (19, 13, 8, 17),
   (19, 13, 9, 17), (19, 13, 10, 17), (19, 13, 11, 17), (19, 13, 12, 13), (19, 14, 0, 13),
   (19, 14, 1, 13), (19, 14, 2, 13), (19, 14, 3, 13), (19, 14, 4, 13), (19, 14, 5, 13),
   (19, 14, 6, 13), (19, 14, 7, 13), (19, 14, 8, 13), (19, 14, 9, 13), (19, 14, 10, 13),
   (19, 14, 11, 13), (19, 14, 12, 13), (19, 14, 13, 9), (19, 15, 0, 10), (19, 15, 1, 10),
   (19, 15, 2, 10), (19, 15, 3, 10), (19, 15, 4, 10), (19, 15, 5, 10), (19, 15, 6, 10),
   (19, 15, 7, 10), (19, 15, 8, 10), (19, 15, 9, 10), (19, 15, 10, 10), (19, 15, 11, 10),
   (19, 15, 12, 10), (19, 15, 13, 10), (19, 15, 14, 5), (19, 16, 0, 6), (19, 16, 1, 6),
   (19, 16, 2, 6), (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6),
   (19, 16, 8, 6), (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6),
   (19, 16, 13, 6), (19, 16, 14, 4), (19, 16, 15, 2), (19, 17, 0, 2), (19, 17, 1, 2),
   (19, 17, 2, 2), (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2),
   (19, 17, 8, 2), (19, 17, 9, 2), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1),
   (19, 17, 13, 1), (19, 17, 14, 0)]

theorem tableRppW_19_9_2_pass :
    ∀ e ∈ tableRppW_19_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 5/1`, `M = 128`. -/
def tableRppW_19_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37), (19, 6, 1, 37), (19, 6, 2, 37),
   (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30), (19, 7, 0, 35), (19, 7, 1, 35), (19, 7, 2, 35),
   (19, 7, 3, 35), (19, 7, 4, 35), (19, 7, 5, 35), (19, 7, 6, 29), (19, 8, 0, 33), (19, 8, 1, 33),
   (19, 8, 2, 33), (19, 8, 3, 33), (19, 8, 4, 33), (19, 8, 5, 33), (19, 8, 6, 33), (19, 8, 7, 27),
   (19, 9, 0, 31), (19, 9, 1, 31), (19, 9, 2, 31), (19, 9, 3, 31), (19, 9, 4, 31), (19, 9, 5, 31),
   (19, 9, 6, 31), (19, 9, 7, 31), (19, 9, 8, 25), (19, 10, 0, 28), (19, 10, 1, 28),
   (19, 10, 2, 28), (19, 10, 3, 28), (19, 10, 4, 28), (19, 10, 5, 28), (19, 10, 6, 28),
   (19, 10, 7, 28), (19, 10, 8, 28), (19, 10, 9, 23), (19, 11, 0, 24), (19, 11, 1, 24),
   (19, 11, 2, 24), (19, 11, 3, 24), (19, 11, 4, 24), (19, 11, 5, 24), (19, 11, 6, 24),
   (19, 11, 7, 24), (19, 11, 8, 24), (19, 11, 9, 24), (19, 11, 10, 20), (19, 12, 0, 21),
   (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21), (19, 12, 4, 21), (19, 12, 5, 21),
   (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21), (19, 12, 9, 21), (19, 12, 10, 21),
   (19, 12, 11, 16), (19, 13, 0, 17), (19, 13, 1, 17), (19, 13, 2, 17), (19, 13, 3, 17),
   (19, 13, 4, 17), (19, 13, 5, 17), (19, 13, 6, 17), (19, 13, 7, 17), (19, 13, 8, 17),
   (19, 13, 9, 17), (19, 13, 10, 17), (19, 13, 11, 17), (19, 13, 12, 13), (19, 14, 0, 13),
   (19, 14, 1, 13), (19, 14, 2, 13), (19, 14, 3, 13), (19, 14, 4, 13), (19, 14, 5, 13),
   (19, 14, 6, 13), (19, 14, 7, 13), (19, 14, 8, 13), (19, 14, 9, 13), (19, 14, 10, 13),
   (19, 14, 11, 13), (19, 14, 12, 13), (19, 14, 13, 9), (19, 15, 0, 9), (19, 15, 1, 9),
   (19, 15, 2, 9), (19, 15, 3, 9), (19, 15, 4, 9), (19, 15, 5, 9), (19, 15, 6, 9), (19, 15, 7, 9),
   (19, 15, 8, 9), (19, 15, 9, 9), (19, 15, 10, 9), (19, 15, 11, 9), (19, 15, 12, 9),
   (19, 15, 13, 9), (19, 15, 14, 5), (19, 16, 0, 6), (19, 16, 1, 6), (19, 16, 2, 6),
   (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6), (19, 16, 8, 6),
   (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6), (19, 16, 13, 6),
   (19, 16, 14, 4), (19, 16, 15, 1), (19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2),
   (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2), (19, 17, 8, 2),
   (19, 17, 9, 1), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1), (19, 17, 13, 1),
   (19, 17, 14, 0)]

theorem tableRppW_19_5_1_pass :
    ∀ e ∈ tableRppW_19_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 11/2`, `M = 128`. -/
def tableRppW_19_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37), (19, 6, 1, 37), (19, 6, 2, 37),
   (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30), (19, 7, 0, 35), (19, 7, 1, 35), (19, 7, 2, 35),
   (19, 7, 3, 35), (19, 7, 4, 35), (19, 7, 5, 35), (19, 7, 6, 29), (19, 8, 0, 33), (19, 8, 1, 33),
   (19, 8, 2, 33), (19, 8, 3, 33), (19, 8, 4, 33), (19, 8, 5, 33), (19, 8, 6, 33), (19, 8, 7, 27),
   (19, 9, 0, 31), (19, 9, 1, 31), (19, 9, 2, 31), (19, 9, 3, 31), (19, 9, 4, 31), (19, 9, 5, 31),
   (19, 9, 6, 31), (19, 9, 7, 31), (19, 9, 8, 25), (19, 10, 0, 28), (19, 10, 1, 28),
   (19, 10, 2, 28), (19, 10, 3, 28), (19, 10, 4, 28), (19, 10, 5, 28), (19, 10, 6, 28),
   (19, 10, 7, 28), (19, 10, 8, 28), (19, 10, 9, 23), (19, 11, 0, 24), (19, 11, 1, 24),
   (19, 11, 2, 24), (19, 11, 3, 24), (19, 11, 4, 24), (19, 11, 5, 24), (19, 11, 6, 24),
   (19, 11, 7, 24), (19, 11, 8, 24), (19, 11, 9, 24), (19, 11, 10, 20), (19, 12, 0, 21),
   (19, 12, 1, 21), (19, 12, 2, 21), (19, 12, 3, 21), (19, 12, 4, 21), (19, 12, 5, 21),
   (19, 12, 6, 21), (19, 12, 7, 21), (19, 12, 8, 21), (19, 12, 9, 21), (19, 12, 10, 21),
   (19, 12, 11, 16), (19, 13, 0, 17), (19, 13, 1, 17), (19, 13, 2, 17), (19, 13, 3, 17),
   (19, 13, 4, 17), (19, 13, 5, 17), (19, 13, 6, 17), (19, 13, 7, 17), (19, 13, 8, 17),
   (19, 13, 9, 17), (19, 13, 10, 17), (19, 13, 11, 17), (19, 13, 12, 13), (19, 14, 0, 13),
   (19, 14, 1, 13), (19, 14, 2, 13), (19, 14, 3, 13), (19, 14, 4, 13), (19, 14, 5, 13),
   (19, 14, 6, 13), (19, 14, 7, 13), (19, 14, 8, 13), (19, 14, 9, 13), (19, 14, 10, 13),
   (19, 14, 11, 13), (19, 14, 12, 13), (19, 14, 13, 9), (19, 15, 0, 9), (19, 15, 1, 9),
   (19, 15, 2, 9), (19, 15, 3, 9), (19, 15, 4, 9), (19, 15, 5, 9), (19, 15, 6, 9), (19, 15, 7, 9),
   (19, 15, 8, 9), (19, 15, 9, 9), (19, 15, 10, 9), (19, 15, 11, 9), (19, 15, 12, 9),
   (19, 15, 13, 9), (19, 15, 14, 5), (19, 16, 0, 6), (19, 16, 1, 6), (19, 16, 2, 6),
   (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6), (19, 16, 8, 6),
   (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6), (19, 16, 13, 6),
   (19, 16, 14, 4), (19, 16, 15, 1), (19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2),
   (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1), (19, 17, 13, 0),
   (19, 17, 14, 0)]

theorem tableRppW_19_11_2_pass :
    ∀ e ∈ tableRppW_19_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 6/1`, `M = 128`. -/
def tableRppW_19_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37), (19, 6, 1, 37), (19, 6, 2, 37),
   (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30), (19, 7, 0, 35), (19, 7, 1, 35), (19, 7, 2, 35),
   (19, 7, 3, 35), (19, 7, 4, 35), (19, 7, 5, 35), (19, 7, 6, 29), (19, 8, 0, 33), (19, 8, 1, 33),
   (19, 8, 2, 33), (19, 8, 3, 33), (19, 8, 4, 33), (19, 8, 5, 33), (19, 8, 6, 33), (19, 8, 7, 27),
   (19, 9, 0, 30), (19, 9, 1, 30), (19, 9, 2, 30), (19, 9, 3, 30), (19, 9, 4, 30), (19, 9, 5, 30),
   (19, 9, 6, 30), (19, 9, 7, 30), (19, 9, 8, 25), (19, 10, 0, 27), (19, 10, 1, 27),
   (19, 10, 2, 27), (19, 10, 3, 27), (19, 10, 4, 27), (19, 10, 5, 27), (19, 10, 6, 27),
   (19, 10, 7, 27), (19, 10, 8, 27), (19, 10, 9, 22), (19, 11, 0, 24), (19, 11, 1, 24),
   (19, 11, 2, 24), (19, 11, 3, 24), (19, 11, 4, 24), (19, 11, 5, 24), (19, 11, 6, 24),
   (19, 11, 7, 24), (19, 11, 8, 24), (19, 11, 9, 24), (19, 11, 10, 19), (19, 12, 0, 20),
   (19, 12, 1, 20), (19, 12, 2, 20), (19, 12, 3, 20), (19, 12, 4, 20), (19, 12, 5, 20),
   (19, 12, 6, 20), (19, 12, 7, 20), (19, 12, 8, 20), (19, 12, 9, 20), (19, 12, 10, 20),
   (19, 12, 11, 16), (19, 13, 0, 17), (19, 13, 1, 17), (19, 13, 2, 17), (19, 13, 3, 17),
   (19, 13, 4, 17), (19, 13, 5, 17), (19, 13, 6, 17), (19, 13, 7, 17), (19, 13, 8, 17),
   (19, 13, 9, 17), (19, 13, 10, 17), (19, 13, 11, 17), (19, 13, 12, 12), (19, 14, 0, 13),
   (19, 14, 1, 13), (19, 14, 2, 13), (19, 14, 3, 13), (19, 14, 4, 13), (19, 14, 5, 13),
   (19, 14, 6, 13), (19, 14, 7, 13), (19, 14, 8, 13), (19, 14, 9, 13), (19, 14, 10, 13),
   (19, 14, 11, 13), (19, 14, 12, 13), (19, 14, 13, 9), (19, 15, 0, 9), (19, 15, 1, 9),
   (19, 15, 2, 9), (19, 15, 3, 9), (19, 15, 4, 9), (19, 15, 5, 9), (19, 15, 6, 9), (19, 15, 7, 9),
   (19, 15, 8, 9), (19, 15, 9, 9), (19, 15, 10, 9), (19, 15, 11, 9), (19, 15, 12, 9),
   (19, 15, 13, 9), (19, 15, 14, 5), (19, 16, 0, 6), (19, 16, 1, 6), (19, 16, 2, 6),
   (19, 16, 3, 6), (19, 16, 4, 6), (19, 16, 5, 6), (19, 16, 6, 6), (19, 16, 7, 6), (19, 16, 8, 6),
   (19, 16, 9, 6), (19, 16, 10, 6), (19, 16, 11, 6), (19, 16, 12, 6), (19, 16, 13, 6),
   (19, 16, 14, 4), (19, 16, 15, 1), (19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2),
   (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 2), (19, 17, 7, 2), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1), (19, 17, 13, 0),
   (19, 17, 14, 0)]

theorem tableRppW_19_6_1_pass :
    ∀ e ∈ tableRppW_19_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 7/1`, `M = 128`. -/
def tableRppW_19_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37), (19, 6, 1, 37), (19, 6, 2, 37),
   (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30), (19, 7, 0, 35), (19, 7, 1, 35), (19, 7, 2, 35),
   (19, 7, 3, 35), (19, 7, 4, 35), (19, 7, 5, 35), (19, 7, 6, 29), (19, 8, 0, 33), (19, 8, 1, 33),
   (19, 8, 2, 33), (19, 8, 3, 33), (19, 8, 4, 33), (19, 8, 5, 33), (19, 8, 6, 33), (19, 8, 7, 27),
   (19, 9, 0, 30), (19, 9, 1, 30), (19, 9, 2, 30), (19, 9, 3, 30), (19, 9, 4, 30), (19, 9, 5, 30),
   (19, 9, 6, 30), (19, 9, 7, 30), (19, 9, 8, 25), (19, 10, 0, 27), (19, 10, 1, 27),
   (19, 10, 2, 27), (19, 10, 3, 27), (19, 10, 4, 27), (19, 10, 5, 27), (19, 10, 6, 27),
   (19, 10, 7, 27), (19, 10, 8, 27), (19, 10, 9, 22), (19, 11, 0, 24), (19, 11, 1, 24),
   (19, 11, 2, 24), (19, 11, 3, 24), (19, 11, 4, 24), (19, 11, 5, 24), (19, 11, 6, 24),
   (19, 11, 7, 24), (19, 11, 8, 24), (19, 11, 9, 24), (19, 11, 10, 19), (19, 12, 0, 20),
   (19, 12, 1, 20), (19, 12, 2, 20), (19, 12, 3, 20), (19, 12, 4, 20), (19, 12, 5, 20),
   (19, 12, 6, 20), (19, 12, 7, 20), (19, 12, 8, 20), (19, 12, 9, 20), (19, 12, 10, 20),
   (19, 12, 11, 16), (19, 13, 0, 16), (19, 13, 1, 16), (19, 13, 2, 16), (19, 13, 3, 16),
   (19, 13, 4, 16), (19, 13, 5, 16), (19, 13, 6, 16), (19, 13, 7, 16), (19, 13, 8, 16),
   (19, 13, 9, 16), (19, 13, 10, 16), (19, 13, 11, 16), (19, 13, 12, 12), (19, 14, 0, 13),
   (19, 14, 1, 13), (19, 14, 2, 13), (19, 14, 3, 13), (19, 14, 4, 13), (19, 14, 5, 13),
   (19, 14, 6, 13), (19, 14, 7, 13), (19, 14, 8, 13), (19, 14, 9, 13), (19, 14, 10, 13),
   (19, 14, 11, 13), (19, 14, 12, 13), (19, 14, 13, 8), (19, 15, 0, 9), (19, 15, 1, 9),
   (19, 15, 2, 9), (19, 15, 3, 9), (19, 15, 4, 9), (19, 15, 5, 9), (19, 15, 6, 9), (19, 15, 7, 9),
   (19, 15, 8, 9), (19, 15, 9, 9), (19, 15, 10, 9), (19, 15, 11, 9), (19, 15, 12, 9),
   (19, 15, 13, 9), (19, 15, 14, 5), (19, 16, 0, 5), (19, 16, 1, 5), (19, 16, 2, 5),
   (19, 16, 3, 5), (19, 16, 4, 5), (19, 16, 5, 5), (19, 16, 6, 5), (19, 16, 7, 5), (19, 16, 8, 5),
   (19, 16, 9, 5), (19, 16, 10, 5), (19, 16, 11, 5), (19, 16, 12, 5), (19, 16, 13, 5),
   (19, 16, 14, 4), (19, 16, 15, 1), (19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2),
   (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 2), (19, 17, 6, 1), (19, 17, 7, 1), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1), (19, 17, 13, 0),
   (19, 17, 14, 0)]

theorem tableRppW_19_7_1_pass :
    ∀ e ∈ tableRppW_19_7_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 9/1`, `M = 128`. -/
def tableRppW_19_9_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37), (19, 6, 1, 37), (19, 6, 2, 37),
   (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30), (19, 7, 0, 35), (19, 7, 1, 35), (19, 7, 2, 35),
   (19, 7, 3, 35), (19, 7, 4, 35), (19, 7, 5, 35), (19, 7, 6, 29), (19, 8, 0, 33), (19, 8, 1, 33),
   (19, 8, 2, 33), (19, 8, 3, 33), (19, 8, 4, 33), (19, 8, 5, 33), (19, 8, 6, 33), (19, 8, 7, 27),
   (19, 9, 0, 30), (19, 9, 1, 30), (19, 9, 2, 30), (19, 9, 3, 30), (19, 9, 4, 30), (19, 9, 5, 30),
   (19, 9, 6, 30), (19, 9, 7, 30), (19, 9, 8, 25), (19, 10, 0, 27), (19, 10, 1, 27),
   (19, 10, 2, 27), (19, 10, 3, 27), (19, 10, 4, 27), (19, 10, 5, 27), (19, 10, 6, 27),
   (19, 10, 7, 27), (19, 10, 8, 27), (19, 10, 9, 22), (19, 11, 0, 23), (19, 11, 1, 23),
   (19, 11, 2, 23), (19, 11, 3, 23), (19, 11, 4, 23), (19, 11, 5, 23), (19, 11, 6, 23),
   (19, 11, 7, 23), (19, 11, 8, 23), (19, 11, 9, 23), (19, 11, 10, 19), (19, 12, 0, 20),
   (19, 12, 1, 20), (19, 12, 2, 20), (19, 12, 3, 20), (19, 12, 4, 20), (19, 12, 5, 20),
   (19, 12, 6, 20), (19, 12, 7, 20), (19, 12, 8, 20), (19, 12, 9, 20), (19, 12, 10, 20),
   (19, 12, 11, 15), (19, 13, 0, 16), (19, 13, 1, 16), (19, 13, 2, 16), (19, 13, 3, 16),
   (19, 13, 4, 16), (19, 13, 5, 16), (19, 13, 6, 16), (19, 13, 7, 16), (19, 13, 8, 16),
   (19, 13, 9, 16), (19, 13, 10, 16), (19, 13, 11, 16), (19, 13, 12, 12), (19, 14, 0, 12),
   (19, 14, 1, 12), (19, 14, 2, 12), (19, 14, 3, 12), (19, 14, 4, 12), (19, 14, 5, 12),
   (19, 14, 6, 12), (19, 14, 7, 12), (19, 14, 8, 12), (19, 14, 9, 12), (19, 14, 10, 12),
   (19, 14, 11, 12), (19, 14, 12, 12), (19, 14, 13, 8), (19, 15, 0, 9), (19, 15, 1, 9),
   (19, 15, 2, 9), (19, 15, 3, 9), (19, 15, 4, 9), (19, 15, 5, 9), (19, 15, 6, 9), (19, 15, 7, 9),
   (19, 15, 8, 9), (19, 15, 9, 9), (19, 15, 10, 9), (19, 15, 11, 9), (19, 15, 12, 9),
   (19, 15, 13, 9), (19, 15, 14, 4), (19, 16, 0, 5), (19, 16, 1, 5), (19, 16, 2, 5),
   (19, 16, 3, 5), (19, 16, 4, 5), (19, 16, 5, 5), (19, 16, 6, 5), (19, 16, 7, 5), (19, 16, 8, 5),
   (19, 16, 9, 5), (19, 16, 10, 5), (19, 16, 11, 5), (19, 16, 12, 5), (19, 16, 13, 5),
   (19, 16, 14, 4), (19, 16, 15, 1), (19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2),
   (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 1), (19, 17, 6, 1), (19, 17, 7, 1), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1), (19, 17, 13, 0),
   (19, 17, 14, 0)]

theorem tableRppW_19_9_1_pass :
    ∀ e ∈ tableRppW_19_9_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 19`, `W_hi = 19/2`, `M = 128`. -/
def tableRppW_19_19_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 35), (19, 2, 1, 22), (19, 3, 0, 38), (19, 3, 1, 38), (19, 3, 2, 27),
   (19, 4, 0, 39), (19, 4, 1, 39), (19, 4, 2, 39), (19, 4, 3, 30), (19, 5, 0, 38), (19, 5, 1, 38),
   (19, 5, 2, 38), (19, 5, 3, 38), (19, 5, 4, 31), (19, 6, 0, 37), (19, 6, 1, 37), (19, 6, 2, 37),
   (19, 6, 3, 37), (19, 6, 4, 37), (19, 6, 5, 30), (19, 7, 0, 35), (19, 7, 1, 35), (19, 7, 2, 35),
   (19, 7, 3, 35), (19, 7, 4, 35), (19, 7, 5, 35), (19, 7, 6, 29), (19, 8, 0, 33), (19, 8, 1, 33),
   (19, 8, 2, 33), (19, 8, 3, 33), (19, 8, 4, 33), (19, 8, 5, 33), (19, 8, 6, 33), (19, 8, 7, 27),
   (19, 9, 0, 30), (19, 9, 1, 30), (19, 9, 2, 30), (19, 9, 3, 30), (19, 9, 4, 30), (19, 9, 5, 30),
   (19, 9, 6, 30), (19, 9, 7, 30), (19, 9, 8, 25), (19, 10, 0, 27), (19, 10, 1, 27),
   (19, 10, 2, 27), (19, 10, 3, 27), (19, 10, 4, 27), (19, 10, 5, 27), (19, 10, 6, 27),
   (19, 10, 7, 27), (19, 10, 8, 27), (19, 10, 9, 22), (19, 11, 0, 23), (19, 11, 1, 23),
   (19, 11, 2, 23), (19, 11, 3, 23), (19, 11, 4, 23), (19, 11, 5, 23), (19, 11, 6, 23),
   (19, 11, 7, 23), (19, 11, 8, 23), (19, 11, 9, 23), (19, 11, 10, 19), (19, 12, 0, 20),
   (19, 12, 1, 20), (19, 12, 2, 20), (19, 12, 3, 20), (19, 12, 4, 20), (19, 12, 5, 20),
   (19, 12, 6, 20), (19, 12, 7, 20), (19, 12, 8, 20), (19, 12, 9, 20), (19, 12, 10, 20),
   (19, 12, 11, 15), (19, 13, 0, 16), (19, 13, 1, 16), (19, 13, 2, 16), (19, 13, 3, 16),
   (19, 13, 4, 16), (19, 13, 5, 16), (19, 13, 6, 16), (19, 13, 7, 16), (19, 13, 8, 16),
   (19, 13, 9, 16), (19, 13, 10, 16), (19, 13, 11, 16), (19, 13, 12, 12), (19, 14, 0, 12),
   (19, 14, 1, 12), (19, 14, 2, 12), (19, 14, 3, 12), (19, 14, 4, 12), (19, 14, 5, 12),
   (19, 14, 6, 12), (19, 14, 7, 12), (19, 14, 8, 12), (19, 14, 9, 12), (19, 14, 10, 12),
   (19, 14, 11, 12), (19, 14, 12, 12), (19, 14, 13, 8), (19, 15, 0, 9), (19, 15, 1, 9),
   (19, 15, 2, 9), (19, 15, 3, 9), (19, 15, 4, 9), (19, 15, 5, 9), (19, 15, 6, 9), (19, 15, 7, 9),
   (19, 15, 8, 9), (19, 15, 9, 9), (19, 15, 10, 9), (19, 15, 11, 9), (19, 15, 12, 9),
   (19, 15, 13, 9), (19, 15, 14, 4), (19, 16, 0, 5), (19, 16, 1, 5), (19, 16, 2, 5),
   (19, 16, 3, 5), (19, 16, 4, 5), (19, 16, 5, 5), (19, 16, 6, 5), (19, 16, 7, 5), (19, 16, 8, 5),
   (19, 16, 9, 5), (19, 16, 10, 5), (19, 16, 11, 5), (19, 16, 12, 5), (19, 16, 13, 5),
   (19, 16, 14, 4), (19, 16, 15, 1), (19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2),
   (19, 17, 3, 2), (19, 17, 4, 2), (19, 17, 5, 1), (19, 17, 6, 1), (19, 17, 7, 1), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 1), (19, 17, 13, 0),
   (19, 17, 14, 0)]

theorem tableRppW_19_19_2_pass :
    ∀ e ∈ tableRppW_19_19_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_19_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 20`) -/

def certRowsW_20_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 45), (20, 4, 1, 45), (20, 4, 2, 45), (20, 5, 0, 46), (20, 5, 1, 46), (20, 5, 2, 46),
   (20, 5, 3, 46), (20, 5, 4, 37)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_8_c0_pass :
    ∀ e ∈ certRowsW_20_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_20_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 5, 38), (20, 11, 0, 34), (20, 11, 1, 34), (20, 11, 2, 34), (20, 11, 3, 34),
   (20, 11, 4, 34), (20, 11, 5, 34), (20, 11, 6, 34), (20, 11, 7, 34), (20, 11, 8, 34),
   (20, 11, 9, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_8_c1_pass :
    ∀ e ∈ certRowsW_20_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_20_5_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 11, 26), (20, 14, 0, 22), (20, 14, 1, 22), (20, 14, 2, 22), (20, 14, 3, 22),
   (20, 14, 4, 22), (20, 14, 5, 22), (20, 14, 6, 22), (20, 14, 7, 22), (20, 14, 8, 22),
   (20, 14, 9, 22), (20, 14, 10, 22), (20, 14, 11, 22), (20, 14, 12, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_8_c2_pass :
    ∀ e ∈ certRowsW_20_5_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_8_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_20_5_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 14, 14), (20, 17, 15, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_8_c3_pass :
    ∀ e ∈ certRowsW_20_5_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_8_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_20_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 40), (20, 9, 1, 40), (20, 9, 2, 40), (20, 9, 3, 40), (20, 9, 4, 40), (20, 9, 5, 40),
   (20, 9, 6, 40), (20, 9, 7, 40), (20, 10, 0, 37), (20, 10, 1, 37), (20, 10, 2, 37),
   (20, 10, 3, 37), (20, 10, 4, 37), (20, 10, 5, 37), (20, 10, 6, 37), (20, 10, 7, 37),
   (20, 10, 8, 37), (20, 10, 9, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_4_c0_pass :
    ∀ e ∈ certRowsW_20_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_20_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 10, 29), (20, 12, 0, 30), (20, 12, 1, 30), (20, 12, 2, 30), (20, 12, 3, 30),
   (20, 12, 4, 30), (20, 12, 5, 30), (20, 12, 6, 30), (20, 12, 7, 30), (20, 12, 8, 30),
   (20, 12, 9, 30), (20, 12, 10, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_4_c1_pass :
    ∀ e ∈ certRowsW_20_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_20_3_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 26), (20, 13, 1, 26), (20, 13, 2, 26), (20, 13, 3, 26), (20, 13, 4, 26),
   (20, 13, 5, 26), (20, 13, 6, 26), (20, 13, 7, 26), (20, 13, 8, 26), (20, 13, 9, 26),
   (20, 13, 10, 26), (20, 13, 11, 26), (20, 13, 12, 22), (20, 14, 13, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_4_c2_pass :
    ∀ e ∈ certRowsW_20_3_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_4_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_20_3_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 9), (20, 17, 1, 9), (20, 17, 2, 9), (20, 17, 3, 9), (20, 17, 4, 9), (20, 17, 5, 9),
   (20, 17, 6, 9), (20, 17, 7, 9), (20, 17, 8, 9), (20, 17, 9, 9), (20, 17, 10, 9),
   (20, 17, 11, 9), (20, 17, 12, 9), (20, 17, 13, 9), (20, 17, 14, 9), (20, 18, 17, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_4_c3_pass :
    ∀ e ∈ certRowsW_20_3_4_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_4_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_20_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 44), (20, 7, 1, 44), (20, 7, 2, 44), (20, 7, 3, 44), (20, 7, 4, 44), (20, 7, 5, 44),
   (20, 8, 0, 42), (20, 8, 1, 42), (20, 8, 2, 42), (20, 8, 3, 42), (20, 8, 4, 42), (20, 8, 5, 42),
   (20, 8, 6, 42), (20, 8, 7, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_7_8_c0_pass :
    ∀ e ∈ certRowsW_20_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_20_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 8, 34), (20, 16, 0, 13), (20, 16, 1, 13), (20, 16, 2, 13), (20, 16, 3, 13),
   (20, 16, 4, 13), (20, 16, 5, 13), (20, 16, 6, 13), (20, 16, 7, 13), (20, 16, 8, 13),
   (20, 16, 9, 13), (20, 16, 10, 13), (20, 16, 11, 13), (20, 16, 12, 13), (20, 16, 13, 13),
   (20, 16, 14, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_7_8_c1_pass :
    ∀ e ∈ certRowsW_20_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_20_7_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 16, 5), (20, 18, 16, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_7_8_c2_pass :
    ∀ e ∈ certRowsW_20_7_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_8_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_20_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 38), (20, 3, 0, 42), (20, 3, 1, 42), (20, 3, 2, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_1_1_c0_pass :
    ∀ e ∈ certRowsW_20_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_20_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 3, 34), (20, 6, 0, 45), (20, 6, 1, 45), (20, 6, 2, 45), (20, 6, 3, 45), (20, 6, 4, 45)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_1_1_c1_pass :
    ∀ e ∈ certRowsW_20_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_20_1_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 6, 37), (20, 11, 0, 33), (20, 11, 1, 33), (20, 11, 2, 33), (20, 11, 3, 33),
   (20, 11, 4, 33), (20, 11, 5, 33), (20, 11, 6, 33), (20, 11, 7, 33), (20, 11, 8, 33),
   (20, 11, 9, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_1_1_c2_pass :
    ∀ e ∈ certRowsW_20_1_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_1_1_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_20_1_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 11, 25), (20, 15, 0, 17), (20, 15, 1, 17), (20, 15, 2, 17), (20, 15, 3, 17),
   (20, 15, 4, 17), (20, 15, 5, 17), (20, 15, 6, 17), (20, 15, 7, 17), (20, 15, 8, 17),
   (20, 15, 9, 17), (20, 15, 10, 17), (20, 15, 11, 17), (20, 15, 12, 17), (20, 15, 13, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_1_1_c3_pass :
    ∀ e ∈ certRowsW_20_1_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_1_1_c3 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_20_1_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 15, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_1_1_c4_pass :
    ∀ e ∈ certRowsW_20_1_1_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_1_1_c4 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_20_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 44), (20, 4, 1, 44), (20, 4, 2, 44), (20, 5, 0, 45), (20, 5, 1, 45), (20, 5, 2, 45),
   (20, 5, 3, 45), (20, 5, 4, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_9_8_c0_pass :
    ∀ e ∈ certRowsW_20_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_20_9_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 5, 37), (20, 14, 0, 21), (20, 14, 1, 21), (20, 14, 2, 21), (20, 14, 3, 21),
   (20, 14, 4, 21), (20, 14, 5, 21), (20, 14, 6, 21), (20, 14, 7, 21), (20, 14, 8, 21),
   (20, 14, 9, 21), (20, 14, 10, 21), (20, 14, 11, 21), (20, 14, 12, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_9_8_c1_pass :
    ∀ e ∈ certRowsW_20_9_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_9_8_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_20_9_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 14, 13), (20, 17, 15, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_9_8_c2_pass :
    ∀ e ∈ certRowsW_20_9_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_9_8_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_20_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 39), (20, 9, 1, 39), (20, 9, 2, 39), (20, 9, 3, 39), (20, 9, 4, 39), (20, 9, 5, 39),
   (20, 9, 6, 39), (20, 9, 7, 39), (20, 10, 0, 36), (20, 10, 1, 36), (20, 10, 2, 36),
   (20, 10, 3, 36), (20, 10, 4, 36), (20, 10, 5, 36), (20, 10, 6, 36), (20, 10, 7, 36),
   (20, 10, 8, 36), (20, 10, 9, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_4_c0_pass :
    ∀ e ∈ certRowsW_20_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_20_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 10, 28), (20, 12, 0, 29), (20, 12, 1, 29), (20, 12, 2, 29), (20, 12, 3, 29),
   (20, 12, 4, 29), (20, 12, 5, 29), (20, 12, 6, 29), (20, 12, 7, 29), (20, 12, 8, 29),
   (20, 12, 9, 29), (20, 12, 10, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_4_c1_pass :
    ∀ e ∈ certRowsW_20_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_20_5_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 25), (20, 13, 1, 25), (20, 13, 2, 25), (20, 13, 3, 25), (20, 13, 4, 25),
   (20, 13, 5, 25), (20, 13, 6, 25), (20, 13, 7, 25), (20, 13, 8, 25), (20, 13, 9, 25),
   (20, 13, 10, 25), (20, 13, 11, 25), (20, 13, 12, 21), (20, 14, 13, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_4_c2_pass :
    ∀ e ∈ certRowsW_20_5_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_4_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_20_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 43), (20, 7, 1, 43), (20, 7, 2, 43), (20, 7, 3, 43), (20, 7, 4, 43), (20, 7, 5, 43),
   (20, 8, 7, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_11_8_c0_pass :
    ∀ e ∈ certRowsW_20_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_20_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 8), (20, 17, 1, 8), (20, 17, 2, 8), (20, 17, 3, 8), (20, 17, 4, 8), (20, 17, 5, 8),
   (20, 17, 6, 8), (20, 17, 7, 8), (20, 17, 8, 8), (20, 17, 9, 8), (20, 17, 10, 8),
   (20, 17, 11, 8), (20, 17, 12, 8), (20, 17, 13, 8), (20, 17, 14, 8), (20, 18, 17, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_11_8_c1_pass :
    ∀ e ∈ certRowsW_20_11_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_20_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 44), (20, 6, 1, 44), (20, 6, 2, 44), (20, 6, 3, 44), (20, 6, 4, 44), (20, 7, 6, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_2_c0_pass :
    ∀ e ∈ certRowsW_20_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_20_3_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 41), (20, 8, 1, 41), (20, 8, 2, 41), (20, 8, 3, 41), (20, 8, 4, 41), (20, 8, 5, 41),
   (20, 8, 6, 41), (20, 9, 8, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_2_c1_pass :
    ∀ e ∈ certRowsW_20_3_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_2_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_20_3_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 12), (20, 16, 1, 12), (20, 16, 2, 12), (20, 16, 3, 12), (20, 16, 4, 12),
   (20, 16, 5, 12), (20, 16, 6, 12), (20, 16, 7, 12), (20, 16, 8, 12), (20, 16, 9, 12),
   (20, 16, 10, 12), (20, 16, 11, 12), (20, 16, 12, 12), (20, 16, 13, 12), (20, 16, 14, 12),
   (20, 17, 16, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_2_c2_pass :
    ∀ e ∈ certRowsW_20_3_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_2_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_20_3_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 15, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_2_c3_pass :
    ∀ e ∈ certRowsW_20_3_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_2_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_20_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 41), (20, 3, 1, 41), (20, 4, 3, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_13_8_c0_pass :
    ∀ e ∈ certRowsW_20_13_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_20_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 44), (20, 5, 1, 44), (20, 5, 2, 44), (20, 5, 3, 44), (20, 6, 5, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_13_8_c1_pass :
    ∀ e ∈ certRowsW_20_13_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_20_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 32), (20, 11, 1, 32), (20, 11, 2, 32), (20, 11, 3, 32), (20, 11, 4, 32),
   (20, 11, 5, 32), (20, 11, 6, 32), (20, 11, 7, 32), (20, 11, 8, 32), (20, 11, 9, 32),
   (20, 12, 11, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_13_8_c2_pass :
    ∀ e ∈ certRowsW_20_13_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_20_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 16), (20, 15, 1, 16), (20, 15, 2, 16), (20, 15, 3, 16), (20, 15, 4, 16),
   (20, 15, 5, 16), (20, 15, 6, 16), (20, 15, 7, 16), (20, 15, 8, 16), (20, 15, 9, 16),
   (20, 15, 10, 16), (20, 15, 11, 16), (20, 15, 12, 16), (20, 15, 13, 16), (20, 16, 15, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_13_8_c3_pass :
    ∀ e ∈ certRowsW_20_13_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_20_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 38), (20, 9, 1, 38), (20, 9, 2, 38), (20, 9, 3, 38), (20, 9, 4, 38), (20, 9, 5, 38),
   (20, 9, 6, 38), (20, 9, 7, 38), (20, 10, 9, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_7_4_c0_pass :
    ∀ e ∈ certRowsW_20_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_20_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 16, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_7_4_c1_pass :
    ∀ e ∈ certRowsW_20_7_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_20_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 43), (20, 4, 1, 43), (20, 4, 2, 43), (20, 5, 4, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_15_8_c0_pass :
    ∀ e ∈ certRowsW_20_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_20_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 35), (20, 10, 1, 35), (20, 10, 2, 35), (20, 10, 3, 35), (20, 10, 4, 35),
   (20, 10, 5, 35), (20, 10, 6, 35), (20, 10, 7, 35), (20, 10, 8, 35), (20, 11, 10, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_15_8_c1_pass :
    ∀ e ∈ certRowsW_20_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_20_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 28), (20, 12, 1, 28), (20, 12, 2, 28), (20, 12, 3, 28), (20, 12, 4, 28),
   (20, 12, 5, 28), (20, 12, 6, 28), (20, 12, 7, 28), (20, 12, 8, 28), (20, 12, 9, 28),
   (20, 12, 10, 28), (20, 13, 0, 24), (20, 13, 1, 24), (20, 13, 2, 24), (20, 13, 3, 24),
   (20, 13, 4, 24), (20, 13, 5, 24), (20, 13, 6, 24), (20, 13, 7, 24), (20, 13, 8, 24),
   (20, 13, 9, 24), (20, 13, 10, 24), (20, 13, 11, 24), (20, 13, 12, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_15_8_c2_pass :
    ∀ e ∈ certRowsW_20_15_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_20_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 20), (20, 14, 1, 20), (20, 14, 2, 20), (20, 14, 3, 20), (20, 14, 4, 20),
   (20, 14, 5, 20), (20, 14, 6, 20), (20, 14, 7, 20), (20, 14, 8, 20), (20, 14, 9, 20),
   (20, 14, 10, 20), (20, 14, 11, 20), (20, 14, 12, 20), (20, 14, 13, 16), (20, 15, 14, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_15_8_c3_pass :
    ∀ e ∈ certRowsW_20_15_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_20_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 42), (20, 7, 1, 42), (20, 7, 2, 42), (20, 7, 3, 42), (20, 7, 4, 42), (20, 7, 5, 42),
   (20, 8, 7, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_2_1_c0_pass :
    ∀ e ∈ certRowsW_20_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_20_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 14, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_2_1_c1_pass :
    ∀ e ∈ certRowsW_20_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_20_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 43), (20, 6, 1, 43), (20, 6, 2, 43), (20, 6, 3, 43), (20, 6, 4, 43), (20, 7, 6, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_17_8_c0_pass :
    ∀ e ∈ certRowsW_20_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_20_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 40), (20, 8, 1, 40), (20, 8, 2, 40), (20, 8, 3, 40), (20, 8, 4, 40), (20, 8, 5, 40),
   (20, 8, 6, 40), (20, 9, 8, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_17_8_c1_pass :
    ∀ e ∈ certRowsW_20_17_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_20_17_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 15, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_17_8_c2_pass :
    ∀ e ∈ certRowsW_20_17_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_17_8_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_20_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 43), (20, 5, 1, 43), (20, 5, 2, 43), (20, 5, 3, 43), (20, 6, 5, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_19_8_c0_pass :
    ∀ e ∈ certRowsW_20_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_20_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 31), (20, 11, 1, 31), (20, 11, 2, 31), (20, 11, 3, 31), (20, 11, 4, 31),
   (20, 11, 5, 31), (20, 11, 6, 31), (20, 11, 7, 31), (20, 11, 8, 31), (20, 11, 9, 31),
   (20, 12, 11, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_19_8_c1_pass :
    ∀ e ∈ certRowsW_20_19_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_20_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 37), (20, 9, 1, 37), (20, 9, 2, 37), (20, 9, 3, 37), (20, 9, 4, 37), (20, 9, 5, 37),
   (20, 9, 6, 37), (20, 9, 7, 37), (20, 10, 9, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_2_c0_pass :
    ∀ e ∈ certRowsW_20_5_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_20_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 11), (20, 16, 1, 11), (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11),
   (20, 16, 5, 11), (20, 16, 6, 11), (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11),
   (20, 16, 10, 11), (20, 16, 11, 11), (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11),
   (20, 17, 16, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_2_c1_pass :
    ∀ e ∈ certRowsW_20_5_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_20_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 13, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_2_c2_pass :
    ∀ e ∈ certRowsW_20_5_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_20_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 42), (20, 4, 1, 42), (20, 4, 2, 42), (20, 5, 4, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_21_8_c0_pass :
    ∀ e ∈ certRowsW_20_21_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_20_21_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 34), (20, 10, 1, 34), (20, 10, 2, 34), (20, 10, 3, 34), (20, 10, 4, 34),
   (20, 10, 5, 34), (20, 10, 6, 34), (20, 10, 7, 34), (20, 10, 8, 34), (20, 11, 10, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_21_8_c1_pass :
    ∀ e ∈ certRowsW_20_21_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_21_8_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_20_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 27), (20, 12, 1, 27), (20, 12, 2, 27), (20, 12, 3, 27), (20, 12, 4, 27),
   (20, 12, 5, 27), (20, 12, 6, 27), (20, 12, 7, 27), (20, 12, 8, 27), (20, 12, 9, 27),
   (20, 12, 10, 27), (20, 13, 12, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_43_16_c0_pass :
    ∀ e ∈ certRowsW_20_43_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 43 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_20_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 15), (20, 15, 1, 15), (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15),
   (20, 15, 5, 15), (20, 15, 6, 15), (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15),
   (20, 15, 10, 15), (20, 15, 11, 15), (20, 15, 12, 15), (20, 15, 13, 15), (20, 16, 15, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_43_16_c1_pass :
    ∀ e ∈ certRowsW_20_43_16_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 43 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_20_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 7), (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7),
   (20, 17, 6, 7), (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7),
   (20, 17, 11, 7), (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_43_16_c2_pass :
    ∀ e ∈ certRowsW_20_43_16_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 43 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 19), (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19),
   (20, 14, 5, 19), (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19),
   (20, 14, 10, 19), (20, 14, 11, 19), (20, 14, 12, 19), (20, 15, 14, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_45_16_c0_pass :
    ∀ e ∈ certRowsW_20_45_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 45 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41), (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41),
   (20, 8, 7, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_23_8_c0_pass :
    ∀ e ∈ certRowsW_20_23_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_20_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23), (20, 13, 4, 23),
   (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23), (20, 13, 9, 23),
   (20, 13, 10, 23), (20, 13, 11, 23), (20, 14, 13, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_23_8_c1_pass :
    ∀ e ∈ certRowsW_20_23_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_20_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 39), (20, 8, 1, 39), (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39),
   (20, 8, 6, 39), (20, 9, 8, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_3_1_c0_pass :
    ∀ e ∈ certRowsW_20_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_20_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42), (20, 6, 3, 42), (20, 6, 4, 42), (20, 7, 6, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_49_16_c0_pass :
    ∀ e ∈ certRowsW_20_49_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 49 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_25_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_25_8_c0_pass :
    ∀ e ∈ certRowsW_20_25_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((25 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 25 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_25_8_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((25 : ℚ) / 8) by norm_num] at h

def certRowsW_20_51_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 15, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_51_16_c0_pass :
    ∀ e ∈ certRowsW_20_51_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 51 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c0 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 42), (20, 5, 1, 42), (20, 5, 2, 42), (20, 5, 3, 42), (20, 6, 5, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_27_8_c0_pass :
    ∀ e ∈ certRowsW_20_27_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 27 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 30), (20, 11, 1, 30), (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30),
   (20, 11, 5, 30), (20, 11, 6, 30), (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30),
   (20, 12, 11, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_27_8_c1_pass :
    ∀ e ∈ certRowsW_20_27_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 27 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_57_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 10, 9, 28)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_57_16_c0_pass :
    ∀ e ∈ certRowsW_20_57_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((57 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 57 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_57_16_c0 (by decide +kernel)
  rwa [show (((57 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((57 : ℚ) / 16) by norm_num] at h

def certRowsW_20_59_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 33), (20, 10, 1, 33), (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33),
   (20, 10, 5, 33), (20, 10, 6, 33), (20, 10, 7, 33), (20, 10, 8, 33), (20, 11, 10, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_59_16_c0_pass :
    ∀ e ∈ certRowsW_20_59_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 59 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_59_16_c0 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_20_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 11, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_15_4_c0_pass :
    ∀ e ∈ certRowsW_20_15_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 128 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_20_31_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40), (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40),
   (20, 8, 7, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_31_8_c0_pass :
    ∀ e ∈ certRowsW_20_31_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 31 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 26), (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26),
   (20, 12, 5, 26), (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26),
   (20, 12, 10, 26), (20, 13, 12, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_31_8_c1_pass :
    ∀ e ∈ certRowsW_20_31_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 31 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 16, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_31_8_c2_pass :
    ∀ e ∈ certRowsW_20_31_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 31 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_65_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41), (20, 6, 3, 41), (20, 6, 4, 41), (20, 7, 6, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_65_16_c0_pass :
    ∀ e ∈ certRowsW_20_65_16_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 65 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_65_16_c0 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_20_65_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 38), (20, 8, 1, 38), (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38),
   (20, 8, 6, 38), (20, 9, 8, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_65_16_c1_pass :
    ∀ e ∈ certRowsW_20_65_16_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastW_sound 2 128 65 16 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_65_16_c1 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_20_33_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22), (20, 13, 4, 22),
   (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22), (20, 13, 9, 22),
   (20, 13, 10, 22), (20, 13, 11, 22), (20, 14, 0, 18), (20, 14, 1, 18), (20, 14, 2, 18),
   (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18), (20, 14, 6, 18), (20, 14, 7, 18),
   (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18), (20, 14, 11, 18), (20, 14, 12, 18),
   (20, 14, 13, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_33_8_c0_pass :
    ∀ e ∈ certRowsW_20_33_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 14, 10), (20, 17, 15, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_33_8_c1_pass :
    ∀ e ∈ certRowsW_20_33_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_33_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 10, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_33_8_c2_pass :
    ∀ e ∈ certRowsW_20_33_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 128 33 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_33_8_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((33 : ℚ) / 8) by norm_num] at h

def certRowsW_20_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 10, 9, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_9_2_c0_pass :
    ∀ e ∈ certRowsW_20_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_20_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 29), (20, 11, 1, 29), (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29),
   (20, 11, 5, 29), (20, 11, 6, 29), (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29),
   (20, 12, 11, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_9_2_c1_pass :
    ∀ e ∈ certRowsW_20_9_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_20_9_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 14), (20, 15, 1, 14), (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14),
   (20, 15, 5, 14), (20, 15, 6, 14), (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14),
   (20, 15, 10, 14), (20, 15, 11, 14), (20, 15, 12, 14), (20, 15, 13, 14), (20, 16, 0, 10),
   (20, 16, 1, 10), (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10),
   (20, 16, 6, 10), (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10),
   (20, 16, 11, 10), (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_9_2_c2_pass :
    ∀ e ∈ certRowsW_20_9_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_9_2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_20_9_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 16, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_9_2_c3_pass :
    ∀ e ∈ certRowsW_20_9_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_9_2_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_20_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 39), (20, 7, 1, 39), (20, 7, 2, 39), (20, 7, 3, 39), (20, 7, 4, 39), (20, 7, 5, 39),
   (20, 8, 0, 37), (20, 8, 1, 37), (20, 8, 2, 37), (20, 8, 3, 37), (20, 8, 4, 37), (20, 8, 5, 37),
   (20, 8, 6, 37), (20, 8, 7, 31)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_1_c0_pass :
    ∀ e ∈ certRowsW_20_5_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_20_5_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 8, 29), (20, 10, 0, 32), (20, 10, 1, 32), (20, 10, 2, 32), (20, 10, 3, 32),
   (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32), (20, 10, 7, 32), (20, 10, 8, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_1_c1_pass :
    ∀ e ∈ certRowsW_20_5_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_1_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_20_5_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 10, 24), (20, 18, 9, 2), (20, 18, 14, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_5_1_c2_pass :
    ∀ e ∈ certRowsW_20_5_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_5_1_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_20_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 25), (20, 12, 1, 25), (20, 12, 2, 25), (20, 12, 3, 25), (20, 12, 4, 25),
   (20, 12, 5, 25), (20, 12, 6, 25), (20, 12, 7, 25), (20, 12, 8, 25), (20, 12, 9, 25),
   (20, 12, 10, 25), (20, 13, 12, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_11_2_c0_pass :
    ∀ e ∈ certRowsW_20_11_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 8, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_11_2_c1_pass :
    ∀ e ∈ certRowsW_20_11_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 128 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 28), (20, 11, 1, 28), (20, 11, 2, 28), (20, 11, 3, 28), (20, 11, 4, 28),
   (20, 11, 5, 28), (20, 11, 6, 28), (20, 11, 7, 28), (20, 11, 8, 28), (20, 11, 9, 28),
   (20, 12, 11, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_6_1_c0_pass :
    ∀ e ∈ certRowsW_20_6_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 21), (20, 13, 1, 21), (20, 13, 2, 21), (20, 13, 3, 21), (20, 13, 4, 21),
   (20, 13, 5, 21), (20, 13, 6, 21), (20, 13, 7, 21), (20, 13, 8, 21), (20, 13, 9, 21),
   (20, 13, 10, 21), (20, 13, 11, 21), (20, 14, 13, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_6_1_c1_pass :
    ∀ e ∈ certRowsW_20_6_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 6), (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6),
   (20, 17, 6, 6), (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6),
   (20, 17, 11, 6), (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 18, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_6_1_c2_pass :
    ∀ e ∈ certRowsW_20_6_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 17), (20, 14, 1, 17), (20, 14, 2, 17), (20, 14, 3, 17), (20, 14, 4, 17),
   (20, 14, 5, 17), (20, 14, 6, 17), (20, 14, 7, 17), (20, 14, 8, 17), (20, 14, 9, 17),
   (20, 14, 10, 17), (20, 14, 11, 17), (20, 14, 12, 17), (20, 15, 0, 13), (20, 15, 1, 13),
   (20, 15, 2, 13), (20, 15, 3, 13), (20, 15, 4, 13), (20, 15, 5, 13), (20, 15, 6, 13),
   (20, 15, 7, 13), (20, 15, 8, 13), (20, 15, 9, 13), (20, 15, 10, 13), (20, 15, 11, 13),
   (20, 15, 12, 13), (20, 15, 13, 13), (20, 15, 14, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_7_1_c0_pass :
    ∀ e ∈ certRowsW_20_7_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 15, 5), (20, 18, 5, 2), (20, 18, 6, 2), (20, 18, 13, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_7_1_c1_pass :
    ∀ e ∈ certRowsW_20_7_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c0_pass :
    ∀ e ∈ certRowsW_20_10_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c0 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29), (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41),
   (20, 4, 3, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c1_pass :
    ∀ e ∈ certRowsW_20_10_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c1 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 41), (20, 5, 1, 41), (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40),
   (20, 6, 1, 40), (20, 6, 2, 40), (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c2_pass :
    ∀ e ∈ certRowsW_20_10_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c2 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 38), (20, 7, 1, 38), (20, 7, 2, 38), (20, 7, 3, 38), (20, 7, 4, 38), (20, 7, 5, 38),
   (20, 7, 6, 32), (20, 8, 0, 36), (20, 8, 1, 36), (20, 8, 2, 36), (20, 8, 3, 36), (20, 8, 4, 36),
   (20, 8, 5, 36), (20, 8, 6, 36), (20, 8, 7, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c3_pass :
    ∀ e ∈ certRowsW_20_10_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c3 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 34), (20, 9, 1, 34), (20, 9, 2, 34), (20, 9, 3, 34), (20, 9, 4, 34), (20, 9, 5, 34),
   (20, 9, 6, 34), (20, 9, 7, 34), (20, 9, 8, 28), (20, 10, 0, 31), (20, 10, 1, 31),
   (20, 10, 2, 31), (20, 10, 3, 31), (20, 10, 4, 31), (20, 10, 5, 31), (20, 10, 6, 31),
   (20, 10, 7, 31), (20, 10, 8, 31), (20, 10, 9, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c4_pass :
    ∀ e ∈ certRowsW_20_10_1_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c4 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 27), (20, 11, 1, 27), (20, 11, 2, 27), (20, 11, 3, 27), (20, 11, 4, 27),
   (20, 11, 5, 27), (20, 11, 6, 27), (20, 11, 7, 27), (20, 11, 8, 27), (20, 11, 9, 27),
   (20, 11, 10, 23), (20, 12, 0, 24), (20, 12, 1, 24), (20, 12, 2, 24), (20, 12, 3, 24),
   (20, 12, 4, 24), (20, 12, 5, 24), (20, 12, 6, 24), (20, 12, 7, 24), (20, 12, 8, 24),
   (20, 12, 9, 24), (20, 12, 10, 24), (20, 12, 11, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c5_pass :
    ∀ e ∈ certRowsW_20_10_1_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c5 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 20), (20, 13, 1, 20), (20, 13, 2, 20), (20, 13, 3, 20), (20, 13, 4, 20),
   (20, 13, 5, 20), (20, 13, 6, 20), (20, 13, 7, 20), (20, 13, 8, 20), (20, 13, 9, 20),
   (20, 13, 10, 20), (20, 13, 11, 20), (20, 13, 12, 16), (20, 14, 0, 16), (20, 14, 1, 16),
   (20, 14, 2, 16), (20, 14, 3, 16), (20, 14, 4, 16), (20, 14, 5, 16), (20, 14, 6, 16),
   (20, 14, 7, 16), (20, 14, 8, 16), (20, 14, 9, 16), (20, 14, 10, 16), (20, 14, 11, 16),
   (20, 14, 12, 16), (20, 14, 13, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c6_pass :
    ∀ e ∈ certRowsW_20_10_1_c6, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c6 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 12), (20, 15, 1, 12), (20, 15, 2, 12), (20, 15, 3, 12), (20, 15, 4, 12),
   (20, 15, 5, 12), (20, 15, 6, 12), (20, 15, 7, 12), (20, 15, 8, 12), (20, 15, 9, 12),
   (20, 15, 10, 12), (20, 15, 11, 12), (20, 15, 12, 12), (20, 15, 13, 12), (20, 15, 14, 8),
   (20, 16, 0, 9), (20, 16, 1, 9), (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9), (20, 16, 5, 9),
   (20, 16, 6, 9), (20, 16, 7, 9), (20, 16, 8, 9), (20, 16, 9, 9), (20, 16, 10, 9),
   (20, 16, 11, 9), (20, 16, 12, 9), (20, 16, 13, 9), (20, 16, 14, 9), (20, 16, 15, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c7_pass :
    ∀ e ∈ certRowsW_20_10_1_c7, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c7 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 5), (20, 17, 1, 5), (20, 17, 2, 5), (20, 17, 3, 5), (20, 17, 4, 5), (20, 17, 5, 5),
   (20, 17, 6, 5), (20, 17, 7, 5), (20, 17, 8, 5), (20, 17, 9, 5), (20, 17, 10, 5),
   (20, 17, 11, 5), (20, 17, 12, 5), (20, 17, 13, 5), (20, 17, 14, 5), (20, 17, 15, 4),
   (20, 17, 16, 1), (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2),
   (20, 18, 5, 1), (20, 18, 6, 1), (20, 18, 7, 1), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 1),
   (20, 18, 11, 1), (20, 18, 12, 1), (20, 18, 13, 0), (20, 18, 14, 0), (20, 18, 15, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_20_10_1_c8_pass :
    ∀ e ∈ certRowsW_20_10_1_c8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 128 10 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c8 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certTableW_20 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_20_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_20_5_8_c1),
  ((5 : ℚ) / 8, certRowsW_20_5_8_c2),
  ((5 : ℚ) / 8, certRowsW_20_5_8_c3),
  ((3 : ℚ) / 4, certRowsW_20_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_20_3_4_c1),
  ((3 : ℚ) / 4, certRowsW_20_3_4_c2),
  ((3 : ℚ) / 4, certRowsW_20_3_4_c3),
  ((7 : ℚ) / 8, certRowsW_20_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_20_7_8_c1),
  ((7 : ℚ) / 8, certRowsW_20_7_8_c2),
  ((1 : ℚ), certRowsW_20_1_1_c0),
  ((1 : ℚ), certRowsW_20_1_1_c1),
  ((1 : ℚ), certRowsW_20_1_1_c2),
  ((1 : ℚ), certRowsW_20_1_1_c3),
  ((1 : ℚ), certRowsW_20_1_1_c4),
  ((9 : ℚ) / 8, certRowsW_20_9_8_c0),
  ((9 : ℚ) / 8, certRowsW_20_9_8_c1),
  ((9 : ℚ) / 8, certRowsW_20_9_8_c2),
  ((5 : ℚ) / 4, certRowsW_20_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_20_5_4_c1),
  ((5 : ℚ) / 4, certRowsW_20_5_4_c2),
  ((11 : ℚ) / 8, certRowsW_20_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_20_11_8_c1),
  ((3 : ℚ) / 2, certRowsW_20_3_2_c0),
  ((3 : ℚ) / 2, certRowsW_20_3_2_c1),
  ((3 : ℚ) / 2, certRowsW_20_3_2_c2),
  ((3 : ℚ) / 2, certRowsW_20_3_2_c3),
  ((13 : ℚ) / 8, certRowsW_20_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_20_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_20_13_8_c2),
  ((13 : ℚ) / 8, certRowsW_20_13_8_c3),
  ((7 : ℚ) / 4, certRowsW_20_7_4_c0),
  ((7 : ℚ) / 4, certRowsW_20_7_4_c1),
  ((15 : ℚ) / 8, certRowsW_20_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_20_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_20_15_8_c2),
  ((15 : ℚ) / 8, certRowsW_20_15_8_c3),
  ((2 : ℚ), certRowsW_20_2_1_c0),
  ((2 : ℚ), certRowsW_20_2_1_c1),
  ((17 : ℚ) / 8, certRowsW_20_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_20_17_8_c1),
  ((17 : ℚ) / 8, certRowsW_20_17_8_c2),
  ((19 : ℚ) / 8, certRowsW_20_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_20_19_8_c1),
  ((5 : ℚ) / 2, certRowsW_20_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_20_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_20_5_2_c2),
  ((21 : ℚ) / 8, certRowsW_20_21_8_c0),
  ((21 : ℚ) / 8, certRowsW_20_21_8_c1),
  ((43 : ℚ) / 16, certRowsW_20_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_20_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_20_43_16_c2),
  ((45 : ℚ) / 16, certRowsW_20_45_16_c0),
  ((23 : ℚ) / 8, certRowsW_20_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_20_23_8_c1),
  ((3 : ℚ), certRowsW_20_3_1_c0),
  ((49 : ℚ) / 16, certRowsW_20_49_16_c0),
  ((25 : ℚ) / 8, certRowsW_20_25_8_c0),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c0),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c0),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c1),
  ((57 : ℚ) / 16, certRowsW_20_57_16_c0),
  ((59 : ℚ) / 16, certRowsW_20_59_16_c0),
  ((15 : ℚ) / 4, certRowsW_20_15_4_c0),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c0),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c1),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c2),
  ((65 : ℚ) / 16, certRowsW_20_65_16_c0),
  ((65 : ℚ) / 16, certRowsW_20_65_16_c1),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c0),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c1),
  ((33 : ℚ) / 8, certRowsW_20_33_8_c2),
  ((9 : ℚ) / 2, certRowsW_20_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_20_9_2_c1),
  ((9 : ℚ) / 2, certRowsW_20_9_2_c2),
  ((9 : ℚ) / 2, certRowsW_20_9_2_c3),
  ((5 : ℚ), certRowsW_20_5_1_c0),
  ((5 : ℚ), certRowsW_20_5_1_c1),
  ((5 : ℚ), certRowsW_20_5_1_c2),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_20_11_2_c1),
  ((6 : ℚ), certRowsW_20_6_1_c0),
  ((6 : ℚ), certRowsW_20_6_1_c1),
  ((6 : ℚ), certRowsW_20_6_1_c2),
  ((7 : ℚ), certRowsW_20_7_1_c0),
  ((7 : ℚ), certRowsW_20_7_1_c1),
  ((10 : ℚ), certRowsW_20_10_1_c0),
  ((10 : ℚ), certRowsW_20_10_1_c1),
  ((10 : ℚ), certRowsW_20_10_1_c2),
  ((10 : ℚ), certRowsW_20_10_1_c3),
  ((10 : ℚ), certRowsW_20_10_1_c4),
  ((10 : ℚ), certRowsW_20_10_1_c5),
  ((10 : ℚ), certRowsW_20_10_1_c6),
  ((10 : ℚ), certRowsW_20_10_1_c7),
  ((10 : ℚ), certRowsW_20_10_1_c8)
]

theorem certTableW_20_pass :
    ∀ p ∈ certTableW_20, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 p.1 := by
  intro p hp e he
  simp only [certTableW_20, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_5_8_c0_pass e he
  · exact certRowsW_20_5_8_c1_pass e he
  · exact certRowsW_20_5_8_c2_pass e he
  · exact certRowsW_20_5_8_c3_pass e he
  · exact certRowsW_20_3_4_c0_pass e he
  · exact certRowsW_20_3_4_c1_pass e he
  · exact certRowsW_20_3_4_c2_pass e he
  · exact certRowsW_20_3_4_c3_pass e he
  · exact certRowsW_20_7_8_c0_pass e he
  · exact certRowsW_20_7_8_c1_pass e he
  · exact certRowsW_20_7_8_c2_pass e he
  · exact certRowsW_20_1_1_c0_pass e he
  · exact certRowsW_20_1_1_c1_pass e he
  · exact certRowsW_20_1_1_c2_pass e he
  · exact certRowsW_20_1_1_c3_pass e he
  · exact certRowsW_20_1_1_c4_pass e he
  · exact certRowsW_20_9_8_c0_pass e he
  · exact certRowsW_20_9_8_c1_pass e he
  · exact certRowsW_20_9_8_c2_pass e he
  · exact certRowsW_20_5_4_c0_pass e he
  · exact certRowsW_20_5_4_c1_pass e he
  · exact certRowsW_20_5_4_c2_pass e he
  · exact certRowsW_20_11_8_c0_pass e he
  · exact certRowsW_20_11_8_c1_pass e he
  · exact certRowsW_20_3_2_c0_pass e he
  · exact certRowsW_20_3_2_c1_pass e he
  · exact certRowsW_20_3_2_c2_pass e he
  · exact certRowsW_20_3_2_c3_pass e he
  · exact certRowsW_20_13_8_c0_pass e he
  · exact certRowsW_20_13_8_c1_pass e he
  · exact certRowsW_20_13_8_c2_pass e he
  · exact certRowsW_20_13_8_c3_pass e he
  · exact certRowsW_20_7_4_c0_pass e he
  · exact certRowsW_20_7_4_c1_pass e he
  · exact certRowsW_20_15_8_c0_pass e he
  · exact certRowsW_20_15_8_c1_pass e he
  · exact certRowsW_20_15_8_c2_pass e he
  · exact certRowsW_20_15_8_c3_pass e he
  · exact certRowsW_20_2_1_c0_pass e he
  · exact certRowsW_20_2_1_c1_pass e he
  · exact certRowsW_20_17_8_c0_pass e he
  · exact certRowsW_20_17_8_c1_pass e he
  · exact certRowsW_20_17_8_c2_pass e he
  · exact certRowsW_20_19_8_c0_pass e he
  · exact certRowsW_20_19_8_c1_pass e he
  · exact certRowsW_20_5_2_c0_pass e he
  · exact certRowsW_20_5_2_c1_pass e he
  · exact certRowsW_20_5_2_c2_pass e he
  · exact certRowsW_20_21_8_c0_pass e he
  · exact certRowsW_20_21_8_c1_pass e he
  · exact certRowsW_20_43_16_c0_pass e he
  · exact certRowsW_20_43_16_c1_pass e he
  · exact certRowsW_20_43_16_c2_pass e he
  · exact certRowsW_20_45_16_c0_pass e he
  · exact certRowsW_20_23_8_c0_pass e he
  · exact certRowsW_20_23_8_c1_pass e he
  · exact certRowsW_20_3_1_c0_pass e he
  · exact certRowsW_20_49_16_c0_pass e he
  · exact certRowsW_20_25_8_c0_pass e he
  · exact certRowsW_20_51_16_c0_pass e he
  · exact certRowsW_20_27_8_c0_pass e he
  · exact certRowsW_20_27_8_c1_pass e he
  · exact certRowsW_20_57_16_c0_pass e he
  · exact certRowsW_20_59_16_c0_pass e he
  · exact certRowsW_20_15_4_c0_pass e he
  · exact certRowsW_20_31_8_c0_pass e he
  · exact certRowsW_20_31_8_c1_pass e he
  · exact certRowsW_20_31_8_c2_pass e he
  · exact certRowsW_20_65_16_c0_pass e he
  · exact certRowsW_20_65_16_c1_pass e he
  · exact certRowsW_20_33_8_c0_pass e he
  · exact certRowsW_20_33_8_c1_pass e he
  · exact certRowsW_20_33_8_c2_pass e he
  · exact certRowsW_20_9_2_c0_pass e he
  · exact certRowsW_20_9_2_c1_pass e he
  · exact certRowsW_20_9_2_c2_pass e he
  · exact certRowsW_20_9_2_c3_pass e he
  · exact certRowsW_20_5_1_c0_pass e he
  · exact certRowsW_20_5_1_c1_pass e he
  · exact certRowsW_20_5_1_c2_pass e he
  · exact certRowsW_20_11_2_c0_pass e he
  · exact certRowsW_20_11_2_c1_pass e he
  · exact certRowsW_20_6_1_c0_pass e he
  · exact certRowsW_20_6_1_c1_pass e he
  · exact certRowsW_20_6_1_c2_pass e he
  · exact certRowsW_20_7_1_c0_pass e he
  · exact certRowsW_20_7_1_c1_pass e he
  · exact certRowsW_20_10_1_c0_pass e he
  · exact certRowsW_20_10_1_c1_pass e he
  · exact certRowsW_20_10_1_c2_pass e he
  · exact certRowsW_20_10_1_c3_pass e he
  · exact certRowsW_20_10_1_c4_pass e he
  · exact certRowsW_20_10_1_c5_pass e he
  · exact certRowsW_20_10_1_c6_pass e he
  · exact certRowsW_20_10_1_c7_pass e he
  · exact certRowsW_20_10_1_c8_pass e he

/-! ## Per-Slice Tables (`n = 20`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 5/8`, `M = 128`. -/
def tableRppW_20_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 38), (20, 2, 1, 24), (20, 3, 0, 42), (20, 3, 1, 42), (20, 3, 2, 30),
   (20, 4, 0, 45), (20, 4, 1, 45), (20, 4, 2, 45), (20, 4, 3, 34), (20, 5, 0, 46), (20, 5, 1, 46),
   (20, 5, 2, 46), (20, 5, 3, 46), (20, 5, 4, 37), (20, 6, 0, 45), (20, 6, 1, 45), (20, 6, 2, 45),
   (20, 6, 3, 45), (20, 6, 4, 45), (20, 6, 5, 38), (20, 7, 0, 44), (20, 7, 1, 44), (20, 7, 2, 44),
   (20, 7, 3, 44), (20, 7, 4, 44), (20, 7, 5, 44), (20, 7, 6, 37), (20, 8, 0, 42), (20, 8, 1, 42),
   (20, 8, 2, 42), (20, 8, 3, 42), (20, 8, 4, 42), (20, 8, 5, 42), (20, 8, 6, 42), (20, 8, 7, 36),
   (20, 9, 0, 40), (20, 9, 1, 40), (20, 9, 2, 40), (20, 9, 3, 40), (20, 9, 4, 40), (20, 9, 5, 40),
   (20, 9, 6, 40), (20, 9, 7, 40), (20, 9, 8, 34), (20, 10, 0, 37), (20, 10, 1, 37),
   (20, 10, 2, 37), (20, 10, 3, 37), (20, 10, 4, 37), (20, 10, 5, 37), (20, 10, 6, 37),
   (20, 10, 7, 37), (20, 10, 8, 37), (20, 10, 9, 32), (20, 11, 0, 34), (20, 11, 1, 34),
   (20, 11, 2, 34), (20, 11, 3, 34), (20, 11, 4, 34), (20, 11, 5, 34), (20, 11, 6, 34),
   (20, 11, 7, 34), (20, 11, 8, 34), (20, 11, 9, 34), (20, 11, 10, 29), (20, 12, 0, 30),
   (20, 12, 1, 30), (20, 12, 2, 30), (20, 12, 3, 30), (20, 12, 4, 30), (20, 12, 5, 30),
   (20, 12, 6, 30), (20, 12, 7, 30), (20, 12, 8, 30), (20, 12, 9, 30), (20, 12, 10, 30),
   (20, 12, 11, 26), (20, 13, 0, 26), (20, 13, 1, 26), (20, 13, 2, 26), (20, 13, 3, 26),
   (20, 13, 4, 26), (20, 13, 5, 26), (20, 13, 6, 26), (20, 13, 7, 26), (20, 13, 8, 26),
   (20, 13, 9, 26), (20, 13, 10, 26), (20, 13, 11, 26), (20, 13, 12, 22), (20, 14, 0, 22),
   (20, 14, 1, 22), (20, 14, 2, 22), (20, 14, 3, 22), (20, 14, 4, 22), (20, 14, 5, 22),
   (20, 14, 6, 22), (20, 14, 7, 22), (20, 14, 8, 22), (20, 14, 9, 22), (20, 14, 10, 22),
   (20, 14, 11, 22), (20, 14, 12, 22), (20, 14, 13, 18), (20, 15, 0, 17), (20, 15, 1, 17),
   (20, 15, 2, 17), (20, 15, 3, 17), (20, 15, 4, 17), (20, 15, 5, 17), (20, 15, 6, 17),
   (20, 15, 7, 17), (20, 15, 8, 17), (20, 15, 9, 17), (20, 15, 10, 17), (20, 15, 11, 17),
   (20, 15, 12, 17), (20, 15, 13, 17), (20, 15, 14, 14), (20, 16, 0, 13), (20, 16, 1, 13),
   (20, 16, 2, 13), (20, 16, 3, 13), (20, 16, 4, 13), (20, 16, 5, 13), (20, 16, 6, 13),
   (20, 16, 7, 13), (20, 16, 8, 13), (20, 16, 9, 13), (20, 16, 10, 13), (20, 16, 11, 13),
   (20, 16, 12, 13), (20, 16, 13, 13), (20, 16, 14, 13), (20, 16, 15, 9), (20, 17, 0, 9),
   (20, 17, 1, 9), (20, 17, 2, 9), (20, 17, 3, 9), (20, 17, 4, 9), (20, 17, 5, 9), (20, 17, 6, 9),
   (20, 17, 7, 9), (20, 17, 8, 9), (20, 17, 9, 9), (20, 17, 10, 9), (20, 17, 11, 9),
   (20, 17, 12, 9), (20, 17, 13, 9), (20, 17, 14, 9), (20, 17, 15, 8), (20, 17, 16, 5),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 2),
   (20, 18, 16, 2), (20, 18, 17, 1)]

theorem tableRppW_20_5_8_pass :
    ∀ e ∈ tableRppW_20_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 3/4`, `M = 128`. -/
def tableRppW_20_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 38), (20, 2, 1, 24), (20, 3, 0, 42), (20, 3, 1, 42), (20, 3, 2, 30),
   (20, 4, 0, 44), (20, 4, 1, 44), (20, 4, 2, 44), (20, 4, 3, 34), (20, 5, 0, 45), (20, 5, 1, 45),
   (20, 5, 2, 45), (20, 5, 3, 45), (20, 5, 4, 36), (20, 6, 0, 45), (20, 6, 1, 45), (20, 6, 2, 45),
   (20, 6, 3, 45), (20, 6, 4, 45), (20, 6, 5, 37), (20, 7, 0, 44), (20, 7, 1, 44), (20, 7, 2, 44),
   (20, 7, 3, 44), (20, 7, 4, 44), (20, 7, 5, 44), (20, 7, 6, 37), (20, 8, 0, 42), (20, 8, 1, 42),
   (20, 8, 2, 42), (20, 8, 3, 42), (20, 8, 4, 42), (20, 8, 5, 42), (20, 8, 6, 42), (20, 8, 7, 36),
   (20, 9, 0, 40), (20, 9, 1, 40), (20, 9, 2, 40), (20, 9, 3, 40), (20, 9, 4, 40), (20, 9, 5, 40),
   (20, 9, 6, 40), (20, 9, 7, 40), (20, 9, 8, 34), (20, 10, 0, 37), (20, 10, 1, 37),
   (20, 10, 2, 37), (20, 10, 3, 37), (20, 10, 4, 37), (20, 10, 5, 37), (20, 10, 6, 37),
   (20, 10, 7, 37), (20, 10, 8, 37), (20, 10, 9, 32), (20, 11, 0, 33), (20, 11, 1, 33),
   (20, 11, 2, 33), (20, 11, 3, 33), (20, 11, 4, 33), (20, 11, 5, 33), (20, 11, 6, 33),
   (20, 11, 7, 33), (20, 11, 8, 33), (20, 11, 9, 33), (20, 11, 10, 29), (20, 12, 0, 30),
   (20, 12, 1, 30), (20, 12, 2, 30), (20, 12, 3, 30), (20, 12, 4, 30), (20, 12, 5, 30),
   (20, 12, 6, 30), (20, 12, 7, 30), (20, 12, 8, 30), (20, 12, 9, 30), (20, 12, 10, 30),
   (20, 12, 11, 25), (20, 13, 0, 26), (20, 13, 1, 26), (20, 13, 2, 26), (20, 13, 3, 26),
   (20, 13, 4, 26), (20, 13, 5, 26), (20, 13, 6, 26), (20, 13, 7, 26), (20, 13, 8, 26),
   (20, 13, 9, 26), (20, 13, 10, 26), (20, 13, 11, 26), (20, 13, 12, 22), (20, 14, 0, 21),
   (20, 14, 1, 21), (20, 14, 2, 21), (20, 14, 3, 21), (20, 14, 4, 21), (20, 14, 5, 21),
   (20, 14, 6, 21), (20, 14, 7, 21), (20, 14, 8, 21), (20, 14, 9, 21), (20, 14, 10, 21),
   (20, 14, 11, 21), (20, 14, 12, 21), (20, 14, 13, 18), (20, 15, 0, 17), (20, 15, 1, 17),
   (20, 15, 2, 17), (20, 15, 3, 17), (20, 15, 4, 17), (20, 15, 5, 17), (20, 15, 6, 17),
   (20, 15, 7, 17), (20, 15, 8, 17), (20, 15, 9, 17), (20, 15, 10, 17), (20, 15, 11, 17),
   (20, 15, 12, 17), (20, 15, 13, 17), (20, 15, 14, 13), (20, 16, 0, 13), (20, 16, 1, 13),
   (20, 16, 2, 13), (20, 16, 3, 13), (20, 16, 4, 13), (20, 16, 5, 13), (20, 16, 6, 13),
   (20, 16, 7, 13), (20, 16, 8, 13), (20, 16, 9, 13), (20, 16, 10, 13), (20, 16, 11, 13),
   (20, 16, 12, 13), (20, 16, 13, 13), (20, 16, 14, 13), (20, 16, 15, 9), (20, 17, 0, 9),
   (20, 17, 1, 9), (20, 17, 2, 9), (20, 17, 3, 9), (20, 17, 4, 9), (20, 17, 5, 9), (20, 17, 6, 9),
   (20, 17, 7, 9), (20, 17, 8, 9), (20, 17, 9, 9), (20, 17, 10, 9), (20, 17, 11, 9),
   (20, 17, 12, 9), (20, 17, 13, 9), (20, 17, 14, 9), (20, 17, 15, 7), (20, 17, 16, 5),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 2),
   (20, 18, 16, 2), (20, 18, 17, 1)]

theorem tableRppW_20_3_4_pass :
    ∀ e ∈ tableRppW_20_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 7/8`, `M = 128`. -/
def tableRppW_20_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 38), (20, 2, 1, 24), (20, 3, 0, 42), (20, 3, 1, 42), (20, 3, 2, 30),
   (20, 4, 0, 44), (20, 4, 1, 44), (20, 4, 2, 44), (20, 4, 3, 34), (20, 5, 0, 45), (20, 5, 1, 45),
   (20, 5, 2, 45), (20, 5, 3, 45), (20, 5, 4, 36), (20, 6, 0, 45), (20, 6, 1, 45), (20, 6, 2, 45),
   (20, 6, 3, 45), (20, 6, 4, 45), (20, 6, 5, 37), (20, 7, 0, 44), (20, 7, 1, 44), (20, 7, 2, 44),
   (20, 7, 3, 44), (20, 7, 4, 44), (20, 7, 5, 44), (20, 7, 6, 37), (20, 8, 0, 42), (20, 8, 1, 42),
   (20, 8, 2, 42), (20, 8, 3, 42), (20, 8, 4, 42), (20, 8, 5, 42), (20, 8, 6, 42), (20, 8, 7, 36),
   (20, 9, 0, 39), (20, 9, 1, 39), (20, 9, 2, 39), (20, 9, 3, 39), (20, 9, 4, 39), (20, 9, 5, 39),
   (20, 9, 6, 39), (20, 9, 7, 39), (20, 9, 8, 34), (20, 10, 0, 36), (20, 10, 1, 36),
   (20, 10, 2, 36), (20, 10, 3, 36), (20, 10, 4, 36), (20, 10, 5, 36), (20, 10, 6, 36),
   (20, 10, 7, 36), (20, 10, 8, 36), (20, 10, 9, 31), (20, 11, 0, 33), (20, 11, 1, 33),
   (20, 11, 2, 33), (20, 11, 3, 33), (20, 11, 4, 33), (20, 11, 5, 33), (20, 11, 6, 33),
   (20, 11, 7, 33), (20, 11, 8, 33), (20, 11, 9, 33), (20, 11, 10, 28), (20, 12, 0, 29),
   (20, 12, 1, 29), (20, 12, 2, 29), (20, 12, 3, 29), (20, 12, 4, 29), (20, 12, 5, 29),
   (20, 12, 6, 29), (20, 12, 7, 29), (20, 12, 8, 29), (20, 12, 9, 29), (20, 12, 10, 29),
   (20, 12, 11, 25), (20, 13, 0, 25), (20, 13, 1, 25), (20, 13, 2, 25), (20, 13, 3, 25),
   (20, 13, 4, 25), (20, 13, 5, 25), (20, 13, 6, 25), (20, 13, 7, 25), (20, 13, 8, 25),
   (20, 13, 9, 25), (20, 13, 10, 25), (20, 13, 11, 25), (20, 13, 12, 21), (20, 14, 0, 21),
   (20, 14, 1, 21), (20, 14, 2, 21), (20, 14, 3, 21), (20, 14, 4, 21), (20, 14, 5, 21),
   (20, 14, 6, 21), (20, 14, 7, 21), (20, 14, 8, 21), (20, 14, 9, 21), (20, 14, 10, 21),
   (20, 14, 11, 21), (20, 14, 12, 21), (20, 14, 13, 17), (20, 15, 0, 17), (20, 15, 1, 17),
   (20, 15, 2, 17), (20, 15, 3, 17), (20, 15, 4, 17), (20, 15, 5, 17), (20, 15, 6, 17),
   (20, 15, 7, 17), (20, 15, 8, 17), (20, 15, 9, 17), (20, 15, 10, 17), (20, 15, 11, 17),
   (20, 15, 12, 17), (20, 15, 13, 17), (20, 15, 14, 13), (20, 16, 0, 13), (20, 16, 1, 13),
   (20, 16, 2, 13), (20, 16, 3, 13), (20, 16, 4, 13), (20, 16, 5, 13), (20, 16, 6, 13),
   (20, 16, 7, 13), (20, 16, 8, 13), (20, 16, 9, 13), (20, 16, 10, 13), (20, 16, 11, 13),
   (20, 16, 12, 13), (20, 16, 13, 13), (20, 16, 14, 13), (20, 16, 15, 9), (20, 17, 0, 8),
   (20, 17, 1, 8), (20, 17, 2, 8), (20, 17, 3, 8), (20, 17, 4, 8), (20, 17, 5, 8), (20, 17, 6, 8),
   (20, 17, 7, 8), (20, 17, 8, 8), (20, 17, 9, 8), (20, 17, 10, 8), (20, 17, 11, 8),
   (20, 17, 12, 8), (20, 17, 13, 8), (20, 17, 14, 8), (20, 17, 15, 7), (20, 17, 16, 5),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 2),
   (20, 18, 16, 2), (20, 18, 17, 0)]

theorem tableRppW_20_7_8_pass :
    ∀ e ∈ tableRppW_20_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 1/1`, `M = 128`. -/
def tableRppW_20_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 38), (20, 2, 1, 24), (20, 3, 0, 42), (20, 3, 1, 42), (20, 3, 2, 30),
   (20, 4, 0, 44), (20, 4, 1, 44), (20, 4, 2, 44), (20, 4, 3, 34), (20, 5, 0, 45), (20, 5, 1, 45),
   (20, 5, 2, 45), (20, 5, 3, 45), (20, 5, 4, 36), (20, 6, 0, 45), (20, 6, 1, 45), (20, 6, 2, 45),
   (20, 6, 3, 45), (20, 6, 4, 45), (20, 6, 5, 37), (20, 7, 0, 43), (20, 7, 1, 43), (20, 7, 2, 43),
   (20, 7, 3, 43), (20, 7, 4, 43), (20, 7, 5, 43), (20, 7, 6, 37), (20, 8, 0, 41), (20, 8, 1, 41),
   (20, 8, 2, 41), (20, 8, 3, 41), (20, 8, 4, 41), (20, 8, 5, 41), (20, 8, 6, 41), (20, 8, 7, 35),
   (20, 9, 0, 39), (20, 9, 1, 39), (20, 9, 2, 39), (20, 9, 3, 39), (20, 9, 4, 39), (20, 9, 5, 39),
   (20, 9, 6, 39), (20, 9, 7, 39), (20, 9, 8, 33), (20, 10, 0, 36), (20, 10, 1, 36),
   (20, 10, 2, 36), (20, 10, 3, 36), (20, 10, 4, 36), (20, 10, 5, 36), (20, 10, 6, 36),
   (20, 10, 7, 36), (20, 10, 8, 36), (20, 10, 9, 31), (20, 11, 0, 33), (20, 11, 1, 33),
   (20, 11, 2, 33), (20, 11, 3, 33), (20, 11, 4, 33), (20, 11, 5, 33), (20, 11, 6, 33),
   (20, 11, 7, 33), (20, 11, 8, 33), (20, 11, 9, 33), (20, 11, 10, 28), (20, 12, 0, 29),
   (20, 12, 1, 29), (20, 12, 2, 29), (20, 12, 3, 29), (20, 12, 4, 29), (20, 12, 5, 29),
   (20, 12, 6, 29), (20, 12, 7, 29), (20, 12, 8, 29), (20, 12, 9, 29), (20, 12, 10, 29),
   (20, 12, 11, 25), (20, 13, 0, 25), (20, 13, 1, 25), (20, 13, 2, 25), (20, 13, 3, 25),
   (20, 13, 4, 25), (20, 13, 5, 25), (20, 13, 6, 25), (20, 13, 7, 25), (20, 13, 8, 25),
   (20, 13, 9, 25), (20, 13, 10, 25), (20, 13, 11, 25), (20, 13, 12, 21), (20, 14, 0, 21),
   (20, 14, 1, 21), (20, 14, 2, 21), (20, 14, 3, 21), (20, 14, 4, 21), (20, 14, 5, 21),
   (20, 14, 6, 21), (20, 14, 7, 21), (20, 14, 8, 21), (20, 14, 9, 21), (20, 14, 10, 21),
   (20, 14, 11, 21), (20, 14, 12, 21), (20, 14, 13, 17), (20, 15, 0, 17), (20, 15, 1, 17),
   (20, 15, 2, 17), (20, 15, 3, 17), (20, 15, 4, 17), (20, 15, 5, 17), (20, 15, 6, 17),
   (20, 15, 7, 17), (20, 15, 8, 17), (20, 15, 9, 17), (20, 15, 10, 17), (20, 15, 11, 17),
   (20, 15, 12, 17), (20, 15, 13, 17), (20, 15, 14, 13), (20, 16, 0, 12), (20, 16, 1, 12),
   (20, 16, 2, 12), (20, 16, 3, 12), (20, 16, 4, 12), (20, 16, 5, 12), (20, 16, 6, 12),
   (20, 16, 7, 12), (20, 16, 8, 12), (20, 16, 9, 12), (20, 16, 10, 12), (20, 16, 11, 12),
   (20, 16, 12, 12), (20, 16, 13, 12), (20, 16, 14, 12), (20, 16, 15, 9), (20, 17, 0, 8),
   (20, 17, 1, 8), (20, 17, 2, 8), (20, 17, 3, 8), (20, 17, 4, 8), (20, 17, 5, 8), (20, 17, 6, 8),
   (20, 17, 7, 8), (20, 17, 8, 8), (20, 17, 9, 8), (20, 17, 10, 8), (20, 17, 11, 8),
   (20, 17, 12, 8), (20, 17, 13, 8), (20, 17, 14, 8), (20, 17, 15, 7), (20, 17, 16, 4),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 2),
   (20, 18, 16, 1), (20, 18, 17, 0)]

theorem tableRppW_20_1_1_pass :
    ∀ e ∈ tableRppW_20_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 9/8`, `M = 128`. -/
def tableRppW_20_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 41), (20, 3, 1, 41), (20, 3, 2, 29),
   (20, 4, 0, 44), (20, 4, 1, 44), (20, 4, 2, 44), (20, 4, 3, 33), (20, 5, 0, 45), (20, 5, 1, 45),
   (20, 5, 2, 45), (20, 5, 3, 45), (20, 5, 4, 36), (20, 6, 0, 44), (20, 6, 1, 44), (20, 6, 2, 44),
   (20, 6, 3, 44), (20, 6, 4, 44), (20, 6, 5, 37), (20, 7, 0, 43), (20, 7, 1, 43), (20, 7, 2, 43),
   (20, 7, 3, 43), (20, 7, 4, 43), (20, 7, 5, 43), (20, 7, 6, 36), (20, 8, 0, 41), (20, 8, 1, 41),
   (20, 8, 2, 41), (20, 8, 3, 41), (20, 8, 4, 41), (20, 8, 5, 41), (20, 8, 6, 41), (20, 8, 7, 35),
   (20, 9, 0, 39), (20, 9, 1, 39), (20, 9, 2, 39), (20, 9, 3, 39), (20, 9, 4, 39), (20, 9, 5, 39),
   (20, 9, 6, 39), (20, 9, 7, 39), (20, 9, 8, 33), (20, 10, 0, 36), (20, 10, 1, 36),
   (20, 10, 2, 36), (20, 10, 3, 36), (20, 10, 4, 36), (20, 10, 5, 36), (20, 10, 6, 36),
   (20, 10, 7, 36), (20, 10, 8, 36), (20, 10, 9, 31), (20, 11, 0, 32), (20, 11, 1, 32),
   (20, 11, 2, 32), (20, 11, 3, 32), (20, 11, 4, 32), (20, 11, 5, 32), (20, 11, 6, 32),
   (20, 11, 7, 32), (20, 11, 8, 32), (20, 11, 9, 32), (20, 11, 10, 28), (20, 12, 0, 29),
   (20, 12, 1, 29), (20, 12, 2, 29), (20, 12, 3, 29), (20, 12, 4, 29), (20, 12, 5, 29),
   (20, 12, 6, 29), (20, 12, 7, 29), (20, 12, 8, 29), (20, 12, 9, 29), (20, 12, 10, 29),
   (20, 12, 11, 24), (20, 13, 0, 25), (20, 13, 1, 25), (20, 13, 2, 25), (20, 13, 3, 25),
   (20, 13, 4, 25), (20, 13, 5, 25), (20, 13, 6, 25), (20, 13, 7, 25), (20, 13, 8, 25),
   (20, 13, 9, 25), (20, 13, 10, 25), (20, 13, 11, 25), (20, 13, 12, 21), (20, 14, 0, 21),
   (20, 14, 1, 21), (20, 14, 2, 21), (20, 14, 3, 21), (20, 14, 4, 21), (20, 14, 5, 21),
   (20, 14, 6, 21), (20, 14, 7, 21), (20, 14, 8, 21), (20, 14, 9, 21), (20, 14, 10, 21),
   (20, 14, 11, 21), (20, 14, 12, 21), (20, 14, 13, 17), (20, 15, 0, 16), (20, 15, 1, 16),
   (20, 15, 2, 16), (20, 15, 3, 16), (20, 15, 4, 16), (20, 15, 5, 16), (20, 15, 6, 16),
   (20, 15, 7, 16), (20, 15, 8, 16), (20, 15, 9, 16), (20, 15, 10, 16), (20, 15, 11, 16),
   (20, 15, 12, 16), (20, 15, 13, 16), (20, 15, 14, 13), (20, 16, 0, 12), (20, 16, 1, 12),
   (20, 16, 2, 12), (20, 16, 3, 12), (20, 16, 4, 12), (20, 16, 5, 12), (20, 16, 6, 12),
   (20, 16, 7, 12), (20, 16, 8, 12), (20, 16, 9, 12), (20, 16, 10, 12), (20, 16, 11, 12),
   (20, 16, 12, 12), (20, 16, 13, 12), (20, 16, 14, 12), (20, 16, 15, 8), (20, 17, 0, 8),
   (20, 17, 1, 8), (20, 17, 2, 8), (20, 17, 3, 8), (20, 17, 4, 8), (20, 17, 5, 8), (20, 17, 6, 8),
   (20, 17, 7, 8), (20, 17, 8, 8), (20, 17, 9, 8), (20, 17, 10, 8), (20, 17, 11, 8),
   (20, 17, 12, 8), (20, 17, 13, 8), (20, 17, 14, 8), (20, 17, 15, 7), (20, 17, 16, 4),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 2),
   (20, 18, 16, 1), (20, 18, 17, 0)]

theorem tableRppW_20_9_8_pass :
    ∀ e ∈ tableRppW_20_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 5/4`, `M = 128`. -/
def tableRppW_20_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 41), (20, 3, 1, 41), (20, 3, 2, 29),
   (20, 4, 0, 43), (20, 4, 1, 43), (20, 4, 2, 43), (20, 4, 3, 33), (20, 5, 0, 44), (20, 5, 1, 44),
   (20, 5, 2, 44), (20, 5, 3, 44), (20, 5, 4, 35), (20, 6, 0, 44), (20, 6, 1, 44), (20, 6, 2, 44),
   (20, 6, 3, 44), (20, 6, 4, 44), (20, 6, 5, 36), (20, 7, 0, 43), (20, 7, 1, 43), (20, 7, 2, 43),
   (20, 7, 3, 43), (20, 7, 4, 43), (20, 7, 5, 43), (20, 7, 6, 36), (20, 8, 0, 41), (20, 8, 1, 41),
   (20, 8, 2, 41), (20, 8, 3, 41), (20, 8, 4, 41), (20, 8, 5, 41), (20, 8, 6, 41), (20, 8, 7, 35),
   (20, 9, 0, 39), (20, 9, 1, 39), (20, 9, 2, 39), (20, 9, 3, 39), (20, 9, 4, 39), (20, 9, 5, 39),
   (20, 9, 6, 39), (20, 9, 7, 39), (20, 9, 8, 33), (20, 10, 0, 36), (20, 10, 1, 36),
   (20, 10, 2, 36), (20, 10, 3, 36), (20, 10, 4, 36), (20, 10, 5, 36), (20, 10, 6, 36),
   (20, 10, 7, 36), (20, 10, 8, 36), (20, 10, 9, 31), (20, 11, 0, 32), (20, 11, 1, 32),
   (20, 11, 2, 32), (20, 11, 3, 32), (20, 11, 4, 32), (20, 11, 5, 32), (20, 11, 6, 32),
   (20, 11, 7, 32), (20, 11, 8, 32), (20, 11, 9, 32), (20, 11, 10, 28), (20, 12, 0, 29),
   (20, 12, 1, 29), (20, 12, 2, 29), (20, 12, 3, 29), (20, 12, 4, 29), (20, 12, 5, 29),
   (20, 12, 6, 29), (20, 12, 7, 29), (20, 12, 8, 29), (20, 12, 9, 29), (20, 12, 10, 29),
   (20, 12, 11, 24), (20, 13, 0, 25), (20, 13, 1, 25), (20, 13, 2, 25), (20, 13, 3, 25),
   (20, 13, 4, 25), (20, 13, 5, 25), (20, 13, 6, 25), (20, 13, 7, 25), (20, 13, 8, 25),
   (20, 13, 9, 25), (20, 13, 10, 25), (20, 13, 11, 25), (20, 13, 12, 21), (20, 14, 0, 20),
   (20, 14, 1, 20), (20, 14, 2, 20), (20, 14, 3, 20), (20, 14, 4, 20), (20, 14, 5, 20),
   (20, 14, 6, 20), (20, 14, 7, 20), (20, 14, 8, 20), (20, 14, 9, 20), (20, 14, 10, 20),
   (20, 14, 11, 20), (20, 14, 12, 20), (20, 14, 13, 17), (20, 15, 0, 16), (20, 15, 1, 16),
   (20, 15, 2, 16), (20, 15, 3, 16), (20, 15, 4, 16), (20, 15, 5, 16), (20, 15, 6, 16),
   (20, 15, 7, 16), (20, 15, 8, 16), (20, 15, 9, 16), (20, 15, 10, 16), (20, 15, 11, 16),
   (20, 15, 12, 16), (20, 15, 13, 16), (20, 15, 14, 12), (20, 16, 0, 12), (20, 16, 1, 12),
   (20, 16, 2, 12), (20, 16, 3, 12), (20, 16, 4, 12), (20, 16, 5, 12), (20, 16, 6, 12),
   (20, 16, 7, 12), (20, 16, 8, 12), (20, 16, 9, 12), (20, 16, 10, 12), (20, 16, 11, 12),
   (20, 16, 12, 12), (20, 16, 13, 12), (20, 16, 14, 12), (20, 16, 15, 8), (20, 17, 0, 8),
   (20, 17, 1, 8), (20, 17, 2, 8), (20, 17, 3, 8), (20, 17, 4, 8), (20, 17, 5, 8), (20, 17, 6, 8),
   (20, 17, 7, 8), (20, 17, 8, 8), (20, 17, 9, 8), (20, 17, 10, 8), (20, 17, 11, 8),
   (20, 17, 12, 8), (20, 17, 13, 8), (20, 17, 14, 8), (20, 17, 15, 6), (20, 17, 16, 4),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 2),
   (20, 18, 16, 1), (20, 18, 17, 0)]

theorem tableRppW_20_5_4_pass :
    ∀ e ∈ tableRppW_20_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 11/8`, `M = 128`. -/
def tableRppW_20_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 41), (20, 3, 1, 41), (20, 3, 2, 29),
   (20, 4, 0, 43), (20, 4, 1, 43), (20, 4, 2, 43), (20, 4, 3, 33), (20, 5, 0, 44), (20, 5, 1, 44),
   (20, 5, 2, 44), (20, 5, 3, 44), (20, 5, 4, 35), (20, 6, 0, 44), (20, 6, 1, 44), (20, 6, 2, 44),
   (20, 6, 3, 44), (20, 6, 4, 44), (20, 6, 5, 36), (20, 7, 0, 43), (20, 7, 1, 43), (20, 7, 2, 43),
   (20, 7, 3, 43), (20, 7, 4, 43), (20, 7, 5, 43), (20, 7, 6, 36), (20, 8, 0, 41), (20, 8, 1, 41),
   (20, 8, 2, 41), (20, 8, 3, 41), (20, 8, 4, 41), (20, 8, 5, 41), (20, 8, 6, 41), (20, 8, 7, 35),
   (20, 9, 0, 38), (20, 9, 1, 38), (20, 9, 2, 38), (20, 9, 3, 38), (20, 9, 4, 38), (20, 9, 5, 38),
   (20, 9, 6, 38), (20, 9, 7, 38), (20, 9, 8, 33), (20, 10, 0, 35), (20, 10, 1, 35),
   (20, 10, 2, 35), (20, 10, 3, 35), (20, 10, 4, 35), (20, 10, 5, 35), (20, 10, 6, 35),
   (20, 10, 7, 35), (20, 10, 8, 35), (20, 10, 9, 30), (20, 11, 0, 32), (20, 11, 1, 32),
   (20, 11, 2, 32), (20, 11, 3, 32), (20, 11, 4, 32), (20, 11, 5, 32), (20, 11, 6, 32),
   (20, 11, 7, 32), (20, 11, 8, 32), (20, 11, 9, 32), (20, 11, 10, 27), (20, 12, 0, 28),
   (20, 12, 1, 28), (20, 12, 2, 28), (20, 12, 3, 28), (20, 12, 4, 28), (20, 12, 5, 28),
   (20, 12, 6, 28), (20, 12, 7, 28), (20, 12, 8, 28), (20, 12, 9, 28), (20, 12, 10, 28),
   (20, 12, 11, 24), (20, 13, 0, 24), (20, 13, 1, 24), (20, 13, 2, 24), (20, 13, 3, 24),
   (20, 13, 4, 24), (20, 13, 5, 24), (20, 13, 6, 24), (20, 13, 7, 24), (20, 13, 8, 24),
   (20, 13, 9, 24), (20, 13, 10, 24), (20, 13, 11, 24), (20, 13, 12, 20), (20, 14, 0, 20),
   (20, 14, 1, 20), (20, 14, 2, 20), (20, 14, 3, 20), (20, 14, 4, 20), (20, 14, 5, 20),
   (20, 14, 6, 20), (20, 14, 7, 20), (20, 14, 8, 20), (20, 14, 9, 20), (20, 14, 10, 20),
   (20, 14, 11, 20), (20, 14, 12, 20), (20, 14, 13, 16), (20, 15, 0, 16), (20, 15, 1, 16),
   (20, 15, 2, 16), (20, 15, 3, 16), (20, 15, 4, 16), (20, 15, 5, 16), (20, 15, 6, 16),
   (20, 15, 7, 16), (20, 15, 8, 16), (20, 15, 9, 16), (20, 15, 10, 16), (20, 15, 11, 16),
   (20, 15, 12, 16), (20, 15, 13, 16), (20, 15, 14, 12), (20, 16, 0, 12), (20, 16, 1, 12),
   (20, 16, 2, 12), (20, 16, 3, 12), (20, 16, 4, 12), (20, 16, 5, 12), (20, 16, 6, 12),
   (20, 16, 7, 12), (20, 16, 8, 12), (20, 16, 9, 12), (20, 16, 10, 12), (20, 16, 11, 12),
   (20, 16, 12, 12), (20, 16, 13, 12), (20, 16, 14, 12), (20, 16, 15, 8), (20, 17, 0, 8),
   (20, 17, 1, 8), (20, 17, 2, 8), (20, 17, 3, 8), (20, 17, 4, 8), (20, 17, 5, 8), (20, 17, 6, 8),
   (20, 17, 7, 8), (20, 17, 8, 8), (20, 17, 9, 8), (20, 17, 10, 8), (20, 17, 11, 8),
   (20, 17, 12, 8), (20, 17, 13, 8), (20, 17, 14, 8), (20, 17, 15, 6), (20, 17, 16, 4),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 2),
   (20, 18, 16, 1), (20, 18, 17, 0)]

theorem tableRppW_20_11_8_pass :
    ∀ e ∈ tableRppW_20_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 3/2`, `M = 128`. -/
def tableRppW_20_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 41), (20, 3, 1, 41), (20, 3, 2, 29),
   (20, 4, 0, 43), (20, 4, 1, 43), (20, 4, 2, 43), (20, 4, 3, 33), (20, 5, 0, 44), (20, 5, 1, 44),
   (20, 5, 2, 44), (20, 5, 3, 44), (20, 5, 4, 35), (20, 6, 0, 44), (20, 6, 1, 44), (20, 6, 2, 44),
   (20, 6, 3, 44), (20, 6, 4, 44), (20, 6, 5, 36), (20, 7, 0, 42), (20, 7, 1, 42), (20, 7, 2, 42),
   (20, 7, 3, 42), (20, 7, 4, 42), (20, 7, 5, 42), (20, 7, 6, 36), (20, 8, 0, 41), (20, 8, 1, 41),
   (20, 8, 2, 41), (20, 8, 3, 41), (20, 8, 4, 41), (20, 8, 5, 41), (20, 8, 6, 41), (20, 8, 7, 34),
   (20, 9, 0, 38), (20, 9, 1, 38), (20, 9, 2, 38), (20, 9, 3, 38), (20, 9, 4, 38), (20, 9, 5, 38),
   (20, 9, 6, 38), (20, 9, 7, 38), (20, 9, 8, 33), (20, 10, 0, 35), (20, 10, 1, 35),
   (20, 10, 2, 35), (20, 10, 3, 35), (20, 10, 4, 35), (20, 10, 5, 35), (20, 10, 6, 35),
   (20, 10, 7, 35), (20, 10, 8, 35), (20, 10, 9, 30), (20, 11, 0, 32), (20, 11, 1, 32),
   (20, 11, 2, 32), (20, 11, 3, 32), (20, 11, 4, 32), (20, 11, 5, 32), (20, 11, 6, 32),
   (20, 11, 7, 32), (20, 11, 8, 32), (20, 11, 9, 32), (20, 11, 10, 27), (20, 12, 0, 28),
   (20, 12, 1, 28), (20, 12, 2, 28), (20, 12, 3, 28), (20, 12, 4, 28), (20, 12, 5, 28),
   (20, 12, 6, 28), (20, 12, 7, 28), (20, 12, 8, 28), (20, 12, 9, 28), (20, 12, 10, 28),
   (20, 12, 11, 24), (20, 13, 0, 24), (20, 13, 1, 24), (20, 13, 2, 24), (20, 13, 3, 24),
   (20, 13, 4, 24), (20, 13, 5, 24), (20, 13, 6, 24), (20, 13, 7, 24), (20, 13, 8, 24),
   (20, 13, 9, 24), (20, 13, 10, 24), (20, 13, 11, 24), (20, 13, 12, 20), (20, 14, 0, 20),
   (20, 14, 1, 20), (20, 14, 2, 20), (20, 14, 3, 20), (20, 14, 4, 20), (20, 14, 5, 20),
   (20, 14, 6, 20), (20, 14, 7, 20), (20, 14, 8, 20), (20, 14, 9, 20), (20, 14, 10, 20),
   (20, 14, 11, 20), (20, 14, 12, 20), (20, 14, 13, 16), (20, 15, 0, 16), (20, 15, 1, 16),
   (20, 15, 2, 16), (20, 15, 3, 16), (20, 15, 4, 16), (20, 15, 5, 16), (20, 15, 6, 16),
   (20, 15, 7, 16), (20, 15, 8, 16), (20, 15, 9, 16), (20, 15, 10, 16), (20, 15, 11, 16),
   (20, 15, 12, 16), (20, 15, 13, 16), (20, 15, 14, 12), (20, 16, 0, 12), (20, 16, 1, 12),
   (20, 16, 2, 12), (20, 16, 3, 12), (20, 16, 4, 12), (20, 16, 5, 12), (20, 16, 6, 12),
   (20, 16, 7, 12), (20, 16, 8, 12), (20, 16, 9, 12), (20, 16, 10, 12), (20, 16, 11, 12),
   (20, 16, 12, 12), (20, 16, 13, 12), (20, 16, 14, 12), (20, 16, 15, 8), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 6), (20, 17, 16, 4),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 2),
   (20, 18, 16, 1)]

theorem tableRppW_20_3_2_pass :
    ∀ e ∈ tableRppW_20_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 13/8`, `M = 128`. -/
def tableRppW_20_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 41), (20, 3, 1, 41), (20, 3, 2, 29),
   (20, 4, 0, 43), (20, 4, 1, 43), (20, 4, 2, 43), (20, 4, 3, 33), (20, 5, 0, 44), (20, 5, 1, 44),
   (20, 5, 2, 44), (20, 5, 3, 44), (20, 5, 4, 35), (20, 6, 0, 43), (20, 6, 1, 43), (20, 6, 2, 43),
   (20, 6, 3, 43), (20, 6, 4, 43), (20, 6, 5, 36), (20, 7, 0, 42), (20, 7, 1, 42), (20, 7, 2, 42),
   (20, 7, 3, 42), (20, 7, 4, 42), (20, 7, 5, 42), (20, 7, 6, 35), (20, 8, 0, 40), (20, 8, 1, 40),
   (20, 8, 2, 40), (20, 8, 3, 40), (20, 8, 4, 40), (20, 8, 5, 40), (20, 8, 6, 40), (20, 8, 7, 34),
   (20, 9, 0, 38), (20, 9, 1, 38), (20, 9, 2, 38), (20, 9, 3, 38), (20, 9, 4, 38), (20, 9, 5, 38),
   (20, 9, 6, 38), (20, 9, 7, 38), (20, 9, 8, 32), (20, 10, 0, 35), (20, 10, 1, 35),
   (20, 10, 2, 35), (20, 10, 3, 35), (20, 10, 4, 35), (20, 10, 5, 35), (20, 10, 6, 35),
   (20, 10, 7, 35), (20, 10, 8, 35), (20, 10, 9, 30), (20, 11, 0, 32), (20, 11, 1, 32),
   (20, 11, 2, 32), (20, 11, 3, 32), (20, 11, 4, 32), (20, 11, 5, 32), (20, 11, 6, 32),
   (20, 11, 7, 32), (20, 11, 8, 32), (20, 11, 9, 32), (20, 11, 10, 27), (20, 12, 0, 28),
   (20, 12, 1, 28), (20, 12, 2, 28), (20, 12, 3, 28), (20, 12, 4, 28), (20, 12, 5, 28),
   (20, 12, 6, 28), (20, 12, 7, 28), (20, 12, 8, 28), (20, 12, 9, 28), (20, 12, 10, 28),
   (20, 12, 11, 24), (20, 13, 0, 24), (20, 13, 1, 24), (20, 13, 2, 24), (20, 13, 3, 24),
   (20, 13, 4, 24), (20, 13, 5, 24), (20, 13, 6, 24), (20, 13, 7, 24), (20, 13, 8, 24),
   (20, 13, 9, 24), (20, 13, 10, 24), (20, 13, 11, 24), (20, 13, 12, 20), (20, 14, 0, 20),
   (20, 14, 1, 20), (20, 14, 2, 20), (20, 14, 3, 20), (20, 14, 4, 20), (20, 14, 5, 20),
   (20, 14, 6, 20), (20, 14, 7, 20), (20, 14, 8, 20), (20, 14, 9, 20), (20, 14, 10, 20),
   (20, 14, 11, 20), (20, 14, 12, 20), (20, 14, 13, 16), (20, 15, 0, 16), (20, 15, 1, 16),
   (20, 15, 2, 16), (20, 15, 3, 16), (20, 15, 4, 16), (20, 15, 5, 16), (20, 15, 6, 16),
   (20, 15, 7, 16), (20, 15, 8, 16), (20, 15, 9, 16), (20, 15, 10, 16), (20, 15, 11, 16),
   (20, 15, 12, 16), (20, 15, 13, 16), (20, 15, 14, 12), (20, 16, 0, 11), (20, 16, 1, 11),
   (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11), (20, 16, 5, 11), (20, 16, 6, 11),
   (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11), (20, 16, 10, 11), (20, 16, 11, 11),
   (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11), (20, 16, 15, 8), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 6), (20, 17, 16, 3),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 1),
   (20, 18, 16, 1)]

theorem tableRppW_20_13_8_pass :
    ∀ e ∈ tableRppW_20_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 7/4`, `M = 128`. -/
def tableRppW_20_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 43), (20, 4, 1, 43), (20, 4, 2, 43), (20, 4, 3, 32), (20, 5, 0, 43), (20, 5, 1, 43),
   (20, 5, 2, 43), (20, 5, 3, 43), (20, 5, 4, 35), (20, 6, 0, 43), (20, 6, 1, 43), (20, 6, 2, 43),
   (20, 6, 3, 43), (20, 6, 4, 43), (20, 6, 5, 35), (20, 7, 0, 42), (20, 7, 1, 42), (20, 7, 2, 42),
   (20, 7, 3, 42), (20, 7, 4, 42), (20, 7, 5, 42), (20, 7, 6, 35), (20, 8, 0, 40), (20, 8, 1, 40),
   (20, 8, 2, 40), (20, 8, 3, 40), (20, 8, 4, 40), (20, 8, 5, 40), (20, 8, 6, 40), (20, 8, 7, 34),
   (20, 9, 0, 38), (20, 9, 1, 38), (20, 9, 2, 38), (20, 9, 3, 38), (20, 9, 4, 38), (20, 9, 5, 38),
   (20, 9, 6, 38), (20, 9, 7, 38), (20, 9, 8, 32), (20, 10, 0, 35), (20, 10, 1, 35),
   (20, 10, 2, 35), (20, 10, 3, 35), (20, 10, 4, 35), (20, 10, 5, 35), (20, 10, 6, 35),
   (20, 10, 7, 35), (20, 10, 8, 35), (20, 10, 9, 30), (20, 11, 0, 31), (20, 11, 1, 31),
   (20, 11, 2, 31), (20, 11, 3, 31), (20, 11, 4, 31), (20, 11, 5, 31), (20, 11, 6, 31),
   (20, 11, 7, 31), (20, 11, 8, 31), (20, 11, 9, 31), (20, 11, 10, 27), (20, 12, 0, 28),
   (20, 12, 1, 28), (20, 12, 2, 28), (20, 12, 3, 28), (20, 12, 4, 28), (20, 12, 5, 28),
   (20, 12, 6, 28), (20, 12, 7, 28), (20, 12, 8, 28), (20, 12, 9, 28), (20, 12, 10, 28),
   (20, 12, 11, 23), (20, 13, 0, 24), (20, 13, 1, 24), (20, 13, 2, 24), (20, 13, 3, 24),
   (20, 13, 4, 24), (20, 13, 5, 24), (20, 13, 6, 24), (20, 13, 7, 24), (20, 13, 8, 24),
   (20, 13, 9, 24), (20, 13, 10, 24), (20, 13, 11, 24), (20, 13, 12, 20), (20, 14, 0, 20),
   (20, 14, 1, 20), (20, 14, 2, 20), (20, 14, 3, 20), (20, 14, 4, 20), (20, 14, 5, 20),
   (20, 14, 6, 20), (20, 14, 7, 20), (20, 14, 8, 20), (20, 14, 9, 20), (20, 14, 10, 20),
   (20, 14, 11, 20), (20, 14, 12, 20), (20, 14, 13, 16), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 12), (20, 16, 0, 11), (20, 16, 1, 11),
   (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11), (20, 16, 5, 11), (20, 16, 6, 11),
   (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11), (20, 16, 10, 11), (20, 16, 11, 11),
   (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 6), (20, 17, 16, 3),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 1),
   (20, 18, 16, 1)]

theorem tableRppW_20_7_4_pass :
    ∀ e ∈ tableRppW_20_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 15/8`, `M = 128`. -/
def tableRppW_20_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 43), (20, 4, 1, 43), (20, 4, 2, 43), (20, 4, 3, 32), (20, 5, 0, 43), (20, 5, 1, 43),
   (20, 5, 2, 43), (20, 5, 3, 43), (20, 5, 4, 35), (20, 6, 0, 43), (20, 6, 1, 43), (20, 6, 2, 43),
   (20, 6, 3, 43), (20, 6, 4, 43), (20, 6, 5, 35), (20, 7, 0, 42), (20, 7, 1, 42), (20, 7, 2, 42),
   (20, 7, 3, 42), (20, 7, 4, 42), (20, 7, 5, 42), (20, 7, 6, 35), (20, 8, 0, 40), (20, 8, 1, 40),
   (20, 8, 2, 40), (20, 8, 3, 40), (20, 8, 4, 40), (20, 8, 5, 40), (20, 8, 6, 40), (20, 8, 7, 34),
   (20, 9, 0, 37), (20, 9, 1, 37), (20, 9, 2, 37), (20, 9, 3, 37), (20, 9, 4, 37), (20, 9, 5, 37),
   (20, 9, 6, 37), (20, 9, 7, 37), (20, 9, 8, 32), (20, 10, 0, 35), (20, 10, 1, 35),
   (20, 10, 2, 35), (20, 10, 3, 35), (20, 10, 4, 35), (20, 10, 5, 35), (20, 10, 6, 35),
   (20, 10, 7, 35), (20, 10, 8, 35), (20, 10, 9, 29), (20, 11, 0, 31), (20, 11, 1, 31),
   (20, 11, 2, 31), (20, 11, 3, 31), (20, 11, 4, 31), (20, 11, 5, 31), (20, 11, 6, 31),
   (20, 11, 7, 31), (20, 11, 8, 31), (20, 11, 9, 31), (20, 11, 10, 27), (20, 12, 0, 28),
   (20, 12, 1, 28), (20, 12, 2, 28), (20, 12, 3, 28), (20, 12, 4, 28), (20, 12, 5, 28),
   (20, 12, 6, 28), (20, 12, 7, 28), (20, 12, 8, 28), (20, 12, 9, 28), (20, 12, 10, 28),
   (20, 12, 11, 23), (20, 13, 0, 24), (20, 13, 1, 24), (20, 13, 2, 24), (20, 13, 3, 24),
   (20, 13, 4, 24), (20, 13, 5, 24), (20, 13, 6, 24), (20, 13, 7, 24), (20, 13, 8, 24),
   (20, 13, 9, 24), (20, 13, 10, 24), (20, 13, 11, 24), (20, 13, 12, 20), (20, 14, 0, 20),
   (20, 14, 1, 20), (20, 14, 2, 20), (20, 14, 3, 20), (20, 14, 4, 20), (20, 14, 5, 20),
   (20, 14, 6, 20), (20, 14, 7, 20), (20, 14, 8, 20), (20, 14, 9, 20), (20, 14, 10, 20),
   (20, 14, 11, 20), (20, 14, 12, 20), (20, 14, 13, 16), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 12), (20, 16, 0, 11), (20, 16, 1, 11),
   (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11), (20, 16, 5, 11), (20, 16, 6, 11),
   (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11), (20, 16, 10, 11), (20, 16, 11, 11),
   (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 6), (20, 17, 16, 3),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_15_8_pass :
    ∀ e ∈ tableRppW_20_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 2/1`, `M = 128`. -/
def tableRppW_20_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 42), (20, 4, 1, 42), (20, 4, 2, 42), (20, 4, 3, 32), (20, 5, 0, 43), (20, 5, 1, 43),
   (20, 5, 2, 43), (20, 5, 3, 43), (20, 5, 4, 34), (20, 6, 0, 43), (20, 6, 1, 43), (20, 6, 2, 43),
   (20, 6, 3, 43), (20, 6, 4, 43), (20, 6, 5, 35), (20, 7, 0, 42), (20, 7, 1, 42), (20, 7, 2, 42),
   (20, 7, 3, 42), (20, 7, 4, 42), (20, 7, 5, 42), (20, 7, 6, 35), (20, 8, 0, 40), (20, 8, 1, 40),
   (20, 8, 2, 40), (20, 8, 3, 40), (20, 8, 4, 40), (20, 8, 5, 40), (20, 8, 6, 40), (20, 8, 7, 34),
   (20, 9, 0, 37), (20, 9, 1, 37), (20, 9, 2, 37), (20, 9, 3, 37), (20, 9, 4, 37), (20, 9, 5, 37),
   (20, 9, 6, 37), (20, 9, 7, 37), (20, 9, 8, 32), (20, 10, 0, 34), (20, 10, 1, 34),
   (20, 10, 2, 34), (20, 10, 3, 34), (20, 10, 4, 34), (20, 10, 5, 34), (20, 10, 6, 34),
   (20, 10, 7, 34), (20, 10, 8, 34), (20, 10, 9, 29), (20, 11, 0, 31), (20, 11, 1, 31),
   (20, 11, 2, 31), (20, 11, 3, 31), (20, 11, 4, 31), (20, 11, 5, 31), (20, 11, 6, 31),
   (20, 11, 7, 31), (20, 11, 8, 31), (20, 11, 9, 31), (20, 11, 10, 26), (20, 12, 0, 27),
   (20, 12, 1, 27), (20, 12, 2, 27), (20, 12, 3, 27), (20, 12, 4, 27), (20, 12, 5, 27),
   (20, 12, 6, 27), (20, 12, 7, 27), (20, 12, 8, 27), (20, 12, 9, 27), (20, 12, 10, 27),
   (20, 12, 11, 23), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 19), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 11), (20, 16, 0, 11), (20, 16, 1, 11),
   (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11), (20, 16, 5, 11), (20, 16, 6, 11),
   (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11), (20, 16, 10, 11), (20, 16, 11, 11),
   (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 6), (20, 17, 16, 3),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 2), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_2_1_pass :
    ∀ e ∈ tableRppW_20_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 17/8`, `M = 128`. -/
def tableRppW_20_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 42), (20, 4, 1, 42), (20, 4, 2, 42), (20, 4, 3, 32), (20, 5, 0, 43), (20, 5, 1, 43),
   (20, 5, 2, 43), (20, 5, 3, 43), (20, 5, 4, 34), (20, 6, 0, 43), (20, 6, 1, 43), (20, 6, 2, 43),
   (20, 6, 3, 43), (20, 6, 4, 43), (20, 6, 5, 35), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 35), (20, 8, 0, 40), (20, 8, 1, 40),
   (20, 8, 2, 40), (20, 8, 3, 40), (20, 8, 4, 40), (20, 8, 5, 40), (20, 8, 6, 40), (20, 8, 7, 33),
   (20, 9, 0, 37), (20, 9, 1, 37), (20, 9, 2, 37), (20, 9, 3, 37), (20, 9, 4, 37), (20, 9, 5, 37),
   (20, 9, 6, 37), (20, 9, 7, 37), (20, 9, 8, 32), (20, 10, 0, 34), (20, 10, 1, 34),
   (20, 10, 2, 34), (20, 10, 3, 34), (20, 10, 4, 34), (20, 10, 5, 34), (20, 10, 6, 34),
   (20, 10, 7, 34), (20, 10, 8, 34), (20, 10, 9, 29), (20, 11, 0, 31), (20, 11, 1, 31),
   (20, 11, 2, 31), (20, 11, 3, 31), (20, 11, 4, 31), (20, 11, 5, 31), (20, 11, 6, 31),
   (20, 11, 7, 31), (20, 11, 8, 31), (20, 11, 9, 31), (20, 11, 10, 26), (20, 12, 0, 27),
   (20, 12, 1, 27), (20, 12, 2, 27), (20, 12, 3, 27), (20, 12, 4, 27), (20, 12, 5, 27),
   (20, 12, 6, 27), (20, 12, 7, 27), (20, 12, 8, 27), (20, 12, 9, 27), (20, 12, 10, 27),
   (20, 12, 11, 23), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 19), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 11), (20, 16, 0, 11), (20, 16, 1, 11),
   (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11), (20, 16, 5, 11), (20, 16, 6, 11),
   (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11), (20, 16, 10, 11), (20, 16, 11, 11),
   (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 6), (20, 17, 16, 3),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_17_8_pass :
    ∀ e ∈ tableRppW_20_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 9/4`, `M = 128`. -/
def tableRppW_20_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 42), (20, 4, 1, 42), (20, 4, 2, 42), (20, 4, 3, 32), (20, 5, 0, 43), (20, 5, 1, 43),
   (20, 5, 2, 43), (20, 5, 3, 43), (20, 5, 4, 34), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 35), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 33),
   (20, 9, 0, 37), (20, 9, 1, 37), (20, 9, 2, 37), (20, 9, 3, 37), (20, 9, 4, 37), (20, 9, 5, 37),
   (20, 9, 6, 37), (20, 9, 7, 37), (20, 9, 8, 31), (20, 10, 0, 34), (20, 10, 1, 34),
   (20, 10, 2, 34), (20, 10, 3, 34), (20, 10, 4, 34), (20, 10, 5, 34), (20, 10, 6, 34),
   (20, 10, 7, 34), (20, 10, 8, 34), (20, 10, 9, 29), (20, 11, 0, 31), (20, 11, 1, 31),
   (20, 11, 2, 31), (20, 11, 3, 31), (20, 11, 4, 31), (20, 11, 5, 31), (20, 11, 6, 31),
   (20, 11, 7, 31), (20, 11, 8, 31), (20, 11, 9, 31), (20, 11, 10, 26), (20, 12, 0, 27),
   (20, 12, 1, 27), (20, 12, 2, 27), (20, 12, 3, 27), (20, 12, 4, 27), (20, 12, 5, 27),
   (20, 12, 6, 27), (20, 12, 7, 27), (20, 12, 8, 27), (20, 12, 9, 27), (20, 12, 10, 27),
   (20, 12, 11, 23), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 19), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 11), (20, 16, 0, 11), (20, 16, 1, 11),
   (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11), (20, 16, 5, 11), (20, 16, 6, 11),
   (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11), (20, 16, 10, 11), (20, 16, 11, 11),
   (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 5), (20, 17, 16, 3),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_9_4_pass :
    ∀ e ∈ tableRppW_20_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 19/8`, `M = 128`. -/
def tableRppW_20_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 42), (20, 4, 1, 42), (20, 4, 2, 42), (20, 4, 3, 32), (20, 5, 0, 43), (20, 5, 1, 43),
   (20, 5, 2, 43), (20, 5, 3, 43), (20, 5, 4, 34), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 35), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 33),
   (20, 9, 0, 37), (20, 9, 1, 37), (20, 9, 2, 37), (20, 9, 3, 37), (20, 9, 4, 37), (20, 9, 5, 37),
   (20, 9, 6, 37), (20, 9, 7, 37), (20, 9, 8, 31), (20, 10, 0, 34), (20, 10, 1, 34),
   (20, 10, 2, 34), (20, 10, 3, 34), (20, 10, 4, 34), (20, 10, 5, 34), (20, 10, 6, 34),
   (20, 10, 7, 34), (20, 10, 8, 34), (20, 10, 9, 29), (20, 11, 0, 31), (20, 11, 1, 31),
   (20, 11, 2, 31), (20, 11, 3, 31), (20, 11, 4, 31), (20, 11, 5, 31), (20, 11, 6, 31),
   (20, 11, 7, 31), (20, 11, 8, 31), (20, 11, 9, 31), (20, 11, 10, 26), (20, 12, 0, 27),
   (20, 12, 1, 27), (20, 12, 2, 27), (20, 12, 3, 27), (20, 12, 4, 27), (20, 12, 5, 27),
   (20, 12, 6, 27), (20, 12, 7, 27), (20, 12, 8, 27), (20, 12, 9, 27), (20, 12, 10, 27),
   (20, 12, 11, 23), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 19), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 11), (20, 16, 0, 11), (20, 16, 1, 11),
   (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11), (20, 16, 5, 11), (20, 16, 6, 11),
   (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11), (20, 16, 10, 11), (20, 16, 11, 11),
   (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 5), (20, 17, 16, 3),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_19_8_pass :
    ∀ e ∈ tableRppW_20_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 5/2`, `M = 128`. -/
def tableRppW_20_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 42), (20, 4, 1, 42), (20, 4, 2, 42), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 34), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 33),
   (20, 9, 0, 37), (20, 9, 1, 37), (20, 9, 2, 37), (20, 9, 3, 37), (20, 9, 4, 37), (20, 9, 5, 37),
   (20, 9, 6, 37), (20, 9, 7, 37), (20, 9, 8, 31), (20, 10, 0, 34), (20, 10, 1, 34),
   (20, 10, 2, 34), (20, 10, 3, 34), (20, 10, 4, 34), (20, 10, 5, 34), (20, 10, 6, 34),
   (20, 10, 7, 34), (20, 10, 8, 34), (20, 10, 9, 29), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 26), (20, 12, 0, 27),
   (20, 12, 1, 27), (20, 12, 2, 27), (20, 12, 3, 27), (20, 12, 4, 27), (20, 12, 5, 27),
   (20, 12, 6, 27), (20, 12, 7, 27), (20, 12, 8, 27), (20, 12, 9, 27), (20, 12, 10, 27),
   (20, 12, 11, 22), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 19), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 11), (20, 16, 0, 11), (20, 16, 1, 11),
   (20, 16, 2, 11), (20, 16, 3, 11), (20, 16, 4, 11), (20, 16, 5, 11), (20, 16, 6, 11),
   (20, 16, 7, 11), (20, 16, 8, 11), (20, 16, 9, 11), (20, 16, 10, 11), (20, 16, 11, 11),
   (20, 16, 12, 11), (20, 16, 13, 11), (20, 16, 14, 11), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 5), (20, 17, 16, 3),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 2), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_5_2_pass :
    ∀ e ∈ tableRppW_20_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 21/8`, `M = 128`. -/
def tableRppW_20_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 42), (20, 4, 1, 42), (20, 4, 2, 42), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 34), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 33),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 31), (20, 10, 0, 34), (20, 10, 1, 34),
   (20, 10, 2, 34), (20, 10, 3, 34), (20, 10, 4, 34), (20, 10, 5, 34), (20, 10, 6, 34),
   (20, 10, 7, 34), (20, 10, 8, 34), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 26), (20, 12, 0, 27),
   (20, 12, 1, 27), (20, 12, 2, 27), (20, 12, 3, 27), (20, 12, 4, 27), (20, 12, 5, 27),
   (20, 12, 6, 27), (20, 12, 7, 27), (20, 12, 8, 27), (20, 12, 9, 27), (20, 12, 10, 27),
   (20, 12, 11, 22), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 19), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 11), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_21_8_pass :
    ∀ e ∈ tableRppW_20_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 43/16`, `M = 128`. -/
def tableRppW_20_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 33),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 31), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 27),
   (20, 12, 1, 27), (20, 12, 2, 27), (20, 12, 3, 27), (20, 12, 4, 27), (20, 12, 5, 27),
   (20, 12, 6, 27), (20, 12, 7, 27), (20, 12, 8, 27), (20, 12, 9, 27), (20, 12, 10, 27),
   (20, 12, 11, 22), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 19), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 15), (20, 15, 1, 15),
   (20, 15, 2, 15), (20, 15, 3, 15), (20, 15, 4, 15), (20, 15, 5, 15), (20, 15, 6, 15),
   (20, 15, 7, 15), (20, 15, 8, 15), (20, 15, 9, 15), (20, 15, 10, 15), (20, 15, 11, 15),
   (20, 15, 12, 15), (20, 15, 13, 15), (20, 15, 14, 11), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 7), (20, 17, 0, 7),
   (20, 17, 1, 7), (20, 17, 2, 7), (20, 17, 3, 7), (20, 17, 4, 7), (20, 17, 5, 7), (20, 17, 6, 7),
   (20, 17, 7, 7), (20, 17, 8, 7), (20, 17, 9, 7), (20, 17, 10, 7), (20, 17, 11, 7),
   (20, 17, 12, 7), (20, 17, 13, 7), (20, 17, 14, 7), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_43_16_pass :
    ∀ e ∈ tableRppW_20_43_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 11/4`, `M = 128`. -/
def tableRppW_20_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 33),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 31), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 18), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 11), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_11_4_pass :
    ∀ e ∈ tableRppW_20_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 45/16`, `M = 128`. -/
def tableRppW_20_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 33),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 31), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 18), (20, 14, 0, 19),
   (20, 14, 1, 19), (20, 14, 2, 19), (20, 14, 3, 19), (20, 14, 4, 19), (20, 14, 5, 19),
   (20, 14, 6, 19), (20, 14, 7, 19), (20, 14, 8, 19), (20, 14, 9, 19), (20, 14, 10, 19),
   (20, 14, 11, 19), (20, 14, 12, 19), (20, 14, 13, 15), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 11), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_45_16_pass :
    ∀ e ∈ tableRppW_20_45_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 23/8`, `M = 128`. -/
def tableRppW_20_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 41), (20, 7, 1, 41), (20, 7, 2, 41),
   (20, 7, 3, 41), (20, 7, 4, 41), (20, 7, 5, 41), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 33),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 31), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 23), (20, 13, 1, 23), (20, 13, 2, 23), (20, 13, 3, 23),
   (20, 13, 4, 23), (20, 13, 5, 23), (20, 13, 6, 23), (20, 13, 7, 23), (20, 13, 8, 23),
   (20, 13, 9, 23), (20, 13, 10, 23), (20, 13, 11, 23), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 15), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_23_8_pass :
    ∀ e ∈ tableRppW_20_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 47/16`, `M = 128`. -/
def tableRppW_20_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 31), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_47_16_pass :
    ∀ e ∈ tableRppW_20_47_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 3/1`, `M = 128`. -/
def tableRppW_20_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 34), (20, 8, 0, 39), (20, 8, 1, 39),
   (20, 8, 2, 39), (20, 8, 3, 39), (20, 8, 4, 39), (20, 8, 5, 39), (20, 8, 6, 39), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 31), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_3_1_pass :
    ∀ e ∈ tableRppW_20_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 49/16`, `M = 128`. -/
def tableRppW_20_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 42), (20, 6, 1, 42), (20, 6, 2, 42),
   (20, 6, 3, 42), (20, 6, 4, 42), (20, 6, 5, 34), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 34), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_49_16_pass :
    ∀ e ∈ tableRppW_20_49_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 25/8`, `M = 128`. -/
def tableRppW_20_25_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 34), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 2), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_25_8_pass :
    ∀ e ∈ tableRppW_20_25_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((25 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 51/16`, `M = 128`. -/
def tableRppW_20_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 34), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 1),
   (20, 18, 16, 0)]

theorem tableRppW_20_51_16_pass :
    ∀ e ∈ tableRppW_20_51_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 13/4`, `M = 128`. -/
def tableRppW_20_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 34), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_13_4_pass :
    ∀ e ∈ tableRppW_20_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 53/16`, `M = 128`. -/
def tableRppW_20_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 34), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_53_16_pass :
    ∀ e ∈ tableRppW_20_53_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 27/8`, `M = 128`. -/
def tableRppW_20_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 42), (20, 5, 1, 42),
   (20, 5, 2, 42), (20, 5, 3, 42), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 34), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 30), (20, 11, 1, 30),
   (20, 11, 2, 30), (20, 11, 3, 30), (20, 11, 4, 30), (20, 11, 5, 30), (20, 11, 6, 30),
   (20, 11, 7, 30), (20, 11, 8, 30), (20, 11, 9, 30), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 22), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_27_8_pass :
    ∀ e ∈ tableRppW_20_27_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 55/16`, `M = 128`. -/
def tableRppW_20_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_55_16_pass :
    ∀ e ∈ tableRppW_20_55_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 7/2`, `M = 128`. -/
def tableRppW_20_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_7_2_pass :
    ∀ e ∈ tableRppW_20_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 57/16`, `M = 128`. -/
def tableRppW_20_57_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 36), (20, 9, 1, 36), (20, 9, 2, 36), (20, 9, 3, 36), (20, 9, 4, 36), (20, 9, 5, 36),
   (20, 9, 6, 36), (20, 9, 7, 36), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 28), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_57_16_pass :
    ∀ e ∈ tableRppW_20_57_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((57 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 29/8`, `M = 128`. -/
def tableRppW_20_29_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_29_8_pass :
    ∀ e ∈ tableRppW_20_29_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((29 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 59/16`, `M = 128`. -/
def tableRppW_20_59_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 30), (20, 10, 0, 33), (20, 10, 1, 33),
   (20, 10, 2, 33), (20, 10, 3, 33), (20, 10, 4, 33), (20, 10, 5, 33), (20, 10, 6, 33),
   (20, 10, 7, 33), (20, 10, 8, 33), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 25), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_59_16_pass :
    ∀ e ∈ tableRppW_20_59_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((59 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 15/4`, `M = 128`. -/
def tableRppW_20_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 30), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 24), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 2), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_15_4_pass :
    ∀ e ∈ tableRppW_20_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 61/16`, `M = 128`. -/
def tableRppW_20_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 30), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 24), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 1), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_61_16_pass :
    ∀ e ∈ tableRppW_20_61_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 31/8`, `M = 128`. -/
def tableRppW_20_31_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 40), (20, 7, 1, 40), (20, 7, 2, 40),
   (20, 7, 3, 40), (20, 7, 4, 40), (20, 7, 5, 40), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 32),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 30), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 24), (20, 12, 0, 26),
   (20, 12, 1, 26), (20, 12, 2, 26), (20, 12, 3, 26), (20, 12, 4, 26), (20, 12, 5, 26),
   (20, 12, 6, 26), (20, 12, 7, 26), (20, 12, 8, 26), (20, 12, 9, 26), (20, 12, 10, 26),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 18), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 1), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0),
   (20, 18, 16, 0)]

theorem tableRppW_20_31_8_pass :
    ∀ e ∈ tableRppW_20_31_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((31 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 63/16`, `M = 128`. -/
def tableRppW_20_63_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 39), (20, 7, 1, 39), (20, 7, 2, 39),
   (20, 7, 3, 39), (20, 7, 4, 39), (20, 7, 5, 39), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 31),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 30), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 24), (20, 12, 0, 25),
   (20, 12, 1, 25), (20, 12, 2, 25), (20, 12, 3, 25), (20, 12, 4, 25), (20, 12, 5, 25),
   (20, 12, 6, 25), (20, 12, 7, 25), (20, 12, 8, 25), (20, 12, 9, 25), (20, 12, 10, 25),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 17), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 1), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0)]

theorem tableRppW_20_63_16_pass :
    ∀ e ∈ tableRppW_20_63_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((63 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 4/1`, `M = 128`. -/
def tableRppW_20_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 39), (20, 7, 1, 39), (20, 7, 2, 39),
   (20, 7, 3, 39), (20, 7, 4, 39), (20, 7, 5, 39), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 31),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 30), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 24), (20, 12, 0, 25),
   (20, 12, 1, 25), (20, 12, 2, 25), (20, 12, 3, 25), (20, 12, 4, 25), (20, 12, 5, 25),
   (20, 12, 6, 25), (20, 12, 7, 25), (20, 12, 8, 25), (20, 12, 9, 25), (20, 12, 10, 25),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 17), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 1), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0)]

theorem tableRppW_20_4_1_pass :
    ∀ e ∈ tableRppW_20_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 65/16`, `M = 128`. -/
def tableRppW_20_65_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 41), (20, 6, 1, 41), (20, 6, 2, 41),
   (20, 6, 3, 41), (20, 6, 4, 41), (20, 6, 5, 33), (20, 7, 0, 39), (20, 7, 1, 39), (20, 7, 2, 39),
   (20, 7, 3, 39), (20, 7, 4, 39), (20, 7, 5, 39), (20, 7, 6, 33), (20, 8, 0, 38), (20, 8, 1, 38),
   (20, 8, 2, 38), (20, 8, 3, 38), (20, 8, 4, 38), (20, 8, 5, 38), (20, 8, 6, 38), (20, 8, 7, 31),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 30), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 24), (20, 12, 0, 25),
   (20, 12, 1, 25), (20, 12, 2, 25), (20, 12, 3, 25), (20, 12, 4, 25), (20, 12, 5, 25),
   (20, 12, 6, 25), (20, 12, 7, 25), (20, 12, 8, 25), (20, 12, 9, 25), (20, 12, 10, 25),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 17), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 1), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0)]

theorem tableRppW_20_65_16_pass :
    ∀ e ∈ tableRppW_20_65_16, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((65 : ℚ) / 16) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 33/8`, `M = 128`. -/
def tableRppW_20_33_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 39), (20, 7, 1, 39), (20, 7, 2, 39),
   (20, 7, 3, 39), (20, 7, 4, 39), (20, 7, 5, 39), (20, 7, 6, 32), (20, 8, 0, 37), (20, 8, 1, 37),
   (20, 8, 2, 37), (20, 8, 3, 37), (20, 8, 4, 37), (20, 8, 5, 37), (20, 8, 6, 37), (20, 8, 7, 31),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 29), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 24), (20, 12, 0, 25),
   (20, 12, 1, 25), (20, 12, 2, 25), (20, 12, 3, 25), (20, 12, 4, 25), (20, 12, 5, 25),
   (20, 12, 6, 25), (20, 12, 7, 25), (20, 12, 8, 25), (20, 12, 9, 25), (20, 12, 10, 25),
   (20, 12, 11, 21), (20, 13, 0, 22), (20, 13, 1, 22), (20, 13, 2, 22), (20, 13, 3, 22),
   (20, 13, 4, 22), (20, 13, 5, 22), (20, 13, 6, 22), (20, 13, 7, 22), (20, 13, 8, 22),
   (20, 13, 9, 22), (20, 13, 10, 22), (20, 13, 11, 22), (20, 13, 12, 17), (20, 14, 0, 18),
   (20, 14, 1, 18), (20, 14, 2, 18), (20, 14, 3, 18), (20, 14, 4, 18), (20, 14, 5, 18),
   (20, 14, 6, 18), (20, 14, 7, 18), (20, 14, 8, 18), (20, 14, 9, 18), (20, 14, 10, 18),
   (20, 14, 11, 18), (20, 14, 12, 18), (20, 14, 13, 14), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 10), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 5), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 2),
   (20, 18, 11, 1), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0)]

theorem tableRppW_20_33_8_pass :
    ∀ e ∈ tableRppW_20_33_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((33 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 9/2`, `M = 128`. -/
def tableRppW_20_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 39), (20, 7, 1, 39), (20, 7, 2, 39),
   (20, 7, 3, 39), (20, 7, 4, 39), (20, 7, 5, 39), (20, 7, 6, 32), (20, 8, 0, 37), (20, 8, 1, 37),
   (20, 8, 2, 37), (20, 8, 3, 37), (20, 8, 4, 37), (20, 8, 5, 37), (20, 8, 6, 37), (20, 8, 7, 31),
   (20, 9, 0, 35), (20, 9, 1, 35), (20, 9, 2, 35), (20, 9, 3, 35), (20, 9, 4, 35), (20, 9, 5, 35),
   (20, 9, 6, 35), (20, 9, 7, 35), (20, 9, 8, 29), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 27), (20, 11, 0, 29), (20, 11, 1, 29),
   (20, 11, 2, 29), (20, 11, 3, 29), (20, 11, 4, 29), (20, 11, 5, 29), (20, 11, 6, 29),
   (20, 11, 7, 29), (20, 11, 8, 29), (20, 11, 9, 29), (20, 11, 10, 24), (20, 12, 0, 25),
   (20, 12, 1, 25), (20, 12, 2, 25), (20, 12, 3, 25), (20, 12, 4, 25), (20, 12, 5, 25),
   (20, 12, 6, 25), (20, 12, 7, 25), (20, 12, 8, 25), (20, 12, 9, 25), (20, 12, 10, 25),
   (20, 12, 11, 21), (20, 13, 0, 21), (20, 13, 1, 21), (20, 13, 2, 21), (20, 13, 3, 21),
   (20, 13, 4, 21), (20, 13, 5, 21), (20, 13, 6, 21), (20, 13, 7, 21), (20, 13, 8, 21),
   (20, 13, 9, 21), (20, 13, 10, 21), (20, 13, 11, 21), (20, 13, 12, 17), (20, 14, 0, 17),
   (20, 14, 1, 17), (20, 14, 2, 17), (20, 14, 3, 17), (20, 14, 4, 17), (20, 14, 5, 17),
   (20, 14, 6, 17), (20, 14, 7, 17), (20, 14, 8, 17), (20, 14, 9, 17), (20, 14, 10, 17),
   (20, 14, 11, 17), (20, 14, 12, 17), (20, 14, 13, 13), (20, 15, 0, 14), (20, 15, 1, 14),
   (20, 15, 2, 14), (20, 15, 3, 14), (20, 15, 4, 14), (20, 15, 5, 14), (20, 15, 6, 14),
   (20, 15, 7, 14), (20, 15, 8, 14), (20, 15, 9, 14), (20, 15, 10, 14), (20, 15, 11, 14),
   (20, 15, 12, 14), (20, 15, 13, 14), (20, 15, 14, 9), (20, 16, 0, 10), (20, 16, 1, 10),
   (20, 16, 2, 10), (20, 16, 3, 10), (20, 16, 4, 10), (20, 16, 5, 10), (20, 16, 6, 10),
   (20, 16, 7, 10), (20, 16, 8, 10), (20, 16, 9, 10), (20, 16, 10, 10), (20, 16, 11, 10),
   (20, 16, 12, 10), (20, 16, 13, 10), (20, 16, 14, 10), (20, 16, 15, 6), (20, 17, 0, 6),
   (20, 17, 1, 6), (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6),
   (20, 17, 7, 6), (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6),
   (20, 17, 12, 6), (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 4), (20, 17, 16, 2),
   (20, 18, 0, 2), (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2),
   (20, 18, 6, 2), (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 1),
   (20, 18, 11, 1), (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0)]

theorem tableRppW_20_9_2_pass :
    ∀ e ∈ tableRppW_20_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 5/1`, `M = 128`. -/
def tableRppW_20_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 39), (20, 7, 1, 39), (20, 7, 2, 39),
   (20, 7, 3, 39), (20, 7, 4, 39), (20, 7, 5, 39), (20, 7, 6, 32), (20, 8, 0, 37), (20, 8, 1, 37),
   (20, 8, 2, 37), (20, 8, 3, 37), (20, 8, 4, 37), (20, 8, 5, 37), (20, 8, 6, 37), (20, 8, 7, 31),
   (20, 9, 0, 34), (20, 9, 1, 34), (20, 9, 2, 34), (20, 9, 3, 34), (20, 9, 4, 34), (20, 9, 5, 34),
   (20, 9, 6, 34), (20, 9, 7, 34), (20, 9, 8, 29), (20, 10, 0, 32), (20, 10, 1, 32),
   (20, 10, 2, 32), (20, 10, 3, 32), (20, 10, 4, 32), (20, 10, 5, 32), (20, 10, 6, 32),
   (20, 10, 7, 32), (20, 10, 8, 32), (20, 10, 9, 26), (20, 11, 0, 28), (20, 11, 1, 28),
   (20, 11, 2, 28), (20, 11, 3, 28), (20, 11, 4, 28), (20, 11, 5, 28), (20, 11, 6, 28),
   (20, 11, 7, 28), (20, 11, 8, 28), (20, 11, 9, 28), (20, 11, 10, 24), (20, 12, 0, 25),
   (20, 12, 1, 25), (20, 12, 2, 25), (20, 12, 3, 25), (20, 12, 4, 25), (20, 12, 5, 25),
   (20, 12, 6, 25), (20, 12, 7, 25), (20, 12, 8, 25), (20, 12, 9, 25), (20, 12, 10, 25),
   (20, 12, 11, 20), (20, 13, 0, 21), (20, 13, 1, 21), (20, 13, 2, 21), (20, 13, 3, 21),
   (20, 13, 4, 21), (20, 13, 5, 21), (20, 13, 6, 21), (20, 13, 7, 21), (20, 13, 8, 21),
   (20, 13, 9, 21), (20, 13, 10, 21), (20, 13, 11, 21), (20, 13, 12, 17), (20, 14, 0, 17),
   (20, 14, 1, 17), (20, 14, 2, 17), (20, 14, 3, 17), (20, 14, 4, 17), (20, 14, 5, 17),
   (20, 14, 6, 17), (20, 14, 7, 17), (20, 14, 8, 17), (20, 14, 9, 17), (20, 14, 10, 17),
   (20, 14, 11, 17), (20, 14, 12, 17), (20, 14, 13, 13), (20, 15, 0, 13), (20, 15, 1, 13),
   (20, 15, 2, 13), (20, 15, 3, 13), (20, 15, 4, 13), (20, 15, 5, 13), (20, 15, 6, 13),
   (20, 15, 7, 13), (20, 15, 8, 13), (20, 15, 9, 13), (20, 15, 10, 13), (20, 15, 11, 13),
   (20, 15, 12, 13), (20, 15, 13, 13), (20, 15, 14, 9), (20, 16, 0, 9), (20, 16, 1, 9),
   (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9), (20, 16, 5, 9), (20, 16, 6, 9), (20, 16, 7, 9),
   (20, 16, 8, 9), (20, 16, 9, 9), (20, 16, 10, 9), (20, 16, 11, 9), (20, 16, 12, 9),
   (20, 16, 13, 9), (20, 16, 14, 9), (20, 16, 15, 5), (20, 17, 0, 6), (20, 17, 1, 6),
   (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6), (20, 17, 7, 6),
   (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6), (20, 17, 12, 6),
   (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 4), (20, 17, 16, 1), (20, 18, 0, 2),
   (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2), (20, 18, 6, 2),
   (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 2), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 1), (20, 18, 15, 0)]

theorem tableRppW_20_5_1_pass :
    ∀ e ∈ tableRppW_20_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 11/2`, `M = 128`. -/
def tableRppW_20_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 38), (20, 7, 1, 38), (20, 7, 2, 38),
   (20, 7, 3, 38), (20, 7, 4, 38), (20, 7, 5, 38), (20, 7, 6, 32), (20, 8, 0, 36), (20, 8, 1, 36),
   (20, 8, 2, 36), (20, 8, 3, 36), (20, 8, 4, 36), (20, 8, 5, 36), (20, 8, 6, 36), (20, 8, 7, 30),
   (20, 9, 0, 34), (20, 9, 1, 34), (20, 9, 2, 34), (20, 9, 3, 34), (20, 9, 4, 34), (20, 9, 5, 34),
   (20, 9, 6, 34), (20, 9, 7, 34), (20, 9, 8, 28), (20, 10, 0, 31), (20, 10, 1, 31),
   (20, 10, 2, 31), (20, 10, 3, 31), (20, 10, 4, 31), (20, 10, 5, 31), (20, 10, 6, 31),
   (20, 10, 7, 31), (20, 10, 8, 31), (20, 10, 9, 26), (20, 11, 0, 28), (20, 11, 1, 28),
   (20, 11, 2, 28), (20, 11, 3, 28), (20, 11, 4, 28), (20, 11, 5, 28), (20, 11, 6, 28),
   (20, 11, 7, 28), (20, 11, 8, 28), (20, 11, 9, 28), (20, 11, 10, 23), (20, 12, 0, 25),
   (20, 12, 1, 25), (20, 12, 2, 25), (20, 12, 3, 25), (20, 12, 4, 25), (20, 12, 5, 25),
   (20, 12, 6, 25), (20, 12, 7, 25), (20, 12, 8, 25), (20, 12, 9, 25), (20, 12, 10, 25),
   (20, 12, 11, 20), (20, 13, 0, 21), (20, 13, 1, 21), (20, 13, 2, 21), (20, 13, 3, 21),
   (20, 13, 4, 21), (20, 13, 5, 21), (20, 13, 6, 21), (20, 13, 7, 21), (20, 13, 8, 21),
   (20, 13, 9, 21), (20, 13, 10, 21), (20, 13, 11, 21), (20, 13, 12, 17), (20, 14, 0, 17),
   (20, 14, 1, 17), (20, 14, 2, 17), (20, 14, 3, 17), (20, 14, 4, 17), (20, 14, 5, 17),
   (20, 14, 6, 17), (20, 14, 7, 17), (20, 14, 8, 17), (20, 14, 9, 17), (20, 14, 10, 17),
   (20, 14, 11, 17), (20, 14, 12, 17), (20, 14, 13, 13), (20, 15, 0, 13), (20, 15, 1, 13),
   (20, 15, 2, 13), (20, 15, 3, 13), (20, 15, 4, 13), (20, 15, 5, 13), (20, 15, 6, 13),
   (20, 15, 7, 13), (20, 15, 8, 13), (20, 15, 9, 13), (20, 15, 10, 13), (20, 15, 11, 13),
   (20, 15, 12, 13), (20, 15, 13, 13), (20, 15, 14, 9), (20, 16, 0, 9), (20, 16, 1, 9),
   (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9), (20, 16, 5, 9), (20, 16, 6, 9), (20, 16, 7, 9),
   (20, 16, 8, 9), (20, 16, 9, 9), (20, 16, 10, 9), (20, 16, 11, 9), (20, 16, 12, 9),
   (20, 16, 13, 9), (20, 16, 14, 9), (20, 16, 15, 5), (20, 17, 0, 6), (20, 17, 1, 6),
   (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6), (20, 17, 7, 6),
   (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6), (20, 17, 12, 6),
   (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 4), (20, 17, 16, 1), (20, 18, 0, 2),
   (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2), (20, 18, 6, 2),
   (20, 18, 7, 2), (20, 18, 8, 2), (20, 18, 9, 1), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 0), (20, 18, 15, 0)]

theorem tableRppW_20_11_2_pass :
    ∀ e ∈ tableRppW_20_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 6/1`, `M = 128`. -/
def tableRppW_20_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 38), (20, 7, 1, 38), (20, 7, 2, 38),
   (20, 7, 3, 38), (20, 7, 4, 38), (20, 7, 5, 38), (20, 7, 6, 32), (20, 8, 0, 36), (20, 8, 1, 36),
   (20, 8, 2, 36), (20, 8, 3, 36), (20, 8, 4, 36), (20, 8, 5, 36), (20, 8, 6, 36), (20, 8, 7, 30),
   (20, 9, 0, 34), (20, 9, 1, 34), (20, 9, 2, 34), (20, 9, 3, 34), (20, 9, 4, 34), (20, 9, 5, 34),
   (20, 9, 6, 34), (20, 9, 7, 34), (20, 9, 8, 28), (20, 10, 0, 31), (20, 10, 1, 31),
   (20, 10, 2, 31), (20, 10, 3, 31), (20, 10, 4, 31), (20, 10, 5, 31), (20, 10, 6, 31),
   (20, 10, 7, 31), (20, 10, 8, 31), (20, 10, 9, 26), (20, 11, 0, 28), (20, 11, 1, 28),
   (20, 11, 2, 28), (20, 11, 3, 28), (20, 11, 4, 28), (20, 11, 5, 28), (20, 11, 6, 28),
   (20, 11, 7, 28), (20, 11, 8, 28), (20, 11, 9, 28), (20, 11, 10, 23), (20, 12, 0, 24),
   (20, 12, 1, 24), (20, 12, 2, 24), (20, 12, 3, 24), (20, 12, 4, 24), (20, 12, 5, 24),
   (20, 12, 6, 24), (20, 12, 7, 24), (20, 12, 8, 24), (20, 12, 9, 24), (20, 12, 10, 24),
   (20, 12, 11, 20), (20, 13, 0, 21), (20, 13, 1, 21), (20, 13, 2, 21), (20, 13, 3, 21),
   (20, 13, 4, 21), (20, 13, 5, 21), (20, 13, 6, 21), (20, 13, 7, 21), (20, 13, 8, 21),
   (20, 13, 9, 21), (20, 13, 10, 21), (20, 13, 11, 21), (20, 13, 12, 16), (20, 14, 0, 17),
   (20, 14, 1, 17), (20, 14, 2, 17), (20, 14, 3, 17), (20, 14, 4, 17), (20, 14, 5, 17),
   (20, 14, 6, 17), (20, 14, 7, 17), (20, 14, 8, 17), (20, 14, 9, 17), (20, 14, 10, 17),
   (20, 14, 11, 17), (20, 14, 12, 17), (20, 14, 13, 13), (20, 15, 0, 13), (20, 15, 1, 13),
   (20, 15, 2, 13), (20, 15, 3, 13), (20, 15, 4, 13), (20, 15, 5, 13), (20, 15, 6, 13),
   (20, 15, 7, 13), (20, 15, 8, 13), (20, 15, 9, 13), (20, 15, 10, 13), (20, 15, 11, 13),
   (20, 15, 12, 13), (20, 15, 13, 13), (20, 15, 14, 9), (20, 16, 0, 9), (20, 16, 1, 9),
   (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9), (20, 16, 5, 9), (20, 16, 6, 9), (20, 16, 7, 9),
   (20, 16, 8, 9), (20, 16, 9, 9), (20, 16, 10, 9), (20, 16, 11, 9), (20, 16, 12, 9),
   (20, 16, 13, 9), (20, 16, 14, 9), (20, 16, 15, 5), (20, 17, 0, 6), (20, 17, 1, 6),
   (20, 17, 2, 6), (20, 17, 3, 6), (20, 17, 4, 6), (20, 17, 5, 6), (20, 17, 6, 6), (20, 17, 7, 6),
   (20, 17, 8, 6), (20, 17, 9, 6), (20, 17, 10, 6), (20, 17, 11, 6), (20, 17, 12, 6),
   (20, 17, 13, 6), (20, 17, 14, 6), (20, 17, 15, 4), (20, 17, 16, 1), (20, 18, 0, 2),
   (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2), (20, 18, 6, 2),
   (20, 18, 7, 2), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 0), (20, 18, 15, 0)]

theorem tableRppW_20_6_1_pass :
    ∀ e ∈ tableRppW_20_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 7/1`, `M = 128`. -/
def tableRppW_20_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 38), (20, 7, 1, 38), (20, 7, 2, 38),
   (20, 7, 3, 38), (20, 7, 4, 38), (20, 7, 5, 38), (20, 7, 6, 32), (20, 8, 0, 36), (20, 8, 1, 36),
   (20, 8, 2, 36), (20, 8, 3, 36), (20, 8, 4, 36), (20, 8, 5, 36), (20, 8, 6, 36), (20, 8, 7, 30),
   (20, 9, 0, 34), (20, 9, 1, 34), (20, 9, 2, 34), (20, 9, 3, 34), (20, 9, 4, 34), (20, 9, 5, 34),
   (20, 9, 6, 34), (20, 9, 7, 34), (20, 9, 8, 28), (20, 10, 0, 31), (20, 10, 1, 31),
   (20, 10, 2, 31), (20, 10, 3, 31), (20, 10, 4, 31), (20, 10, 5, 31), (20, 10, 6, 31),
   (20, 10, 7, 31), (20, 10, 8, 31), (20, 10, 9, 26), (20, 11, 0, 27), (20, 11, 1, 27),
   (20, 11, 2, 27), (20, 11, 3, 27), (20, 11, 4, 27), (20, 11, 5, 27), (20, 11, 6, 27),
   (20, 11, 7, 27), (20, 11, 8, 27), (20, 11, 9, 27), (20, 11, 10, 23), (20, 12, 0, 24),
   (20, 12, 1, 24), (20, 12, 2, 24), (20, 12, 3, 24), (20, 12, 4, 24), (20, 12, 5, 24),
   (20, 12, 6, 24), (20, 12, 7, 24), (20, 12, 8, 24), (20, 12, 9, 24), (20, 12, 10, 24),
   (20, 12, 11, 19), (20, 13, 0, 20), (20, 13, 1, 20), (20, 13, 2, 20), (20, 13, 3, 20),
   (20, 13, 4, 20), (20, 13, 5, 20), (20, 13, 6, 20), (20, 13, 7, 20), (20, 13, 8, 20),
   (20, 13, 9, 20), (20, 13, 10, 20), (20, 13, 11, 20), (20, 13, 12, 16), (20, 14, 0, 17),
   (20, 14, 1, 17), (20, 14, 2, 17), (20, 14, 3, 17), (20, 14, 4, 17), (20, 14, 5, 17),
   (20, 14, 6, 17), (20, 14, 7, 17), (20, 14, 8, 17), (20, 14, 9, 17), (20, 14, 10, 17),
   (20, 14, 11, 17), (20, 14, 12, 17), (20, 14, 13, 12), (20, 15, 0, 13), (20, 15, 1, 13),
   (20, 15, 2, 13), (20, 15, 3, 13), (20, 15, 4, 13), (20, 15, 5, 13), (20, 15, 6, 13),
   (20, 15, 7, 13), (20, 15, 8, 13), (20, 15, 9, 13), (20, 15, 10, 13), (20, 15, 11, 13),
   (20, 15, 12, 13), (20, 15, 13, 13), (20, 15, 14, 9), (20, 16, 0, 9), (20, 16, 1, 9),
   (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9), (20, 16, 5, 9), (20, 16, 6, 9), (20, 16, 7, 9),
   (20, 16, 8, 9), (20, 16, 9, 9), (20, 16, 10, 9), (20, 16, 11, 9), (20, 16, 12, 9),
   (20, 16, 13, 9), (20, 16, 14, 9), (20, 16, 15, 5), (20, 17, 0, 5), (20, 17, 1, 5),
   (20, 17, 2, 5), (20, 17, 3, 5), (20, 17, 4, 5), (20, 17, 5, 5), (20, 17, 6, 5), (20, 17, 7, 5),
   (20, 17, 8, 5), (20, 17, 9, 5), (20, 17, 10, 5), (20, 17, 11, 5), (20, 17, 12, 5),
   (20, 17, 13, 5), (20, 17, 14, 5), (20, 17, 15, 4), (20, 17, 16, 1), (20, 18, 0, 2),
   (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 2), (20, 18, 6, 2),
   (20, 18, 7, 1), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 1), (20, 18, 14, 0), (20, 18, 15, 0)]

theorem tableRppW_20_7_1_pass :
    ∀ e ∈ tableRppW_20_7_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((7 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 9/1`, `M = 128`. -/
def tableRppW_20_9_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 38), (20, 7, 1, 38), (20, 7, 2, 38),
   (20, 7, 3, 38), (20, 7, 4, 38), (20, 7, 5, 38), (20, 7, 6, 32), (20, 8, 0, 36), (20, 8, 1, 36),
   (20, 8, 2, 36), (20, 8, 3, 36), (20, 8, 4, 36), (20, 8, 5, 36), (20, 8, 6, 36), (20, 8, 7, 30),
   (20, 9, 0, 34), (20, 9, 1, 34), (20, 9, 2, 34), (20, 9, 3, 34), (20, 9, 4, 34), (20, 9, 5, 34),
   (20, 9, 6, 34), (20, 9, 7, 34), (20, 9, 8, 28), (20, 10, 0, 31), (20, 10, 1, 31),
   (20, 10, 2, 31), (20, 10, 3, 31), (20, 10, 4, 31), (20, 10, 5, 31), (20, 10, 6, 31),
   (20, 10, 7, 31), (20, 10, 8, 31), (20, 10, 9, 26), (20, 11, 0, 27), (20, 11, 1, 27),
   (20, 11, 2, 27), (20, 11, 3, 27), (20, 11, 4, 27), (20, 11, 5, 27), (20, 11, 6, 27),
   (20, 11, 7, 27), (20, 11, 8, 27), (20, 11, 9, 27), (20, 11, 10, 23), (20, 12, 0, 24),
   (20, 12, 1, 24), (20, 12, 2, 24), (20, 12, 3, 24), (20, 12, 4, 24), (20, 12, 5, 24),
   (20, 12, 6, 24), (20, 12, 7, 24), (20, 12, 8, 24), (20, 12, 9, 24), (20, 12, 10, 24),
   (20, 12, 11, 19), (20, 13, 0, 20), (20, 13, 1, 20), (20, 13, 2, 20), (20, 13, 3, 20),
   (20, 13, 4, 20), (20, 13, 5, 20), (20, 13, 6, 20), (20, 13, 7, 20), (20, 13, 8, 20),
   (20, 13, 9, 20), (20, 13, 10, 20), (20, 13, 11, 20), (20, 13, 12, 16), (20, 14, 0, 16),
   (20, 14, 1, 16), (20, 14, 2, 16), (20, 14, 3, 16), (20, 14, 4, 16), (20, 14, 5, 16),
   (20, 14, 6, 16), (20, 14, 7, 16), (20, 14, 8, 16), (20, 14, 9, 16), (20, 14, 10, 16),
   (20, 14, 11, 16), (20, 14, 12, 16), (20, 14, 13, 12), (20, 15, 0, 12), (20, 15, 1, 12),
   (20, 15, 2, 12), (20, 15, 3, 12), (20, 15, 4, 12), (20, 15, 5, 12), (20, 15, 6, 12),
   (20, 15, 7, 12), (20, 15, 8, 12), (20, 15, 9, 12), (20, 15, 10, 12), (20, 15, 11, 12),
   (20, 15, 12, 12), (20, 15, 13, 12), (20, 15, 14, 8), (20, 16, 0, 9), (20, 16, 1, 9),
   (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9), (20, 16, 5, 9), (20, 16, 6, 9), (20, 16, 7, 9),
   (20, 16, 8, 9), (20, 16, 9, 9), (20, 16, 10, 9), (20, 16, 11, 9), (20, 16, 12, 9),
   (20, 16, 13, 9), (20, 16, 14, 9), (20, 16, 15, 4), (20, 17, 0, 5), (20, 17, 1, 5),
   (20, 17, 2, 5), (20, 17, 3, 5), (20, 17, 4, 5), (20, 17, 5, 5), (20, 17, 6, 5), (20, 17, 7, 5),
   (20, 17, 8, 5), (20, 17, 9, 5), (20, 17, 10, 5), (20, 17, 11, 5), (20, 17, 12, 5),
   (20, 17, 13, 5), (20, 17, 14, 5), (20, 17, 15, 4), (20, 17, 16, 1), (20, 18, 0, 2),
   (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 1), (20, 18, 6, 1),
   (20, 18, 7, 1), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 0), (20, 18, 14, 0), (20, 18, 15, 0)]

theorem tableRppW_20_9_1_pass :
    ∀ e ∈ tableRppW_20_9_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((9 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 19/2`, `M = 128`. -/
def tableRppW_20_19_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 38), (20, 7, 1, 38), (20, 7, 2, 38),
   (20, 7, 3, 38), (20, 7, 4, 38), (20, 7, 5, 38), (20, 7, 6, 32), (20, 8, 0, 36), (20, 8, 1, 36),
   (20, 8, 2, 36), (20, 8, 3, 36), (20, 8, 4, 36), (20, 8, 5, 36), (20, 8, 6, 36), (20, 8, 7, 30),
   (20, 9, 0, 34), (20, 9, 1, 34), (20, 9, 2, 34), (20, 9, 3, 34), (20, 9, 4, 34), (20, 9, 5, 34),
   (20, 9, 6, 34), (20, 9, 7, 34), (20, 9, 8, 28), (20, 10, 0, 31), (20, 10, 1, 31),
   (20, 10, 2, 31), (20, 10, 3, 31), (20, 10, 4, 31), (20, 10, 5, 31), (20, 10, 6, 31),
   (20, 10, 7, 31), (20, 10, 8, 31), (20, 10, 9, 26), (20, 11, 0, 27), (20, 11, 1, 27),
   (20, 11, 2, 27), (20, 11, 3, 27), (20, 11, 4, 27), (20, 11, 5, 27), (20, 11, 6, 27),
   (20, 11, 7, 27), (20, 11, 8, 27), (20, 11, 9, 27), (20, 11, 10, 23), (20, 12, 0, 24),
   (20, 12, 1, 24), (20, 12, 2, 24), (20, 12, 3, 24), (20, 12, 4, 24), (20, 12, 5, 24),
   (20, 12, 6, 24), (20, 12, 7, 24), (20, 12, 8, 24), (20, 12, 9, 24), (20, 12, 10, 24),
   (20, 12, 11, 19), (20, 13, 0, 20), (20, 13, 1, 20), (20, 13, 2, 20), (20, 13, 3, 20),
   (20, 13, 4, 20), (20, 13, 5, 20), (20, 13, 6, 20), (20, 13, 7, 20), (20, 13, 8, 20),
   (20, 13, 9, 20), (20, 13, 10, 20), (20, 13, 11, 20), (20, 13, 12, 16), (20, 14, 0, 16),
   (20, 14, 1, 16), (20, 14, 2, 16), (20, 14, 3, 16), (20, 14, 4, 16), (20, 14, 5, 16),
   (20, 14, 6, 16), (20, 14, 7, 16), (20, 14, 8, 16), (20, 14, 9, 16), (20, 14, 10, 16),
   (20, 14, 11, 16), (20, 14, 12, 16), (20, 14, 13, 12), (20, 15, 0, 12), (20, 15, 1, 12),
   (20, 15, 2, 12), (20, 15, 3, 12), (20, 15, 4, 12), (20, 15, 5, 12), (20, 15, 6, 12),
   (20, 15, 7, 12), (20, 15, 8, 12), (20, 15, 9, 12), (20, 15, 10, 12), (20, 15, 11, 12),
   (20, 15, 12, 12), (20, 15, 13, 12), (20, 15, 14, 8), (20, 16, 0, 9), (20, 16, 1, 9),
   (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9), (20, 16, 5, 9), (20, 16, 6, 9), (20, 16, 7, 9),
   (20, 16, 8, 9), (20, 16, 9, 9), (20, 16, 10, 9), (20, 16, 11, 9), (20, 16, 12, 9),
   (20, 16, 13, 9), (20, 16, 14, 9), (20, 16, 15, 4), (20, 17, 0, 5), (20, 17, 1, 5),
   (20, 17, 2, 5), (20, 17, 3, 5), (20, 17, 4, 5), (20, 17, 5, 5), (20, 17, 6, 5), (20, 17, 7, 5),
   (20, 17, 8, 5), (20, 17, 9, 5), (20, 17, 10, 5), (20, 17, 11, 5), (20, 17, 12, 5),
   (20, 17, 13, 5), (20, 17, 14, 5), (20, 17, 15, 4), (20, 17, 16, 1), (20, 18, 0, 2),
   (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 1), (20, 18, 6, 1),
   (20, 18, 7, 1), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 0), (20, 18, 14, 0), (20, 18, 15, 0)]

theorem tableRppW_20_19_2_pass :
    ∀ e ∈ tableRppW_20_19_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((19 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 20`, `W_hi = 10/1`, `M = 128`. -/
def tableRppW_20_10_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 37), (20, 2, 1, 24), (20, 3, 0, 40), (20, 3, 1, 40), (20, 3, 2, 29),
   (20, 4, 0, 41), (20, 4, 1, 41), (20, 4, 2, 41), (20, 4, 3, 32), (20, 5, 0, 41), (20, 5, 1, 41),
   (20, 5, 2, 41), (20, 5, 3, 41), (20, 5, 4, 33), (20, 6, 0, 40), (20, 6, 1, 40), (20, 6, 2, 40),
   (20, 6, 3, 40), (20, 6, 4, 40), (20, 6, 5, 33), (20, 7, 0, 38), (20, 7, 1, 38), (20, 7, 2, 38),
   (20, 7, 3, 38), (20, 7, 4, 38), (20, 7, 5, 38), (20, 7, 6, 32), (20, 8, 0, 36), (20, 8, 1, 36),
   (20, 8, 2, 36), (20, 8, 3, 36), (20, 8, 4, 36), (20, 8, 5, 36), (20, 8, 6, 36), (20, 8, 7, 30),
   (20, 9, 0, 34), (20, 9, 1, 34), (20, 9, 2, 34), (20, 9, 3, 34), (20, 9, 4, 34), (20, 9, 5, 34),
   (20, 9, 6, 34), (20, 9, 7, 34), (20, 9, 8, 28), (20, 10, 0, 31), (20, 10, 1, 31),
   (20, 10, 2, 31), (20, 10, 3, 31), (20, 10, 4, 31), (20, 10, 5, 31), (20, 10, 6, 31),
   (20, 10, 7, 31), (20, 10, 8, 31), (20, 10, 9, 26), (20, 11, 0, 27), (20, 11, 1, 27),
   (20, 11, 2, 27), (20, 11, 3, 27), (20, 11, 4, 27), (20, 11, 5, 27), (20, 11, 6, 27),
   (20, 11, 7, 27), (20, 11, 8, 27), (20, 11, 9, 27), (20, 11, 10, 23), (20, 12, 0, 24),
   (20, 12, 1, 24), (20, 12, 2, 24), (20, 12, 3, 24), (20, 12, 4, 24), (20, 12, 5, 24),
   (20, 12, 6, 24), (20, 12, 7, 24), (20, 12, 8, 24), (20, 12, 9, 24), (20, 12, 10, 24),
   (20, 12, 11, 19), (20, 13, 0, 20), (20, 13, 1, 20), (20, 13, 2, 20), (20, 13, 3, 20),
   (20, 13, 4, 20), (20, 13, 5, 20), (20, 13, 6, 20), (20, 13, 7, 20), (20, 13, 8, 20),
   (20, 13, 9, 20), (20, 13, 10, 20), (20, 13, 11, 20), (20, 13, 12, 16), (20, 14, 0, 16),
   (20, 14, 1, 16), (20, 14, 2, 16), (20, 14, 3, 16), (20, 14, 4, 16), (20, 14, 5, 16),
   (20, 14, 6, 16), (20, 14, 7, 16), (20, 14, 8, 16), (20, 14, 9, 16), (20, 14, 10, 16),
   (20, 14, 11, 16), (20, 14, 12, 16), (20, 14, 13, 12), (20, 15, 0, 12), (20, 15, 1, 12),
   (20, 15, 2, 12), (20, 15, 3, 12), (20, 15, 4, 12), (20, 15, 5, 12), (20, 15, 6, 12),
   (20, 15, 7, 12), (20, 15, 8, 12), (20, 15, 9, 12), (20, 15, 10, 12), (20, 15, 11, 12),
   (20, 15, 12, 12), (20, 15, 13, 12), (20, 15, 14, 8), (20, 16, 0, 9), (20, 16, 1, 9),
   (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9), (20, 16, 5, 9), (20, 16, 6, 9), (20, 16, 7, 9),
   (20, 16, 8, 9), (20, 16, 9, 9), (20, 16, 10, 9), (20, 16, 11, 9), (20, 16, 12, 9),
   (20, 16, 13, 9), (20, 16, 14, 9), (20, 16, 15, 4), (20, 17, 0, 5), (20, 17, 1, 5),
   (20, 17, 2, 5), (20, 17, 3, 5), (20, 17, 4, 5), (20, 17, 5, 5), (20, 17, 6, 5), (20, 17, 7, 5),
   (20, 17, 8, 5), (20, 17, 9, 5), (20, 17, 10, 5), (20, 17, 11, 5), (20, 17, 12, 5),
   (20, 17, 13, 5), (20, 17, 14, 5), (20, 17, 15, 4), (20, 17, 16, 1), (20, 18, 0, 2),
   (20, 18, 1, 2), (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 2), (20, 18, 5, 1), (20, 18, 6, 1),
   (20, 18, 7, 1), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 0), (20, 18, 14, 0), (20, 18, 15, 0)]

theorem tableRppW_20_10_1_pass :
    ∀ e ∈ tableRppW_20_10_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 ((10 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 17..20`, `M = 128`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (17, (5 : ℚ) / 8, tableRppW_17_5_8),
  (17, (3 : ℚ) / 4, tableRppW_17_3_4),
  (17, (7 : ℚ) / 8, tableRppW_17_7_8),
  (17, (1 : ℚ), tableRppW_17_1_1),
  (17, (9 : ℚ) / 8, tableRppW_17_9_8),
  (17, (5 : ℚ) / 4, tableRppW_17_5_4),
  (17, (11 : ℚ) / 8, tableRppW_17_11_8),
  (17, (3 : ℚ) / 2, tableRppW_17_3_2),
  (17, (13 : ℚ) / 8, tableRppW_17_13_8),
  (17, (7 : ℚ) / 4, tableRppW_17_7_4),
  (17, (15 : ℚ) / 8, tableRppW_17_15_8),
  (17, (2 : ℚ), tableRppW_17_2_1),
  (17, (17 : ℚ) / 8, tableRppW_17_17_8),
  (17, (9 : ℚ) / 4, tableRppW_17_9_4),
  (17, (19 : ℚ) / 8, tableRppW_17_19_8),
  (17, (5 : ℚ) / 2, tableRppW_17_5_2),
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
  (17, (29 : ℚ) / 8, tableRppW_17_29_8),
  (17, (59 : ℚ) / 16, tableRppW_17_59_16),
  (17, (15 : ℚ) / 4, tableRppW_17_15_4),
  (17, (61 : ℚ) / 16, tableRppW_17_61_16),
  (17, (31 : ℚ) / 8, tableRppW_17_31_8),
  (17, (63 : ℚ) / 16, tableRppW_17_63_16),
  (17, (4 : ℚ), tableRppW_17_4_1),
  (17, (65 : ℚ) / 16, tableRppW_17_65_16),
  (17, (33 : ℚ) / 8, tableRppW_17_33_8),
  (17, (9 : ℚ) / 2, tableRppW_17_9_2),
  (17, (5 : ℚ), tableRppW_17_5_1),
  (17, (11 : ℚ) / 2, tableRppW_17_11_2),
  (17, (6 : ℚ), tableRppW_17_6_1),
  (17, (7 : ℚ), tableRppW_17_7_1),
  (17, (9 : ℚ), tableRppW_17_9_1),
  (18, (5 : ℚ) / 8, tableRppW_18_5_8),
  (18, (3 : ℚ) / 4, tableRppW_18_3_4),
  (18, (7 : ℚ) / 8, tableRppW_18_7_8),
  (18, (1 : ℚ), tableRppW_18_1_1),
  (18, (9 : ℚ) / 8, tableRppW_18_9_8),
  (18, (5 : ℚ) / 4, tableRppW_18_5_4),
  (18, (11 : ℚ) / 8, tableRppW_18_11_8),
  (18, (3 : ℚ) / 2, tableRppW_18_3_2),
  (18, (13 : ℚ) / 8, tableRppW_18_13_8),
  (18, (7 : ℚ) / 4, tableRppW_18_7_4),
  (18, (15 : ℚ) / 8, tableRppW_18_15_8),
  (18, (2 : ℚ), tableRppW_18_2_1),
  (18, (17 : ℚ) / 8, tableRppW_18_17_8),
  (18, (9 : ℚ) / 4, tableRppW_18_9_4),
  (18, (19 : ℚ) / 8, tableRppW_18_19_8),
  (18, (5 : ℚ) / 2, tableRppW_18_5_2),
  (18, (21 : ℚ) / 8, tableRppW_18_21_8),
  (18, (43 : ℚ) / 16, tableRppW_18_43_16),
  (18, (11 : ℚ) / 4, tableRppW_18_11_4),
  (18, (45 : ℚ) / 16, tableRppW_18_45_16),
  (18, (23 : ℚ) / 8, tableRppW_18_23_8),
  (18, (47 : ℚ) / 16, tableRppW_18_47_16),
  (18, (3 : ℚ), tableRppW_18_3_1),
  (18, (49 : ℚ) / 16, tableRppW_18_49_16),
  (18, (25 : ℚ) / 8, tableRppW_18_25_8),
  (18, (51 : ℚ) / 16, tableRppW_18_51_16),
  (18, (13 : ℚ) / 4, tableRppW_18_13_4),
  (18, (53 : ℚ) / 16, tableRppW_18_53_16),
  (18, (27 : ℚ) / 8, tableRppW_18_27_8),
  (18, (55 : ℚ) / 16, tableRppW_18_55_16),
  (18, (7 : ℚ) / 2, tableRppW_18_7_2),
  (18, (57 : ℚ) / 16, tableRppW_18_57_16),
  (18, (29 : ℚ) / 8, tableRppW_18_29_8),
  (18, (59 : ℚ) / 16, tableRppW_18_59_16),
  (18, (15 : ℚ) / 4, tableRppW_18_15_4),
  (18, (61 : ℚ) / 16, tableRppW_18_61_16),
  (18, (31 : ℚ) / 8, tableRppW_18_31_8),
  (18, (63 : ℚ) / 16, tableRppW_18_63_16),
  (18, (4 : ℚ), tableRppW_18_4_1),
  (18, (65 : ℚ) / 16, tableRppW_18_65_16),
  (18, (33 : ℚ) / 8, tableRppW_18_33_8),
  (18, (9 : ℚ) / 2, tableRppW_18_9_2),
  (18, (5 : ℚ), tableRppW_18_5_1),
  (18, (11 : ℚ) / 2, tableRppW_18_11_2),
  (18, (6 : ℚ), tableRppW_18_6_1),
  (18, (7 : ℚ), tableRppW_18_7_1),
  (18, (9 : ℚ), tableRppW_18_9_1),
  (19, (5 : ℚ) / 8, tableRppW_19_5_8),
  (19, (3 : ℚ) / 4, tableRppW_19_3_4),
  (19, (7 : ℚ) / 8, tableRppW_19_7_8),
  (19, (1 : ℚ), tableRppW_19_1_1),
  (19, (9 : ℚ) / 8, tableRppW_19_9_8),
  (19, (5 : ℚ) / 4, tableRppW_19_5_4),
  (19, (11 : ℚ) / 8, tableRppW_19_11_8),
  (19, (3 : ℚ) / 2, tableRppW_19_3_2),
  (19, (13 : ℚ) / 8, tableRppW_19_13_8),
  (19, (7 : ℚ) / 4, tableRppW_19_7_4),
  (19, (15 : ℚ) / 8, tableRppW_19_15_8),
  (19, (2 : ℚ), tableRppW_19_2_1),
  (19, (17 : ℚ) / 8, tableRppW_19_17_8),
  (19, (9 : ℚ) / 4, tableRppW_19_9_4),
  (19, (19 : ℚ) / 8, tableRppW_19_19_8),
  (19, (5 : ℚ) / 2, tableRppW_19_5_2),
  (19, (21 : ℚ) / 8, tableRppW_19_21_8),
  (19, (43 : ℚ) / 16, tableRppW_19_43_16),
  (19, (11 : ℚ) / 4, tableRppW_19_11_4),
  (19, (45 : ℚ) / 16, tableRppW_19_45_16),
  (19, (23 : ℚ) / 8, tableRppW_19_23_8),
  (19, (47 : ℚ) / 16, tableRppW_19_47_16),
  (19, (3 : ℚ), tableRppW_19_3_1),
  (19, (49 : ℚ) / 16, tableRppW_19_49_16),
  (19, (25 : ℚ) / 8, tableRppW_19_25_8),
  (19, (51 : ℚ) / 16, tableRppW_19_51_16),
  (19, (13 : ℚ) / 4, tableRppW_19_13_4),
  (19, (53 : ℚ) / 16, tableRppW_19_53_16),
  (19, (27 : ℚ) / 8, tableRppW_19_27_8),
  (19, (55 : ℚ) / 16, tableRppW_19_55_16),
  (19, (7 : ℚ) / 2, tableRppW_19_7_2),
  (19, (57 : ℚ) / 16, tableRppW_19_57_16),
  (19, (29 : ℚ) / 8, tableRppW_19_29_8),
  (19, (59 : ℚ) / 16, tableRppW_19_59_16),
  (19, (15 : ℚ) / 4, tableRppW_19_15_4),
  (19, (61 : ℚ) / 16, tableRppW_19_61_16),
  (19, (31 : ℚ) / 8, tableRppW_19_31_8),
  (19, (63 : ℚ) / 16, tableRppW_19_63_16),
  (19, (4 : ℚ), tableRppW_19_4_1),
  (19, (65 : ℚ) / 16, tableRppW_19_65_16),
  (19, (33 : ℚ) / 8, tableRppW_19_33_8),
  (19, (9 : ℚ) / 2, tableRppW_19_9_2),
  (19, (5 : ℚ), tableRppW_19_5_1),
  (19, (11 : ℚ) / 2, tableRppW_19_11_2),
  (19, (6 : ℚ), tableRppW_19_6_1),
  (19, (7 : ℚ), tableRppW_19_7_1),
  (19, (9 : ℚ), tableRppW_19_9_1),
  (19, (19 : ℚ) / 2, tableRppW_19_19_2),
  (20, (5 : ℚ) / 8, tableRppW_20_5_8),
  (20, (3 : ℚ) / 4, tableRppW_20_3_4),
  (20, (7 : ℚ) / 8, tableRppW_20_7_8),
  (20, (1 : ℚ), tableRppW_20_1_1),
  (20, (9 : ℚ) / 8, tableRppW_20_9_8),
  (20, (5 : ℚ) / 4, tableRppW_20_5_4),
  (20, (11 : ℚ) / 8, tableRppW_20_11_8),
  (20, (3 : ℚ) / 2, tableRppW_20_3_2),
  (20, (13 : ℚ) / 8, tableRppW_20_13_8),
  (20, (7 : ℚ) / 4, tableRppW_20_7_4),
  (20, (15 : ℚ) / 8, tableRppW_20_15_8),
  (20, (2 : ℚ), tableRppW_20_2_1),
  (20, (17 : ℚ) / 8, tableRppW_20_17_8),
  (20, (9 : ℚ) / 4, tableRppW_20_9_4),
  (20, (19 : ℚ) / 8, tableRppW_20_19_8),
  (20, (5 : ℚ) / 2, tableRppW_20_5_2),
  (20, (21 : ℚ) / 8, tableRppW_20_21_8),
  (20, (43 : ℚ) / 16, tableRppW_20_43_16),
  (20, (11 : ℚ) / 4, tableRppW_20_11_4),
  (20, (45 : ℚ) / 16, tableRppW_20_45_16),
  (20, (23 : ℚ) / 8, tableRppW_20_23_8),
  (20, (47 : ℚ) / 16, tableRppW_20_47_16),
  (20, (3 : ℚ), tableRppW_20_3_1),
  (20, (49 : ℚ) / 16, tableRppW_20_49_16),
  (20, (25 : ℚ) / 8, tableRppW_20_25_8),
  (20, (51 : ℚ) / 16, tableRppW_20_51_16),
  (20, (13 : ℚ) / 4, tableRppW_20_13_4),
  (20, (53 : ℚ) / 16, tableRppW_20_53_16),
  (20, (27 : ℚ) / 8, tableRppW_20_27_8),
  (20, (55 : ℚ) / 16, tableRppW_20_55_16),
  (20, (7 : ℚ) / 2, tableRppW_20_7_2),
  (20, (57 : ℚ) / 16, tableRppW_20_57_16),
  (20, (29 : ℚ) / 8, tableRppW_20_29_8),
  (20, (59 : ℚ) / 16, tableRppW_20_59_16),
  (20, (15 : ℚ) / 4, tableRppW_20_15_4),
  (20, (61 : ℚ) / 16, tableRppW_20_61_16),
  (20, (31 : ℚ) / 8, tableRppW_20_31_8),
  (20, (63 : ℚ) / 16, tableRppW_20_63_16),
  (20, (4 : ℚ), tableRppW_20_4_1),
  (20, (65 : ℚ) / 16, tableRppW_20_65_16),
  (20, (33 : ℚ) / 8, tableRppW_20_33_8),
  (20, (9 : ℚ) / 2, tableRppW_20_9_2),
  (20, (5 : ℚ), tableRppW_20_5_1),
  (20, (11 : ℚ) / 2, tableRppW_20_11_2),
  (20, (6 : ℚ), tableRppW_20_6_1),
  (20, (7 : ℚ), tableRppW_20_7_1),
  (20, (9 : ℚ), tableRppW_20_9_1),
  (20, (19 : ℚ) / 2, tableRppW_20_19_2),
  (20, (10 : ℚ), tableRppW_20_10_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKW`. -/
theorem rppAllOKW_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 entry.2.1 := by
  intro entry hentry e he
  unfold rppWSliceTables at hentry
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_43_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_45_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_47_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_49_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_25_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_51_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_53_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_27_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_55_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_57_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_29_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_59_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_61_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_31_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_63_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_65_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_33_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_7_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_17_9_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_43_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_45_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_47_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_49_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_25_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_51_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_53_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_27_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_55_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_57_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_29_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_59_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_61_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_31_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_63_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_65_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_33_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_7_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_18_9_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_43_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_45_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_47_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_49_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_25_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_51_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_53_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_27_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_55_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_57_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_29_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_59_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_61_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_31_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_63_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_65_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_33_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_7_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_9_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_19_19_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_43_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_45_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_47_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_49_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_25_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_51_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_53_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_27_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_55_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_57_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_29_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_59_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_61_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_31_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_63_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_65_16_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_33_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_7_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_9_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_19_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_20_10_1_pass e he
  cases hentry

/-- Lookup maximal shift `a` for `(n, j, s, W_hi)` in `rppWSliceTables`. -/
def lookupRppWShift (n j s : ℕ) (W_hi : ℚ) : Option ℕ :=
  match rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with
  | none => none
  | some entry =>
    match entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => none
    | some e => some e.2.2.2

/-- Soundness of `lookupRppWShift`: any `some a` yields `RppAllOKW 2 n j s a 128 W_hi`. -/
theorem rppAllOKW_of_lookup {n j s a : ℕ} {W_hi : ℚ}
    (h : lookupRppWShift n j s W_hi = some a) :
    RppAllOKW 2 n j s a 128 W_hi := by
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
      have hok := rppAllOKW_table_sound entry hentry_mem e he_mem
      rw [← hentry_pred.2, ← he_pred.1.1, ← he_pred.1.2, ← he_pred.2, ← h]
      exact hok

/-- Specialization of `rppAllOKW_of_lookup` at `s = 0`. -/
theorem rppAllOKW_s0_of_lookup {n j a : ℕ} {W_hi : ℚ}
    (h : lookupRppWShift n j 0 W_hi = some a) :
    RppAllOKW 2 n j 0 a 128 W_hi :=
  rppAllOKW_of_lookup h

end LonelyRunner.BudgetTablesW
