module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 6..14`, `Q = 128`, `ρmin = 2`, `M = 512`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 128 2 n j s a 512 W_hi` shifts across `n = 6..14` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQ` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesWLow1

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 6`) -/

def certRowsW_6_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 72)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_6_3_1_c0_pass :
    ∀ e ∈ certRowsW_6_3_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_6_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_6_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 2, 0, 164), (6, 2, 1, 68)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_6_3_1_c1_pass :
    ∀ e ∈ certRowsW_6_3_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_6_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_6_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 3, 0, 121), (6, 3, 1, 100), (6, 3, 2, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_6_3_1_c2_pass :
    ∀ e ∈ certRowsW_6_3_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_6_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_6_3_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 4, 0, 47), (6, 4, 1, 38), (6, 4, 2, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_6_3_1_c3_pass :
    ∀ e ∈ certRowsW_6_3_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_6_3_1_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certTableW_6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((3 : ℚ), certRowsW_6_3_1_c0),
  ((3 : ℚ), certRowsW_6_3_1_c1),
  ((3 : ℚ), certRowsW_6_3_1_c2),
  ((3 : ℚ), certRowsW_6_3_1_c3)
]

theorem certTableW_6_pass :
    ∀ p ∈ certTableW_6, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact certRowsW_6_3_1_c0_pass e he
  · exact certRowsW_6_3_1_c1_pass e he
  · exact certRowsW_6_3_1_c2_pass e he
  · exact certRowsW_6_3_1_c3_pass e he

/-! ## Per-Slice Tables (`n = 6`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 6`, `W_hi = 3/1`, `M = 512`. -/
def tableRppW_6_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 72), (6, 2, 0, 164), (6, 2, 1, 68), (6, 3, 0, 121), (6, 3, 1, 100), (6, 3, 2, 36),
   (6, 4, 0, 47), (6, 4, 1, 38), (6, 4, 2, 23)]

theorem tableRppW_6_3_1_pass :
    ∀ e ∈ tableRppW_6_3_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 7`) -/

def certRowsW_7_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_7_7_2_c0_pass :
    ∀ e ∈ certRowsW_7_7_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_7_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 2, 0, 200), (7, 2, 1, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_7_7_2_c1_pass :
    ∀ e ∈ certRowsW_7_7_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_7_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 3, 0, 162), (7, 3, 1, 162), (7, 3, 2, 72)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_7_7_2_c2_pass :
    ∀ e ∈ certRowsW_7_7_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_7_7_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 4, 0, 116), (7, 4, 1, 116), (7, 4, 2, 93), (7, 4, 3, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_7_7_2_c3_pass :
    ∀ e ∈ certRowsW_7_7_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_2_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_7_7_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 5, 0, 46), (7, 5, 1, 40), (7, 5, 2, 32), (7, 5, 3, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_7_7_2_c4_pass :
    ∀ e ∈ certRowsW_7_7_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_2_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certTableW_7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((7 : ℚ) / 2, certRowsW_7_7_2_c0),
  ((7 : ℚ) / 2, certRowsW_7_7_2_c1),
  ((7 : ℚ) / 2, certRowsW_7_7_2_c2),
  ((7 : ℚ) / 2, certRowsW_7_7_2_c3),
  ((7 : ℚ) / 2, certRowsW_7_7_2_c4)
]

theorem certTableW_7_pass :
    ∀ p ∈ certTableW_7, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_7_7_2_c0_pass e he
  · exact certRowsW_7_7_2_c1_pass e he
  · exact certRowsW_7_7_2_c2_pass e he
  · exact certRowsW_7_7_2_c3_pass e he
  · exact certRowsW_7_7_2_c4_pass e he

/-! ## Per-Slice Tables (`n = 7`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 7`, `W_hi = 7/2`, `M = 512`. -/
def tableRppW_7_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 87), (7, 2, 0, 200), (7, 2, 1, 97), (7, 3, 0, 162), (7, 3, 1, 162), (7, 3, 2, 72),
   (7, 4, 0, 116), (7, 4, 1, 116), (7, 4, 2, 93), (7, 4, 3, 34), (7, 5, 0, 46), (7, 5, 1, 40),
   (7, 5, 2, 32), (7, 5, 3, 17)]

theorem tableRppW_7_7_2_pass :
    ∀ e ∈ tableRppW_7_7_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 8`) -/

def certRowsW_8_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_8_4_1_c0_pass :
    ∀ e ∈ certRowsW_8_4_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_8_4_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 2, 0, 236), (8, 2, 1, 125)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_8_4_1_c1_pass :
    ∀ e ∈ certRowsW_8_4_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c1 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_8_4_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 3, 0, 203), (8, 3, 1, 203), (8, 3, 2, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_8_4_1_c2_pass :
    ∀ e ∈ certRowsW_8_4_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c2 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_8_4_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 4, 0, 160), (8, 4, 1, 160), (8, 4, 2, 160), (8, 4, 3, 75)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_8_4_1_c3_pass :
    ∀ e ∈ certRowsW_8_4_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c3 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_8_4_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 5, 0, 112), (8, 5, 1, 112), (8, 5, 2, 112), (8, 5, 3, 89), (8, 5, 4, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_8_4_1_c4_pass :
    ∀ e ∈ certRowsW_8_4_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c4 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_8_4_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 6, 0, 45), (8, 6, 1, 41), (8, 6, 2, 35), (8, 6, 3, 26), (8, 6, 4, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_8_4_1_c5_pass :
    ∀ e ∈ certRowsW_8_4_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c5 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certTableW_8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((4 : ℚ), certRowsW_8_4_1_c0),
  ((4 : ℚ), certRowsW_8_4_1_c1),
  ((4 : ℚ), certRowsW_8_4_1_c2),
  ((4 : ℚ), certRowsW_8_4_1_c3),
  ((4 : ℚ), certRowsW_8_4_1_c4),
  ((4 : ℚ), certRowsW_8_4_1_c5)
]

theorem certTableW_8_pass :
    ∀ p ∈ certTableW_8, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_8_4_1_c0_pass e he
  · exact certRowsW_8_4_1_c1_pass e he
  · exact certRowsW_8_4_1_c2_pass e he
  · exact certRowsW_8_4_1_c3_pass e he
  · exact certRowsW_8_4_1_c4_pass e he
  · exact certRowsW_8_4_1_c5_pass e he

/-! ## Per-Slice Tables (`n = 8`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 8`, `W_hi = 4/1`, `M = 512`. -/
def tableRppW_8_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 102), (8, 2, 0, 236), (8, 2, 1, 125), (8, 3, 0, 203), (8, 3, 1, 203), (8, 3, 2, 108),
   (8, 4, 0, 160), (8, 4, 1, 160), (8, 4, 2, 160), (8, 4, 3, 75), (8, 5, 0, 112), (8, 5, 1, 112),
   (8, 5, 2, 112), (8, 5, 3, 89), (8, 5, 4, 32), (8, 6, 0, 45), (8, 6, 1, 41), (8, 6, 2, 35),
   (8, 6, 3, 26), (8, 6, 4, 12)]

theorem tableRppW_8_4_1_pass :
    ∀ e ∈ tableRppW_8_4_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((4 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 9`) -/

def certRowsW_9_19_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 2, 0, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_19_16_c0_pass :
    ∀ e ∈ certRowsW_9_19_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_19_16_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((19 : ℚ) / 16) by norm_num] at h

def certRowsW_9_19_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 3, 0, 261), (9, 3, 1, 261), (9, 3, 2, 149)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_19_16_c1_pass :
    ∀ e ∈ certRowsW_9_19_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_19_16_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((19 : ℚ) / 16) by norm_num] at h

def certRowsW_9_19_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 4, 0, 228), (9, 4, 1, 228), (9, 4, 2, 228), (9, 4, 3, 133)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_19_16_c2_pass :
    ∀ e ∈ certRowsW_9_19_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_19_16_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((19 : ℚ) / 16) by norm_num] at h

def certRowsW_9_19_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 5, 0, 184), (9, 5, 1, 184), (9, 5, 2, 184), (9, 5, 3, 184), (9, 5, 4, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_19_16_c3_pass :
    ∀ e ∈ certRowsW_9_19_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_19_16_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((19 : ℚ) / 16) by norm_num] at h

def certRowsW_9_19_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 6, 0, 133), (9, 6, 1, 133), (9, 6, 2, 133), (9, 6, 3, 133), (9, 6, 4, 107), (9, 6, 5, 56)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_19_16_c4_pass :
    ∀ e ∈ certRowsW_9_19_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_19_16_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((19 : ℚ) / 16) by norm_num] at h

def certRowsW_9_19_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 1, 49), (9, 7, 2, 49), (9, 7, 3, 49), (9, 7, 4, 42), (9, 7, 5, 30), (9, 7, 6, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_19_16_c5_pass :
    ∀ e ∈ certRowsW_9_19_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_19_16_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((19 : ℚ) / 16) by norm_num] at h

def certRowsW_9_59_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 6, 0, 110), (9, 6, 1, 110), (9, 6, 2, 110), (9, 6, 3, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_59_16_c0_pass :
    ∀ e ∈ certRowsW_9_59_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_59_16_c0 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_9_59_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 1, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_59_16_c1_pass :
    ∀ e ∈ certRowsW_9_59_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((59 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_59_16_c1 (by decide +kernel)
  rwa [show (((59 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((59 : ℚ) / 16) by norm_num] at h

def certRowsW_9_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_9_2_c0_pass :
    ∀ e ∈ certRowsW_9_9_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 2, 0, 270), (9, 2, 1, 151)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_9_2_c1_pass :
    ∀ e ∈ certRowsW_9_9_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 3, 0, 243), (9, 3, 1, 243), (9, 3, 2, 142)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_9_2_c2_pass :
    ∀ e ∈ certRowsW_9_9_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 4, 0, 205), (9, 4, 1, 205), (9, 4, 2, 205), (9, 4, 3, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_9_2_c3_pass :
    ∀ e ∈ certRowsW_9_9_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 5, 0, 158), (9, 5, 1, 158), (9, 5, 2, 158), (9, 5, 3, 158), (9, 5, 4, 77)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_9_2_c4_pass :
    ∀ e ∈ certRowsW_9_9_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 6, 0, 109), (9, 6, 1, 109), (9, 6, 2, 109), (9, 6, 3, 109), (9, 6, 4, 85), (9, 6, 5, 30)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_9_2_c5_pass :
    ∀ e ∈ certRowsW_9_9_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 0, 43), (9, 7, 1, 40), (9, 7, 2, 36), (9, 7, 3, 31), (9, 7, 4, 22), (9, 7, 5, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_9_9_2_c6_pass :
    ∀ e ∈ certRowsW_9_9_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certTableW_9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((19 : ℚ) / 16, certRowsW_9_19_16_c0),
  ((19 : ℚ) / 16, certRowsW_9_19_16_c1),
  ((19 : ℚ) / 16, certRowsW_9_19_16_c2),
  ((19 : ℚ) / 16, certRowsW_9_19_16_c3),
  ((19 : ℚ) / 16, certRowsW_9_19_16_c4),
  ((19 : ℚ) / 16, certRowsW_9_19_16_c5),
  ((59 : ℚ) / 16, certRowsW_9_59_16_c0),
  ((59 : ℚ) / 16, certRowsW_9_59_16_c1),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c1),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c2),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c3),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c4),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c5),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c6)
]

theorem certTableW_9_pass :
    ∀ p ∈ certTableW_9, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_9_19_16_c0_pass e he
  · exact certRowsW_9_19_16_c1_pass e he
  · exact certRowsW_9_19_16_c2_pass e he
  · exact certRowsW_9_19_16_c3_pass e he
  · exact certRowsW_9_19_16_c4_pass e he
  · exact certRowsW_9_19_16_c5_pass e he
  · exact certRowsW_9_59_16_c0_pass e he
  · exact certRowsW_9_59_16_c1_pass e he
  · exact certRowsW_9_9_2_c0_pass e he
  · exact certRowsW_9_9_2_c1_pass e he
  · exact certRowsW_9_9_2_c2_pass e he
  · exact certRowsW_9_9_2_c3_pass e he
  · exact certRowsW_9_9_2_c4_pass e he
  · exact certRowsW_9_9_2_c5_pass e he
  · exact certRowsW_9_9_2_c6_pass e he

/-! ## Per-Slice Tables (`n = 9`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 9`, `W_hi = 19/16`, `M = 512`. -/
def tableRppW_9_19_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 116), (9, 2, 0, 277), (9, 2, 1, 151), (9, 3, 0, 261), (9, 3, 1, 261), (9, 3, 2, 149),
   (9, 4, 0, 228), (9, 4, 1, 228), (9, 4, 2, 228), (9, 4, 3, 133), (9, 5, 0, 184), (9, 5, 1, 184),
   (9, 5, 2, 184), (9, 5, 3, 184), (9, 5, 4, 100), (9, 6, 0, 133), (9, 6, 1, 133), (9, 6, 2, 133),
   (9, 6, 3, 133), (9, 6, 4, 107), (9, 6, 5, 56), (9, 7, 0, 43), (9, 7, 1, 49), (9, 7, 2, 49),
   (9, 7, 3, 49), (9, 7, 4, 42), (9, 7, 5, 30), (9, 7, 6, 5)]

theorem tableRppW_9_19_16_pass :
    ∀ e ∈ tableRppW_9_19_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 9`, `W_hi = 59/16`, `M = 512`. -/
def tableRppW_9_59_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 116), (9, 2, 0, 270), (9, 2, 1, 151), (9, 3, 0, 243), (9, 3, 1, 243), (9, 3, 2, 142),
   (9, 4, 0, 205), (9, 4, 1, 205), (9, 4, 2, 205), (9, 4, 3, 115), (9, 5, 0, 158), (9, 5, 1, 158),
   (9, 5, 2, 158), (9, 5, 3, 158), (9, 5, 4, 77), (9, 6, 0, 110), (9, 6, 1, 110), (9, 6, 2, 110),
   (9, 6, 3, 110), (9, 6, 4, 85), (9, 6, 5, 30), (9, 7, 0, 43), (9, 7, 1, 41), (9, 7, 2, 36),
   (9, 7, 3, 31), (9, 7, 4, 22), (9, 7, 5, 8)]

theorem tableRppW_9_59_16_pass :
    ∀ e ∈ tableRppW_9_59_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((59 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 9`, `W_hi = 9/2`, `M = 512`. -/
def tableRppW_9_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 116), (9, 2, 0, 270), (9, 2, 1, 151), (9, 3, 0, 243), (9, 3, 1, 243), (9, 3, 2, 142),
   (9, 4, 0, 205), (9, 4, 1, 205), (9, 4, 2, 205), (9, 4, 3, 115), (9, 5, 0, 158), (9, 5, 1, 158),
   (9, 5, 2, 158), (9, 5, 3, 158), (9, 5, 4, 77), (9, 6, 0, 109), (9, 6, 1, 109), (9, 6, 2, 109),
   (9, 6, 3, 109), (9, 6, 4, 85), (9, 6, 5, 30), (9, 7, 0, 43), (9, 7, 1, 40), (9, 7, 2, 36),
   (9, 7, 3, 31), (9, 7, 4, 22), (9, 7, 5, 8)]

theorem tableRppW_9_9_2_pass :
    ∀ e ∈ tableRppW_9_9_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 10`) -/

def certRowsW_10_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 2, 0, 318)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_7_8_c0_pass :
    ∀ e ∈ certRowsW_10_7_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 3, 0, 311), (10, 3, 1, 311), (10, 3, 2, 190)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_7_8_c1_pass :
    ∀ e ∈ certRowsW_10_7_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 4, 0, 284), (10, 4, 1, 284), (10, 4, 2, 284), (10, 4, 3, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_7_8_c2_pass :
    ∀ e ∈ certRowsW_10_7_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 5, 0, 244), (10, 5, 1, 244), (10, 5, 2, 244), (10, 5, 3, 244), (10, 5, 4, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_7_8_c3_pass :
    ∀ e ∈ certRowsW_10_7_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 6, 0, 195), (10, 6, 1, 195), (10, 6, 2, 195), (10, 6, 3, 195), (10, 6, 4, 195),
   (10, 6, 5, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_7_8_c4_pass :
    ∀ e ∈ certRowsW_10_7_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 140), (10, 7, 1, 140), (10, 7, 2, 140), (10, 7, 3, 140), (10, 7, 4, 140),
   (10, 7, 5, 116), (10, 7, 6, 67)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_7_8_c5_pass :
    ∀ e ∈ certRowsW_10_7_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 8, 5, 47), (10, 8, 6, 36), (10, 8, 7, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_7_8_c6_pass :
    ∀ e ∈ certRowsW_10_7_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 2, 0, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_4_c0_pass :
    ∀ e ∈ certRowsW_10_5_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_10_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 3, 0, 302), (10, 3, 1, 302), (10, 3, 2, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_4_c1_pass :
    ∀ e ∈ certRowsW_10_5_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_10_5_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 4, 0, 275), (10, 4, 1, 275), (10, 4, 2, 275), (10, 4, 3, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_4_c2_pass :
    ∀ e ∈ certRowsW_10_5_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_4_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_10_5_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 5, 0, 235), (10, 5, 1, 235), (10, 5, 2, 235), (10, 5, 3, 235), (10, 5, 4, 147)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_4_c3_pass :
    ∀ e ∈ certRowsW_10_5_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_4_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_10_5_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 6, 0, 186), (10, 6, 1, 186), (10, 6, 2, 186), (10, 6, 3, 186), (10, 6, 4, 186),
   (10, 6, 5, 107)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_4_c4_pass :
    ∀ e ∈ certRowsW_10_5_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_4_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_10_5_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 132), (10, 7, 1, 132), (10, 7, 2, 132), (10, 7, 3, 132), (10, 7, 4, 132),
   (10, 7, 5, 107), (10, 7, 6, 58)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_4_c5_pass :
    ∀ e ∈ certRowsW_10_5_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_4_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_10_5_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 8, 1, 47), (10, 8, 2, 47), (10, 8, 3, 47), (10, 8, 4, 47), (10, 8, 5, 40), (10, 8, 6, 28),
   (10, 8, 7, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_4_c6_pass :
    ∀ e ∈ certRowsW_10_5_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_4_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_10_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 3, 0, 284), (10, 3, 1, 284)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_2_c0_pass :
    ∀ e ∈ certRowsW_10_5_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_10_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 4, 0, 254), (10, 4, 1, 254), (10, 4, 2, 254), (10, 4, 3, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_2_c1_pass :
    ∀ e ∈ certRowsW_10_5_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_10_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 5, 0, 215), (10, 5, 1, 215), (10, 5, 2, 215), (10, 5, 3, 215), (10, 5, 4, 126)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_2_c2_pass :
    ∀ e ∈ certRowsW_10_5_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_10_5_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 6, 0, 168), (10, 6, 1, 168), (10, 6, 2, 168), (10, 6, 3, 168), (10, 6, 4, 168),
   (10, 6, 5, 87)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_2_c3_pass :
    ∀ e ∈ certRowsW_10_5_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_2_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_10_5_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 116), (10, 7, 1, 116), (10, 7, 2, 116), (10, 7, 3, 116), (10, 7, 4, 116),
   (10, 7, 5, 91), (10, 7, 6, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_2_c4_pass :
    ∀ e ∈ certRowsW_10_5_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_2_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_10_5_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 8, 1, 46), (10, 8, 2, 43), (10, 8, 3, 39), (10, 8, 4, 34), (10, 8, 5, 26), (10, 8, 6, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_2_c5_pass :
    ∀ e ∈ certRowsW_10_5_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_2_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_10_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 129)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_1_c0_pass :
    ∀ e ∈ certRowsW_10_5_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 2, 0, 304), (10, 2, 1, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_1_c1_pass :
    ∀ e ∈ certRowsW_10_5_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 3, 0, 283), (10, 3, 1, 283), (10, 3, 2, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_1_c2_pass :
    ∀ e ∈ certRowsW_10_5_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 4, 0, 249), (10, 4, 1, 249), (10, 4, 2, 249), (10, 4, 3, 155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_1_c3_pass :
    ∀ e ∈ certRowsW_10_5_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 5, 0, 206), (10, 5, 1, 206), (10, 5, 2, 206), (10, 5, 3, 206), (10, 5, 4, 121)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_1_c4_pass :
    ∀ e ∈ certRowsW_10_5_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 6, 0, 157), (10, 6, 1, 157), (10, 6, 2, 157), (10, 6, 3, 157), (10, 6, 4, 157),
   (10, 6, 5, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_1_c5_pass :
    ∀ e ∈ certRowsW_10_5_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 106), (10, 7, 1, 106), (10, 7, 2, 106), (10, 7, 3, 106), (10, 7, 4, 106),
   (10, 7, 5, 82), (10, 7, 6, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_1_c6_pass :
    ∀ e ∈ certRowsW_10_5_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 8, 0, 42), (10, 8, 1, 40), (10, 8, 2, 37), (10, 8, 3, 33), (10, 8, 4, 27), (10, 8, 5, 19),
   (10, 8, 6, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_10_5_1_c7_pass :
    ∀ e ∈ certRowsW_10_5_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certTableW_10 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((7 : ℚ) / 8, certRowsW_10_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_10_7_8_c1),
  ((7 : ℚ) / 8, certRowsW_10_7_8_c2),
  ((7 : ℚ) / 8, certRowsW_10_7_8_c3),
  ((7 : ℚ) / 8, certRowsW_10_7_8_c4),
  ((7 : ℚ) / 8, certRowsW_10_7_8_c5),
  ((7 : ℚ) / 8, certRowsW_10_7_8_c6),
  ((5 : ℚ) / 4, certRowsW_10_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_10_5_4_c1),
  ((5 : ℚ) / 4, certRowsW_10_5_4_c2),
  ((5 : ℚ) / 4, certRowsW_10_5_4_c3),
  ((5 : ℚ) / 4, certRowsW_10_5_4_c4),
  ((5 : ℚ) / 4, certRowsW_10_5_4_c5),
  ((5 : ℚ) / 4, certRowsW_10_5_4_c6),
  ((5 : ℚ) / 2, certRowsW_10_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_10_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_10_5_2_c2),
  ((5 : ℚ) / 2, certRowsW_10_5_2_c3),
  ((5 : ℚ) / 2, certRowsW_10_5_2_c4),
  ((5 : ℚ) / 2, certRowsW_10_5_2_c5),
  ((5 : ℚ), certRowsW_10_5_1_c0),
  ((5 : ℚ), certRowsW_10_5_1_c1),
  ((5 : ℚ), certRowsW_10_5_1_c2),
  ((5 : ℚ), certRowsW_10_5_1_c3),
  ((5 : ℚ), certRowsW_10_5_1_c4),
  ((5 : ℚ), certRowsW_10_5_1_c5),
  ((5 : ℚ), certRowsW_10_5_1_c6),
  ((5 : ℚ), certRowsW_10_5_1_c7)
]

theorem certTableW_10_pass :
    ∀ p ∈ certTableW_10, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_10_7_8_c0_pass e he
  · exact certRowsW_10_7_8_c1_pass e he
  · exact certRowsW_10_7_8_c2_pass e he
  · exact certRowsW_10_7_8_c3_pass e he
  · exact certRowsW_10_7_8_c4_pass e he
  · exact certRowsW_10_7_8_c5_pass e he
  · exact certRowsW_10_7_8_c6_pass e he
  · exact certRowsW_10_5_4_c0_pass e he
  · exact certRowsW_10_5_4_c1_pass e he
  · exact certRowsW_10_5_4_c2_pass e he
  · exact certRowsW_10_5_4_c3_pass e he
  · exact certRowsW_10_5_4_c4_pass e he
  · exact certRowsW_10_5_4_c5_pass e he
  · exact certRowsW_10_5_4_c6_pass e he
  · exact certRowsW_10_5_2_c0_pass e he
  · exact certRowsW_10_5_2_c1_pass e he
  · exact certRowsW_10_5_2_c2_pass e he
  · exact certRowsW_10_5_2_c3_pass e he
  · exact certRowsW_10_5_2_c4_pass e he
  · exact certRowsW_10_5_2_c5_pass e he
  · exact certRowsW_10_5_1_c0_pass e he
  · exact certRowsW_10_5_1_c1_pass e he
  · exact certRowsW_10_5_1_c2_pass e he
  · exact certRowsW_10_5_1_c3_pass e he
  · exact certRowsW_10_5_1_c4_pass e he
  · exact certRowsW_10_5_1_c5_pass e he
  · exact certRowsW_10_5_1_c6_pass e he
  · exact certRowsW_10_5_1_c7_pass e he

/-! ## Per-Slice Tables (`n = 10`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 10`, `W_hi = 7/8`, `M = 512`. -/
def tableRppW_10_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 129), (10, 2, 0, 318), (10, 2, 1, 176), (10, 3, 0, 311), (10, 3, 1, 311),
   (10, 3, 2, 190), (10, 4, 0, 284), (10, 4, 1, 284), (10, 4, 2, 284), (10, 4, 3, 183),
   (10, 5, 0, 244), (10, 5, 1, 244), (10, 5, 2, 244), (10, 5, 3, 244), (10, 5, 4, 156),
   (10, 6, 0, 195), (10, 6, 1, 195), (10, 6, 2, 195), (10, 6, 3, 195), (10, 6, 4, 195),
   (10, 6, 5, 116), (10, 7, 0, 140), (10, 7, 1, 140), (10, 7, 2, 140), (10, 7, 3, 140),
   (10, 7, 4, 140), (10, 7, 5, 116), (10, 7, 6, 67), (10, 8, 0, 42), (10, 8, 1, 47),
   (10, 8, 2, 47), (10, 8, 3, 47), (10, 8, 4, 47), (10, 8, 5, 47), (10, 8, 6, 36), (10, 8, 7, 12)]

theorem tableRppW_10_7_8_pass :
    ∀ e ∈ tableRppW_10_7_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 10`, `W_hi = 5/4`, `M = 512`. -/
def tableRppW_10_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 129), (10, 2, 0, 310), (10, 2, 1, 176), (10, 3, 0, 302), (10, 3, 1, 302),
   (10, 3, 2, 182), (10, 4, 0, 275), (10, 4, 1, 275), (10, 4, 2, 275), (10, 4, 3, 174),
   (10, 5, 0, 235), (10, 5, 1, 235), (10, 5, 2, 235), (10, 5, 3, 235), (10, 5, 4, 147),
   (10, 6, 0, 186), (10, 6, 1, 186), (10, 6, 2, 186), (10, 6, 3, 186), (10, 6, 4, 186),
   (10, 6, 5, 107), (10, 7, 0, 132), (10, 7, 1, 132), (10, 7, 2, 132), (10, 7, 3, 132),
   (10, 7, 4, 132), (10, 7, 5, 107), (10, 7, 6, 58), (10, 8, 0, 42), (10, 8, 1, 47),
   (10, 8, 2, 47), (10, 8, 3, 47), (10, 8, 4, 47), (10, 8, 5, 40), (10, 8, 6, 28), (10, 8, 7, 4)]

theorem tableRppW_10_5_4_pass :
    ∀ e ∈ tableRppW_10_5_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 10`, `W_hi = 5/2`, `M = 512`. -/
def tableRppW_10_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 129), (10, 2, 0, 304), (10, 2, 1, 176), (10, 3, 0, 284), (10, 3, 1, 284),
   (10, 3, 2, 176), (10, 4, 0, 254), (10, 4, 1, 254), (10, 4, 2, 254), (10, 4, 3, 156),
   (10, 5, 0, 215), (10, 5, 1, 215), (10, 5, 2, 215), (10, 5, 3, 215), (10, 5, 4, 126),
   (10, 6, 0, 168), (10, 6, 1, 168), (10, 6, 2, 168), (10, 6, 3, 168), (10, 6, 4, 168),
   (10, 6, 5, 87), (10, 7, 0, 116), (10, 7, 1, 116), (10, 7, 2, 116), (10, 7, 3, 116),
   (10, 7, 4, 116), (10, 7, 5, 91), (10, 7, 6, 40), (10, 8, 0, 42), (10, 8, 1, 46), (10, 8, 2, 43),
   (10, 8, 3, 39), (10, 8, 4, 34), (10, 8, 5, 26), (10, 8, 6, 14)]

theorem tableRppW_10_5_2_pass :
    ∀ e ∈ tableRppW_10_5_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 10`, `W_hi = 5/1`, `M = 512`. -/
def tableRppW_10_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 129), (10, 2, 0, 304), (10, 2, 1, 176), (10, 3, 0, 283), (10, 3, 1, 283),
   (10, 3, 2, 176), (10, 4, 0, 249), (10, 4, 1, 249), (10, 4, 2, 249), (10, 4, 3, 155),
   (10, 5, 0, 206), (10, 5, 1, 206), (10, 5, 2, 206), (10, 5, 3, 206), (10, 5, 4, 121),
   (10, 6, 0, 157), (10, 6, 1, 157), (10, 6, 2, 157), (10, 6, 3, 157), (10, 6, 4, 157),
   (10, 6, 5, 78), (10, 7, 0, 106), (10, 7, 1, 106), (10, 7, 2, 106), (10, 7, 3, 106),
   (10, 7, 4, 106), (10, 7, 5, 82), (10, 7, 6, 29), (10, 8, 0, 42), (10, 8, 1, 40), (10, 8, 2, 37),
   (10, 8, 3, 33), (10, 8, 4, 27), (10, 8, 5, 19), (10, 8, 6, 5)]

theorem tableRppW_10_5_1_pass :
    ∀ e ∈ tableRppW_10_5_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 11`) -/

def certRowsW_11_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_1_1_c0_pass :
    ∀ e ∈ certRowsW_11_1_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 348), (11, 3, 1, 348), (11, 3, 2, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_1_1_c1_pass :
    ∀ e ∈ certRowsW_11_1_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_1_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 328), (11, 4, 1, 328), (11, 4, 2, 328), (11, 4, 3, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_1_1_c2_pass :
    ∀ e ∈ certRowsW_11_1_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_1_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 293), (11, 5, 1, 293), (11, 5, 2, 293), (11, 5, 3, 293), (11, 5, 4, 200)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_1_1_c3_pass :
    ∀ e ∈ certRowsW_11_1_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c3 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_1_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 247), (11, 6, 1, 247), (11, 6, 2, 247), (11, 6, 3, 247), (11, 6, 4, 247),
   (11, 6, 5, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_1_1_c4_pass :
    ∀ e ∈ certRowsW_11_1_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c4 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_1_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 194), (11, 7, 1, 194), (11, 7, 2, 194), (11, 7, 3, 194), (11, 7, 4, 194),
   (11, 7, 5, 194), (11, 7, 6, 119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_1_1_c5_pass :
    ∀ e ∈ certRowsW_11_1_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c5 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_1_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 137), (11, 8, 1, 137), (11, 8, 2, 137), (11, 8, 3, 137), (11, 8, 4, 137),
   (11, 8, 5, 137), (11, 8, 6, 114), (11, 8, 7, 66)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_1_1_c6_pass :
    ∀ e ∈ certRowsW_11_1_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c6 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_1_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 6, 45), (11, 9, 7, 33), (11, 9, 8, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_1_1_c7_pass :
    ∀ e ∈ certRowsW_11_1_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c7 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_17_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 347)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_17_16_c0_pass :
    ∀ e ∈ certRowsW_11_17_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_17_16_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((17 : ℚ) / 16) by norm_num] at h

def certRowsW_11_17_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 347), (11, 3, 1, 347), (11, 3, 2, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_17_16_c1_pass :
    ∀ e ∈ certRowsW_11_17_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_17_16_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((17 : ℚ) / 16) by norm_num] at h

def certRowsW_11_17_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 326), (11, 4, 1, 326), (11, 4, 2, 326), (11, 4, 3, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_17_16_c2_pass :
    ∀ e ∈ certRowsW_11_17_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_17_16_c2 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((17 : ℚ) / 16) by norm_num] at h

def certRowsW_11_17_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 291), (11, 5, 1, 291), (11, 5, 2, 291), (11, 5, 3, 291), (11, 5, 4, 198)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_17_16_c3_pass :
    ∀ e ∈ certRowsW_11_17_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_17_16_c3 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((17 : ℚ) / 16) by norm_num] at h

def certRowsW_11_17_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 245), (11, 6, 1, 245), (11, 6, 2, 245), (11, 6, 3, 245), (11, 6, 4, 245),
   (11, 6, 5, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_17_16_c4_pass :
    ∀ e ∈ certRowsW_11_17_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_17_16_c4 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((17 : ℚ) / 16) by norm_num] at h

def certRowsW_11_17_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 192), (11, 7, 1, 192), (11, 7, 2, 192), (11, 7, 3, 192), (11, 7, 4, 192),
   (11, 7, 5, 192), (11, 7, 6, 117)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_17_16_c5_pass :
    ∀ e ∈ certRowsW_11_17_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_17_16_c5 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((17 : ℚ) / 16) by norm_num] at h

def certRowsW_11_17_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 136), (11, 8, 1, 136), (11, 8, 2, 136), (11, 8, 3, 136), (11, 8, 4, 136),
   (11, 8, 5, 136), (11, 8, 6, 112), (11, 8, 7, 64)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_17_16_c6_pass :
    ∀ e ∈ certRowsW_11_17_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_17_16_c6 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((17 : ℚ) / 16) by norm_num] at h

def certRowsW_11_17_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 6, 43), (11, 9, 7, 31), (11, 9, 8, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_17_16_c7_pass :
    ∀ e ∈ certRowsW_11_17_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_17_16_c7 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((17 : ℚ) / 16) by norm_num] at h

def certRowsW_11_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 346)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_9_8_c0_pass :
    ∀ e ∈ certRowsW_11_9_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_9_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 345), (11, 3, 1, 345), (11, 3, 2, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_9_8_c1_pass :
    ∀ e ∈ certRowsW_11_9_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_9_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 324), (11, 4, 1, 324), (11, 4, 2, 324), (11, 4, 3, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_9_8_c2_pass :
    ∀ e ∈ certRowsW_11_9_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_9_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 289), (11, 5, 1, 289), (11, 5, 2, 289), (11, 5, 3, 289), (11, 5, 4, 196)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_9_8_c3_pass :
    ∀ e ∈ certRowsW_11_9_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_9_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 244), (11, 6, 1, 244), (11, 6, 2, 244), (11, 6, 3, 244), (11, 6, 4, 244),
   (11, 6, 5, 161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_9_8_c4_pass :
    ∀ e ∈ certRowsW_11_9_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_9_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 191), (11, 7, 1, 191), (11, 7, 2, 191), (11, 7, 3, 191), (11, 7, 4, 191),
   (11, 7, 5, 191), (11, 7, 6, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_9_8_c5_pass :
    ∀ e ∈ certRowsW_11_9_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_9_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 134), (11, 8, 1, 134), (11, 8, 2, 134), (11, 8, 3, 134), (11, 8, 4, 134),
   (11, 8, 5, 134), (11, 8, 6, 111), (11, 8, 7, 63)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_9_8_c6_pass :
    ∀ e ∈ certRowsW_11_9_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_9_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 6, 42), (11, 9, 7, 30), (11, 9, 8, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_9_8_c7_pass :
    ∀ e ∈ certRowsW_11_9_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 343)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_5_4_c0_pass :
    ∀ e ∈ certRowsW_11_5_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_11_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 342), (11, 3, 1, 342), (11, 3, 2, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_5_4_c1_pass :
    ∀ e ∈ certRowsW_11_5_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_11_5_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 321), (11, 4, 1, 321), (11, 4, 2, 321), (11, 4, 3, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_5_4_c2_pass :
    ∀ e ∈ certRowsW_11_5_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_4_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_11_5_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 286), (11, 5, 1, 286), (11, 5, 2, 286), (11, 5, 3, 286), (11, 5, 4, 193)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_5_4_c3_pass :
    ∀ e ∈ certRowsW_11_5_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_4_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_11_5_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 241), (11, 6, 1, 241), (11, 6, 2, 241), (11, 6, 3, 241), (11, 6, 4, 241),
   (11, 6, 5, 158)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_5_4_c4_pass :
    ∀ e ∈ certRowsW_11_5_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_4_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_11_5_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 188), (11, 7, 1, 188), (11, 7, 2, 188), (11, 7, 3, 188), (11, 7, 4, 188),
   (11, 7, 5, 188), (11, 7, 6, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_5_4_c5_pass :
    ∀ e ∈ certRowsW_11_5_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_4_c5 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_11_5_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 132), (11, 8, 1, 132), (11, 8, 2, 132), (11, 8, 3, 132), (11, 8, 4, 132),
   (11, 8, 5, 132), (11, 8, 6, 108), (11, 8, 7, 60)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_5_4_c6_pass :
    ∀ e ∈ certRowsW_11_5_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_4_c6 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_11_5_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 5, 45), (11, 9, 6, 40), (11, 9, 7, 28), (11, 9, 8, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_5_4_c7_pass :
    ∀ e ∈ certRowsW_11_5_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_4_c7 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_11_23_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_16_c0_pass :
    ∀ e ∈ certRowsW_11_23_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_16_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_11_23_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 338), (11, 3, 1, 338), (11, 3, 2, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_16_c1_pass :
    ∀ e ∈ certRowsW_11_23_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_16_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_11_23_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 317), (11, 4, 1, 317), (11, 4, 2, 317), (11, 4, 3, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_16_c2_pass :
    ∀ e ∈ certRowsW_11_23_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_16_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_11_23_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 282), (11, 5, 1, 282), (11, 5, 2, 282), (11, 5, 3, 282), (11, 5, 4, 189)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_16_c3_pass :
    ∀ e ∈ certRowsW_11_23_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_16_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_11_23_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 237), (11, 6, 1, 237), (11, 6, 2, 237), (11, 6, 3, 237), (11, 6, 4, 237),
   (11, 6, 5, 154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_16_c4_pass :
    ∀ e ∈ certRowsW_11_23_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_16_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_11_23_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 184), (11, 7, 1, 184), (11, 7, 2, 184), (11, 7, 3, 184), (11, 7, 4, 184),
   (11, 7, 5, 184), (11, 7, 6, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_16_c5_pass :
    ∀ e ∈ certRowsW_11_23_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_16_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_11_23_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 128), (11, 8, 1, 128), (11, 8, 2, 128), (11, 8, 3, 128), (11, 8, 4, 128),
   (11, 8, 5, 128), (11, 8, 6, 104), (11, 8, 7, 56)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_16_c6_pass :
    ∀ e ∈ certRowsW_11_23_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_16_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_11_23_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 4, 45), (11, 9, 5, 44), (11, 9, 6, 37), (11, 9, 7, 24), (11, 9, 8, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_16_c7_pass :
    ∀ e ∈ certRowsW_11_23_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_16_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_11_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 330), (11, 3, 1, 330)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_15_8_c0_pass :
    ∀ e ∈ certRowsW_11_15_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 309), (11, 4, 1, 309), (11, 4, 2, 309), (11, 4, 3, 202)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_15_8_c1_pass :
    ∀ e ∈ certRowsW_11_15_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 274), (11, 5, 1, 274), (11, 5, 2, 274), (11, 5, 3, 274), (11, 5, 4, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_15_8_c2_pass :
    ∀ e ∈ certRowsW_11_15_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 229), (11, 6, 1, 229), (11, 6, 2, 229), (11, 6, 3, 229), (11, 6, 4, 229),
   (11, 6, 5, 146)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_15_8_c3_pass :
    ∀ e ∈ certRowsW_11_15_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 177), (11, 7, 1, 177), (11, 7, 2, 177), (11, 7, 3, 177), (11, 7, 4, 177),
   (11, 7, 5, 177), (11, 7, 6, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_15_8_c4_pass :
    ∀ e ∈ certRowsW_11_15_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 122), (11, 8, 1, 122), (11, 8, 2, 122), (11, 8, 3, 122), (11, 8, 4, 122),
   (11, 8, 5, 122), (11, 8, 6, 98), (11, 8, 7, 49)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_15_8_c5_pass :
    ∀ e ∈ certRowsW_11_15_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 2, 45), (11, 9, 3, 45), (11, 9, 4, 44), (11, 9, 5, 38), (11, 9, 6, 31), (11, 9, 7, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_15_8_c6_pass :
    ∀ e ∈ certRowsW_11_15_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 295), (11, 4, 1, 295), (11, 4, 2, 295)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_8_c0_pass :
    ∀ e ∈ certRowsW_11_23_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_11_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 260), (11, 5, 1, 260), (11, 5, 2, 260), (11, 5, 3, 260), (11, 5, 4, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_8_c1_pass :
    ∀ e ∈ certRowsW_11_23_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_11_23_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 216), (11, 6, 1, 216), (11, 6, 2, 216), (11, 6, 3, 216), (11, 6, 4, 216),
   (11, 6, 5, 132)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_8_c2_pass :
    ∀ e ∈ certRowsW_11_23_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_8_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_11_23_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 166), (11, 7, 1, 166), (11, 7, 2, 166), (11, 7, 3, 166), (11, 7, 4, 166),
   (11, 7, 5, 166), (11, 7, 6, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_8_c3_pass :
    ∀ e ∈ certRowsW_11_23_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_8_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_11_23_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 113), (11, 8, 1, 113), (11, 8, 2, 113), (11, 8, 3, 113), (11, 8, 4, 113),
   (11, 8, 5, 113), (11, 8, 6, 88), (11, 8, 7, 38)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_8_c4_pass :
    ∀ e ∈ certRowsW_11_23_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_8_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_11_23_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 1, 45), (11, 9, 2, 43), (11, 9, 3, 40), (11, 9, 4, 36), (11, 9, 5, 31), (11, 9, 6, 23),
   (11, 9, 7, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_23_8_c5_pass :
    ∀ e ∈ certRowsW_11_23_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_8_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_11_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 257), (11, 5, 1, 257), (11, 5, 2, 257), (11, 5, 3, 257)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_13_4_c0_pass :
    ∀ e ∈ certRowsW_11_13_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_11_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 213), (11, 6, 1, 213), (11, 6, 2, 213), (11, 6, 3, 213), (11, 6, 4, 213),
   (11, 6, 5, 129)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_13_4_c1_pass :
    ∀ e ∈ certRowsW_11_13_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_11_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 163), (11, 7, 1, 163), (11, 7, 2, 163), (11, 7, 3, 163), (11, 7, 4, 163),
   (11, 7, 5, 163), (11, 7, 6, 85)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_13_4_c2_pass :
    ∀ e ∈ certRowsW_11_13_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_11_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 110), (11, 8, 1, 110), (11, 8, 2, 110), (11, 8, 3, 110), (11, 8, 4, 110),
   (11, 8, 5, 110), (11, 8, 6, 85), (11, 8, 7, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_13_4_c3_pass :
    ∀ e ∈ certRowsW_11_13_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_11_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 1, 43), (11, 9, 2, 41), (11, 9, 3, 38), (11, 9, 4, 34), (11, 9, 5, 29), (11, 9, 6, 21),
   (11, 9, 7, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_13_4_c4_pass :
    ∀ e ∈ certRowsW_11_13_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_11_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c0_pass :
    ∀ e ∈ certRowsW_11_11_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 337), (11, 2, 1, 201)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c1_pass :
    ∀ e ∈ certRowsW_11_11_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 323), (11, 3, 1, 323), (11, 3, 2, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c2_pass :
    ∀ e ∈ certRowsW_11_11_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 293), (11, 4, 1, 293), (11, 4, 2, 293), (11, 4, 3, 195)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c3_pass :
    ∀ e ∈ certRowsW_11_11_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 253), (11, 5, 1, 253), (11, 5, 2, 253), (11, 5, 3, 253), (11, 5, 4, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c4_pass :
    ∀ e ∈ certRowsW_11_11_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 206), (11, 6, 1, 206), (11, 6, 2, 206), (11, 6, 3, 206), (11, 6, 4, 206),
   (11, 6, 5, 125)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c5_pass :
    ∀ e ∈ certRowsW_11_11_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 155), (11, 7, 1, 155), (11, 7, 2, 155), (11, 7, 3, 155), (11, 7, 4, 155),
   (11, 7, 5, 155), (11, 7, 6, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c6_pass :
    ∀ e ∈ certRowsW_11_11_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 103), (11, 8, 1, 103), (11, 8, 2, 103), (11, 8, 3, 103), (11, 8, 4, 103),
   (11, 8, 5, 103), (11, 8, 6, 79), (11, 8, 7, 27)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c7_pass :
    ∀ e ∈ certRowsW_11_11_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 41), (11, 9, 1, 39), (11, 9, 2, 37), (11, 9, 3, 34), (11, 9, 4, 30), (11, 9, 5, 24),
   (11, 9, 6, 16), (11, 9, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_11_11_2_c8_pass :
    ∀ e ∈ certRowsW_11_11_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certTableW_11 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((1 : ℚ), certRowsW_11_1_1_c0),
  ((1 : ℚ), certRowsW_11_1_1_c1),
  ((1 : ℚ), certRowsW_11_1_1_c2),
  ((1 : ℚ), certRowsW_11_1_1_c3),
  ((1 : ℚ), certRowsW_11_1_1_c4),
  ((1 : ℚ), certRowsW_11_1_1_c5),
  ((1 : ℚ), certRowsW_11_1_1_c6),
  ((1 : ℚ), certRowsW_11_1_1_c7),
  ((17 : ℚ) / 16, certRowsW_11_17_16_c0),
  ((17 : ℚ) / 16, certRowsW_11_17_16_c1),
  ((17 : ℚ) / 16, certRowsW_11_17_16_c2),
  ((17 : ℚ) / 16, certRowsW_11_17_16_c3),
  ((17 : ℚ) / 16, certRowsW_11_17_16_c4),
  ((17 : ℚ) / 16, certRowsW_11_17_16_c5),
  ((17 : ℚ) / 16, certRowsW_11_17_16_c6),
  ((17 : ℚ) / 16, certRowsW_11_17_16_c7),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c0),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c1),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c2),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c3),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c4),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c5),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c6),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c7),
  ((5 : ℚ) / 4, certRowsW_11_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_11_5_4_c1),
  ((5 : ℚ) / 4, certRowsW_11_5_4_c2),
  ((5 : ℚ) / 4, certRowsW_11_5_4_c3),
  ((5 : ℚ) / 4, certRowsW_11_5_4_c4),
  ((5 : ℚ) / 4, certRowsW_11_5_4_c5),
  ((5 : ℚ) / 4, certRowsW_11_5_4_c6),
  ((5 : ℚ) / 4, certRowsW_11_5_4_c7),
  ((23 : ℚ) / 16, certRowsW_11_23_16_c0),
  ((23 : ℚ) / 16, certRowsW_11_23_16_c1),
  ((23 : ℚ) / 16, certRowsW_11_23_16_c2),
  ((23 : ℚ) / 16, certRowsW_11_23_16_c3),
  ((23 : ℚ) / 16, certRowsW_11_23_16_c4),
  ((23 : ℚ) / 16, certRowsW_11_23_16_c5),
  ((23 : ℚ) / 16, certRowsW_11_23_16_c6),
  ((23 : ℚ) / 16, certRowsW_11_23_16_c7),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c2),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c3),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c4),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c5),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c6),
  ((23 : ℚ) / 8, certRowsW_11_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_11_23_8_c1),
  ((23 : ℚ) / 8, certRowsW_11_23_8_c2),
  ((23 : ℚ) / 8, certRowsW_11_23_8_c3),
  ((23 : ℚ) / 8, certRowsW_11_23_8_c4),
  ((23 : ℚ) / 8, certRowsW_11_23_8_c5),
  ((13 : ℚ) / 4, certRowsW_11_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_11_13_4_c1),
  ((13 : ℚ) / 4, certRowsW_11_13_4_c2),
  ((13 : ℚ) / 4, certRowsW_11_13_4_c3),
  ((13 : ℚ) / 4, certRowsW_11_13_4_c4),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c1),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c2),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c3),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c4),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c5),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c6),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c7),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c8)
]

theorem certTableW_11_pass :
    ∀ p ∈ certTableW_11, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_11_1_1_c0_pass e he
  · exact certRowsW_11_1_1_c1_pass e he
  · exact certRowsW_11_1_1_c2_pass e he
  · exact certRowsW_11_1_1_c3_pass e he
  · exact certRowsW_11_1_1_c4_pass e he
  · exact certRowsW_11_1_1_c5_pass e he
  · exact certRowsW_11_1_1_c6_pass e he
  · exact certRowsW_11_1_1_c7_pass e he
  · exact certRowsW_11_17_16_c0_pass e he
  · exact certRowsW_11_17_16_c1_pass e he
  · exact certRowsW_11_17_16_c2_pass e he
  · exact certRowsW_11_17_16_c3_pass e he
  · exact certRowsW_11_17_16_c4_pass e he
  · exact certRowsW_11_17_16_c5_pass e he
  · exact certRowsW_11_17_16_c6_pass e he
  · exact certRowsW_11_17_16_c7_pass e he
  · exact certRowsW_11_9_8_c0_pass e he
  · exact certRowsW_11_9_8_c1_pass e he
  · exact certRowsW_11_9_8_c2_pass e he
  · exact certRowsW_11_9_8_c3_pass e he
  · exact certRowsW_11_9_8_c4_pass e he
  · exact certRowsW_11_9_8_c5_pass e he
  · exact certRowsW_11_9_8_c6_pass e he
  · exact certRowsW_11_9_8_c7_pass e he
  · exact certRowsW_11_5_4_c0_pass e he
  · exact certRowsW_11_5_4_c1_pass e he
  · exact certRowsW_11_5_4_c2_pass e he
  · exact certRowsW_11_5_4_c3_pass e he
  · exact certRowsW_11_5_4_c4_pass e he
  · exact certRowsW_11_5_4_c5_pass e he
  · exact certRowsW_11_5_4_c6_pass e he
  · exact certRowsW_11_5_4_c7_pass e he
  · exact certRowsW_11_23_16_c0_pass e he
  · exact certRowsW_11_23_16_c1_pass e he
  · exact certRowsW_11_23_16_c2_pass e he
  · exact certRowsW_11_23_16_c3_pass e he
  · exact certRowsW_11_23_16_c4_pass e he
  · exact certRowsW_11_23_16_c5_pass e he
  · exact certRowsW_11_23_16_c6_pass e he
  · exact certRowsW_11_23_16_c7_pass e he
  · exact certRowsW_11_15_8_c0_pass e he
  · exact certRowsW_11_15_8_c1_pass e he
  · exact certRowsW_11_15_8_c2_pass e he
  · exact certRowsW_11_15_8_c3_pass e he
  · exact certRowsW_11_15_8_c4_pass e he
  · exact certRowsW_11_15_8_c5_pass e he
  · exact certRowsW_11_15_8_c6_pass e he
  · exact certRowsW_11_23_8_c0_pass e he
  · exact certRowsW_11_23_8_c1_pass e he
  · exact certRowsW_11_23_8_c2_pass e he
  · exact certRowsW_11_23_8_c3_pass e he
  · exact certRowsW_11_23_8_c4_pass e he
  · exact certRowsW_11_23_8_c5_pass e he
  · exact certRowsW_11_13_4_c0_pass e he
  · exact certRowsW_11_13_4_c1_pass e he
  · exact certRowsW_11_13_4_c2_pass e he
  · exact certRowsW_11_13_4_c3_pass e he
  · exact certRowsW_11_13_4_c4_pass e he
  · exact certRowsW_11_11_2_c0_pass e he
  · exact certRowsW_11_11_2_c1_pass e he
  · exact certRowsW_11_11_2_c2_pass e he
  · exact certRowsW_11_11_2_c3_pass e he
  · exact certRowsW_11_11_2_c4_pass e he
  · exact certRowsW_11_11_2_c5_pass e he
  · exact certRowsW_11_11_2_c6_pass e he
  · exact certRowsW_11_11_2_c7_pass e he
  · exact certRowsW_11_11_2_c8_pass e he

/-! ## Per-Slice Tables (`n = 11`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 1/1`, `M = 512`. -/
def tableRppW_11_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 348), (11, 2, 1, 201), (11, 3, 0, 348), (11, 3, 1, 348),
   (11, 3, 2, 220), (11, 4, 0, 328), (11, 4, 1, 328), (11, 4, 2, 328), (11, 4, 3, 220),
   (11, 5, 0, 293), (11, 5, 1, 293), (11, 5, 2, 293), (11, 5, 3, 293), (11, 5, 4, 200),
   (11, 6, 0, 247), (11, 6, 1, 247), (11, 6, 2, 247), (11, 6, 3, 247), (11, 6, 4, 247),
   (11, 6, 5, 165), (11, 7, 0, 194), (11, 7, 1, 194), (11, 7, 2, 194), (11, 7, 3, 194),
   (11, 7, 4, 194), (11, 7, 5, 194), (11, 7, 6, 119), (11, 8, 0, 137), (11, 8, 1, 137),
   (11, 8, 2, 137), (11, 8, 3, 137), (11, 8, 4, 137), (11, 8, 5, 137), (11, 8, 6, 114),
   (11, 8, 7, 66), (11, 9, 0, 41), (11, 9, 1, 45), (11, 9, 2, 45), (11, 9, 3, 45), (11, 9, 4, 45),
   (11, 9, 5, 45), (11, 9, 6, 45), (11, 9, 7, 33), (11, 9, 8, 9)]

theorem tableRppW_11_1_1_pass :
    ∀ e ∈ tableRppW_11_1_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((1 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 17/16`, `M = 512`. -/
def tableRppW_11_17_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 347), (11, 2, 1, 201), (11, 3, 0, 347), (11, 3, 1, 347),
   (11, 3, 2, 219), (11, 4, 0, 326), (11, 4, 1, 326), (11, 4, 2, 326), (11, 4, 3, 219),
   (11, 5, 0, 291), (11, 5, 1, 291), (11, 5, 2, 291), (11, 5, 3, 291), (11, 5, 4, 198),
   (11, 6, 0, 245), (11, 6, 1, 245), (11, 6, 2, 245), (11, 6, 3, 245), (11, 6, 4, 245),
   (11, 6, 5, 163), (11, 7, 0, 192), (11, 7, 1, 192), (11, 7, 2, 192), (11, 7, 3, 192),
   (11, 7, 4, 192), (11, 7, 5, 192), (11, 7, 6, 117), (11, 8, 0, 136), (11, 8, 1, 136),
   (11, 8, 2, 136), (11, 8, 3, 136), (11, 8, 4, 136), (11, 8, 5, 136), (11, 8, 6, 112),
   (11, 8, 7, 64), (11, 9, 0, 41), (11, 9, 1, 45), (11, 9, 2, 45), (11, 9, 3, 45), (11, 9, 4, 45),
   (11, 9, 5, 45), (11, 9, 6, 43), (11, 9, 7, 31), (11, 9, 8, 8)]

theorem tableRppW_11_17_16_pass :
    ∀ e ∈ tableRppW_11_17_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((17 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 9/8`, `M = 512`. -/
def tableRppW_11_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 346), (11, 2, 1, 201), (11, 3, 0, 345), (11, 3, 1, 345),
   (11, 3, 2, 218), (11, 4, 0, 324), (11, 4, 1, 324), (11, 4, 2, 324), (11, 4, 3, 217),
   (11, 5, 0, 289), (11, 5, 1, 289), (11, 5, 2, 289), (11, 5, 3, 289), (11, 5, 4, 196),
   (11, 6, 0, 244), (11, 6, 1, 244), (11, 6, 2, 244), (11, 6, 3, 244), (11, 6, 4, 244),
   (11, 6, 5, 161), (11, 7, 0, 191), (11, 7, 1, 191), (11, 7, 2, 191), (11, 7, 3, 191),
   (11, 7, 4, 191), (11, 7, 5, 191), (11, 7, 6, 116), (11, 8, 0, 134), (11, 8, 1, 134),
   (11, 8, 2, 134), (11, 8, 3, 134), (11, 8, 4, 134), (11, 8, 5, 134), (11, 8, 6, 111),
   (11, 8, 7, 63), (11, 9, 0, 41), (11, 9, 1, 45), (11, 9, 2, 45), (11, 9, 3, 45), (11, 9, 4, 45),
   (11, 9, 5, 45), (11, 9, 6, 42), (11, 9, 7, 30), (11, 9, 8, 6)]

theorem tableRppW_11_9_8_pass :
    ∀ e ∈ tableRppW_11_9_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 5/4`, `M = 512`. -/
def tableRppW_11_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 343), (11, 2, 1, 201), (11, 3, 0, 342), (11, 3, 1, 342),
   (11, 3, 2, 215), (11, 4, 0, 321), (11, 4, 1, 321), (11, 4, 2, 321), (11, 4, 3, 214),
   (11, 5, 0, 286), (11, 5, 1, 286), (11, 5, 2, 286), (11, 5, 3, 286), (11, 5, 4, 193),
   (11, 6, 0, 241), (11, 6, 1, 241), (11, 6, 2, 241), (11, 6, 3, 241), (11, 6, 4, 241),
   (11, 6, 5, 158), (11, 7, 0, 188), (11, 7, 1, 188), (11, 7, 2, 188), (11, 7, 3, 188),
   (11, 7, 4, 188), (11, 7, 5, 188), (11, 7, 6, 113), (11, 8, 0, 132), (11, 8, 1, 132),
   (11, 8, 2, 132), (11, 8, 3, 132), (11, 8, 4, 132), (11, 8, 5, 132), (11, 8, 6, 108),
   (11, 8, 7, 60), (11, 9, 0, 41), (11, 9, 1, 45), (11, 9, 2, 45), (11, 9, 3, 45), (11, 9, 4, 45),
   (11, 9, 5, 45), (11, 9, 6, 40), (11, 9, 7, 28), (11, 9, 8, 4)]

theorem tableRppW_11_5_4_pass :
    ∀ e ∈ tableRppW_11_5_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 23/16`, `M = 512`. -/
def tableRppW_11_23_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 340), (11, 2, 1, 201), (11, 3, 0, 338), (11, 3, 1, 338),
   (11, 3, 2, 212), (11, 4, 0, 317), (11, 4, 1, 317), (11, 4, 2, 317), (11, 4, 3, 210),
   (11, 5, 0, 282), (11, 5, 1, 282), (11, 5, 2, 282), (11, 5, 3, 282), (11, 5, 4, 189),
   (11, 6, 0, 237), (11, 6, 1, 237), (11, 6, 2, 237), (11, 6, 3, 237), (11, 6, 4, 237),
   (11, 6, 5, 154), (11, 7, 0, 184), (11, 7, 1, 184), (11, 7, 2, 184), (11, 7, 3, 184),
   (11, 7, 4, 184), (11, 7, 5, 184), (11, 7, 6, 109), (11, 8, 0, 128), (11, 8, 1, 128),
   (11, 8, 2, 128), (11, 8, 3, 128), (11, 8, 4, 128), (11, 8, 5, 128), (11, 8, 6, 104),
   (11, 8, 7, 56), (11, 9, 0, 41), (11, 9, 1, 45), (11, 9, 2, 45), (11, 9, 3, 45), (11, 9, 4, 45),
   (11, 9, 5, 44), (11, 9, 6, 37), (11, 9, 7, 24), (11, 9, 8, 0)]

theorem tableRppW_11_23_16_pass :
    ∀ e ∈ tableRppW_11_23_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 15/8`, `M = 512`. -/
def tableRppW_11_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 337), (11, 2, 1, 201), (11, 3, 0, 330), (11, 3, 1, 330),
   (11, 3, 2, 209), (11, 4, 0, 309), (11, 4, 1, 309), (11, 4, 2, 309), (11, 4, 3, 202),
   (11, 5, 0, 274), (11, 5, 1, 274), (11, 5, 2, 274), (11, 5, 3, 274), (11, 5, 4, 181),
   (11, 6, 0, 229), (11, 6, 1, 229), (11, 6, 2, 229), (11, 6, 3, 229), (11, 6, 4, 229),
   (11, 6, 5, 146), (11, 7, 0, 177), (11, 7, 1, 177), (11, 7, 2, 177), (11, 7, 3, 177),
   (11, 7, 4, 177), (11, 7, 5, 177), (11, 7, 6, 101), (11, 8, 0, 122), (11, 8, 1, 122),
   (11, 8, 2, 122), (11, 8, 3, 122), (11, 8, 4, 122), (11, 8, 5, 122), (11, 8, 6, 98),
   (11, 8, 7, 49), (11, 9, 0, 41), (11, 9, 1, 45), (11, 9, 2, 45), (11, 9, 3, 45), (11, 9, 4, 44),
   (11, 9, 5, 38), (11, 9, 6, 31), (11, 9, 7, 19)]

theorem tableRppW_11_15_8_pass :
    ∀ e ∈ tableRppW_11_15_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 23/8`, `M = 512`. -/
def tableRppW_11_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 337), (11, 2, 1, 201), (11, 3, 0, 323), (11, 3, 1, 323),
   (11, 3, 2, 209), (11, 4, 0, 295), (11, 4, 1, 295), (11, 4, 2, 295), (11, 4, 3, 195),
   (11, 5, 0, 260), (11, 5, 1, 260), (11, 5, 2, 260), (11, 5, 3, 260), (11, 5, 4, 167),
   (11, 6, 0, 216), (11, 6, 1, 216), (11, 6, 2, 216), (11, 6, 3, 216), (11, 6, 4, 216),
   (11, 6, 5, 132), (11, 7, 0, 166), (11, 7, 1, 166), (11, 7, 2, 166), (11, 7, 3, 166),
   (11, 7, 4, 166), (11, 7, 5, 166), (11, 7, 6, 88), (11, 8, 0, 113), (11, 8, 1, 113),
   (11, 8, 2, 113), (11, 8, 3, 113), (11, 8, 4, 113), (11, 8, 5, 113), (11, 8, 6, 88),
   (11, 8, 7, 38), (11, 9, 0, 41), (11, 9, 1, 45), (11, 9, 2, 43), (11, 9, 3, 40), (11, 9, 4, 36),
   (11, 9, 5, 31), (11, 9, 6, 23), (11, 9, 7, 10)]

theorem tableRppW_11_23_8_pass :
    ∀ e ∈ tableRppW_11_23_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 13/4`, `M = 512`. -/
def tableRppW_11_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 337), (11, 2, 1, 201), (11, 3, 0, 323), (11, 3, 1, 323),
   (11, 3, 2, 209), (11, 4, 0, 293), (11, 4, 1, 293), (11, 4, 2, 293), (11, 4, 3, 195),
   (11, 5, 0, 257), (11, 5, 1, 257), (11, 5, 2, 257), (11, 5, 3, 257), (11, 5, 4, 165),
   (11, 6, 0, 213), (11, 6, 1, 213), (11, 6, 2, 213), (11, 6, 3, 213), (11, 6, 4, 213),
   (11, 6, 5, 129), (11, 7, 0, 163), (11, 7, 1, 163), (11, 7, 2, 163), (11, 7, 3, 163),
   (11, 7, 4, 163), (11, 7, 5, 163), (11, 7, 6, 85), (11, 8, 0, 110), (11, 8, 1, 110),
   (11, 8, 2, 110), (11, 8, 3, 110), (11, 8, 4, 110), (11, 8, 5, 110), (11, 8, 6, 85),
   (11, 8, 7, 35), (11, 9, 0, 41), (11, 9, 1, 43), (11, 9, 2, 41), (11, 9, 3, 38), (11, 9, 4, 34),
   (11, 9, 5, 29), (11, 9, 6, 21), (11, 9, 7, 8)]

theorem tableRppW_11_13_4_pass :
    ∀ e ∈ tableRppW_11_13_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 11`, `W_hi = 11/2`, `M = 512`. -/
def tableRppW_11_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 141), (11, 2, 0, 337), (11, 2, 1, 201), (11, 3, 0, 323), (11, 3, 1, 323),
   (11, 3, 2, 209), (11, 4, 0, 293), (11, 4, 1, 293), (11, 4, 2, 293), (11, 4, 3, 195),
   (11, 5, 0, 253), (11, 5, 1, 253), (11, 5, 2, 253), (11, 5, 3, 253), (11, 5, 4, 165),
   (11, 6, 0, 206), (11, 6, 1, 206), (11, 6, 2, 206), (11, 6, 3, 206), (11, 6, 4, 206),
   (11, 6, 5, 125), (11, 7, 0, 155), (11, 7, 1, 155), (11, 7, 2, 155), (11, 7, 3, 155),
   (11, 7, 4, 155), (11, 7, 5, 155), (11, 7, 6, 78), (11, 8, 0, 103), (11, 8, 1, 103),
   (11, 8, 2, 103), (11, 8, 3, 103), (11, 8, 4, 103), (11, 8, 5, 103), (11, 8, 6, 79),
   (11, 8, 7, 27), (11, 9, 0, 41), (11, 9, 1, 39), (11, 9, 2, 37), (11, 9, 3, 34), (11, 9, 4, 30),
   (11, 9, 5, 24), (11, 9, 6, 16), (11, 9, 7, 2)]

theorem tableRppW_11_11_2_pass :
    ∀ e ∈ tableRppW_11_11_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 12`) -/

def certRowsW_12_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 374), (12, 3, 1, 374)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_13_8_c0_pass :
    ∀ e ∈ certRowsW_12_13_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 359), (12, 4, 1, 359), (12, 4, 2, 359), (12, 4, 3, 246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_13_8_c1_pass :
    ∀ e ∈ certRowsW_12_13_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 329), (12, 5, 1, 329), (12, 5, 2, 329), (12, 5, 3, 329), (12, 5, 4, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_13_8_c2_pass :
    ∀ e ∈ certRowsW_12_13_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 288), (12, 6, 1, 288), (12, 6, 2, 288), (12, 6, 3, 288), (12, 6, 4, 288),
   (12, 6, 5, 201)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_13_8_c3_pass :
    ∀ e ∈ certRowsW_12_13_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_13_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 238), (12, 7, 1, 238), (12, 7, 2, 238), (12, 7, 3, 238), (12, 7, 4, 238),
   (12, 7, 5, 238), (12, 7, 6, 160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_13_8_c4_pass :
    ∀ e ∈ certRowsW_12_13_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_13_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 183), (12, 8, 1, 183), (12, 8, 2, 183), (12, 8, 3, 183), (12, 8, 4, 183),
   (12, 8, 5, 183), (12, 8, 6, 183), (12, 8, 7, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_13_8_c5_pass :
    ∀ e ∈ certRowsW_12_13_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_13_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 125), (12, 9, 1, 125), (12, 9, 2, 125), (12, 9, 3, 125), (12, 9, 4, 125),
   (12, 9, 5, 125), (12, 9, 6, 125), (12, 9, 7, 102), (12, 9, 8, 55)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_13_8_c6_pass :
    ∀ e ∈ certRowsW_12_13_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_13_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 5, 43), (12, 10, 6, 41), (12, 10, 7, 33), (12, 10, 8, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_13_8_c7_pass :
    ∀ e ∈ certRowsW_12_13_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_31_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 2, 0, 370)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c0_pass :
    ∀ e ∈ certRowsW_12_31_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_31_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 368), (12, 3, 1, 368), (12, 3, 2, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c1_pass :
    ∀ e ∈ certRowsW_12_31_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_31_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 353), (12, 4, 1, 353), (12, 4, 2, 353), (12, 4, 3, 240)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c2_pass :
    ∀ e ∈ certRowsW_12_31_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_31_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 323), (12, 5, 1, 323), (12, 5, 2, 323), (12, 5, 3, 323), (12, 5, 4, 225)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c3_pass :
    ∀ e ∈ certRowsW_12_31_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_31_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 282), (12, 6, 1, 282), (12, 6, 2, 282), (12, 6, 3, 282), (12, 6, 4, 282),
   (12, 6, 5, 195)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c4_pass :
    ∀ e ∈ certRowsW_12_31_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_31_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 232), (12, 7, 1, 232), (12, 7, 2, 232), (12, 7, 3, 232), (12, 7, 4, 232),
   (12, 7, 5, 232), (12, 7, 6, 154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c5_pass :
    ∀ e ∈ certRowsW_12_31_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_31_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 178), (12, 8, 1, 178), (12, 8, 2, 178), (12, 8, 3, 178), (12, 8, 4, 178),
   (12, 8, 5, 178), (12, 8, 6, 178), (12, 8, 7, 104)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c6_pass :
    ∀ e ∈ certRowsW_12_31_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_31_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 121), (12, 9, 1, 121), (12, 9, 2, 121), (12, 9, 3, 121), (12, 9, 4, 121),
   (12, 9, 5, 121), (12, 9, 6, 121), (12, 9, 7, 97), (12, 9, 8, 50)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c7_pass :
    ∀ e ∈ certRowsW_12_31_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_31_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 5, 42), (12, 10, 6, 37), (12, 10, 7, 30), (12, 10, 8, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_31_16_c8_pass :
    ∀ e ∈ certRowsW_12_31_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_31_16_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_12_35_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 364), (12, 3, 1, 364)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_35_16_c0_pass :
    ∀ e ∈ certRowsW_12_35_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_35_16_c0 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_12_35_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 349), (12, 4, 1, 349), (12, 4, 2, 349), (12, 4, 3, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_35_16_c1_pass :
    ∀ e ∈ certRowsW_12_35_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_35_16_c1 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_12_35_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 319), (12, 5, 1, 319), (12, 5, 2, 319), (12, 5, 3, 319), (12, 5, 4, 221)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_35_16_c2_pass :
    ∀ e ∈ certRowsW_12_35_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_35_16_c2 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_12_35_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 278), (12, 6, 1, 278), (12, 6, 2, 278), (12, 6, 3, 278), (12, 6, 4, 278),
   (12, 6, 5, 191)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_35_16_c3_pass :
    ∀ e ∈ certRowsW_12_35_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_35_16_c3 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_12_35_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 229), (12, 7, 1, 229), (12, 7, 2, 229), (12, 7, 3, 229), (12, 7, 4, 229),
   (12, 7, 5, 229), (12, 7, 6, 150)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_35_16_c4_pass :
    ∀ e ∈ certRowsW_12_35_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_35_16_c4 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_12_35_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 174), (12, 8, 1, 174), (12, 8, 2, 174), (12, 8, 3, 174), (12, 8, 4, 174),
   (12, 8, 5, 174), (12, 8, 6, 174), (12, 8, 7, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_35_16_c5_pass :
    ∀ e ∈ certRowsW_12_35_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_35_16_c5 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_12_35_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 118), (12, 9, 1, 118), (12, 9, 2, 118), (12, 9, 3, 118), (12, 9, 4, 118),
   (12, 9, 5, 118), (12, 9, 6, 118), (12, 9, 7, 94), (12, 9, 8, 46)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_35_16_c6_pass :
    ∀ e ∈ certRowsW_12_35_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_35_16_c6 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_12_35_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 4, 43), (12, 10, 5, 40), (12, 10, 6, 35), (12, 10, 7, 27), (12, 10, 8, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_35_16_c7_pass :
    ∀ e ∈ certRowsW_12_35_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 35 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_35_16_c7 (by decide +kernel)
  rwa [show (((35 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((35 : ℚ) / 16) by norm_num] at h

def certRowsW_12_37_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 363), (12, 3, 1, 363)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_37_16_c0_pass :
    ∀ e ∈ certRowsW_12_37_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_37_16_c0 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_12_37_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 347), (12, 4, 1, 347), (12, 4, 2, 347), (12, 4, 3, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_37_16_c1_pass :
    ∀ e ∈ certRowsW_12_37_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_37_16_c1 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_12_37_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 317), (12, 5, 1, 317), (12, 5, 2, 317), (12, 5, 3, 317), (12, 5, 4, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_37_16_c2_pass :
    ∀ e ∈ certRowsW_12_37_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_37_16_c2 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_12_37_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 276), (12, 6, 1, 276), (12, 6, 2, 276), (12, 6, 3, 276), (12, 6, 4, 276),
   (12, 6, 5, 189)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_37_16_c3_pass :
    ∀ e ∈ certRowsW_12_37_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_37_16_c3 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_12_37_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 227), (12, 7, 1, 227), (12, 7, 2, 227), (12, 7, 3, 227), (12, 7, 4, 227),
   (12, 7, 5, 227), (12, 7, 6, 148)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_37_16_c4_pass :
    ∀ e ∈ certRowsW_12_37_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_37_16_c4 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_12_37_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 173), (12, 8, 1, 173), (12, 8, 2, 173), (12, 8, 3, 173), (12, 8, 4, 173),
   (12, 8, 5, 173), (12, 8, 6, 173), (12, 8, 7, 99)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_37_16_c5_pass :
    ∀ e ∈ certRowsW_12_37_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_37_16_c5 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_12_37_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 117), (12, 9, 1, 117), (12, 9, 2, 117), (12, 9, 3, 117), (12, 9, 4, 117),
   (12, 9, 5, 117), (12, 9, 6, 117), (12, 9, 7, 93), (12, 9, 8, 45)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_37_16_c6_pass :
    ∀ e ∈ certRowsW_12_37_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_37_16_c6 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_12_37_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 4, 42), (12, 10, 5, 39), (12, 10, 6, 34), (12, 10, 7, 26), (12, 10, 8, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_37_16_c7_pass :
    ∀ e ∈ certRowsW_12_37_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_37_16_c7 (by decide +kernel)
  rwa [show (((37 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((37 : ℚ) / 16) by norm_num] at h

def certRowsW_12_39_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 345), (12, 4, 1, 345), (12, 4, 2, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_39_16_c0_pass :
    ∀ e ∈ certRowsW_12_39_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_39_16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_12_39_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 315), (12, 5, 1, 315), (12, 5, 2, 315), (12, 5, 3, 315), (12, 5, 4, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_39_16_c1_pass :
    ∀ e ∈ certRowsW_12_39_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_39_16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_12_39_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 274), (12, 6, 1, 274), (12, 6, 2, 274), (12, 6, 3, 274), (12, 6, 4, 274),
   (12, 6, 5, 187)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_39_16_c2_pass :
    ∀ e ∈ certRowsW_12_39_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_39_16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_12_39_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 225), (12, 7, 1, 225), (12, 7, 2, 225), (12, 7, 3, 225), (12, 7, 4, 225),
   (12, 7, 5, 225), (12, 7, 6, 146)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_39_16_c3_pass :
    ∀ e ∈ certRowsW_12_39_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_39_16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_12_39_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 171), (12, 8, 1, 171), (12, 8, 2, 171), (12, 8, 3, 171), (12, 8, 4, 171),
   (12, 8, 5, 171), (12, 8, 6, 171), (12, 8, 7, 97)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_39_16_c4_pass :
    ∀ e ∈ certRowsW_12_39_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_39_16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_12_39_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 116), (12, 9, 1, 116), (12, 9, 2, 116), (12, 9, 3, 116), (12, 9, 4, 116),
   (12, 9, 5, 116), (12, 9, 6, 116), (12, 9, 7, 92), (12, 9, 8, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_39_16_c5_pass :
    ∀ e ∈ certRowsW_12_39_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_39_16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_12_39_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 4, 41), (12, 10, 5, 38), (12, 10, 6, 33), (12, 10, 7, 25), (12, 10, 8, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_39_16_c6_pass :
    ∀ e ∈ certRowsW_12_39_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_39_16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_12_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 362), (12, 3, 1, 362)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_21_8_c0_pass :
    ∀ e ∈ certRowsW_12_21_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_12_21_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 343), (12, 4, 1, 343), (12, 4, 2, 343), (12, 4, 3, 234)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_21_8_c1_pass :
    ∀ e ∈ certRowsW_12_21_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_21_8_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_12_21_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 313), (12, 5, 1, 313), (12, 5, 2, 313), (12, 5, 3, 313), (12, 5, 4, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_21_8_c2_pass :
    ∀ e ∈ certRowsW_12_21_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_21_8_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_12_21_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 272), (12, 6, 1, 272), (12, 6, 2, 272), (12, 6, 3, 272), (12, 6, 4, 272),
   (12, 6, 5, 185)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_21_8_c3_pass :
    ∀ e ∈ certRowsW_12_21_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_21_8_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_12_21_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 223), (12, 7, 1, 223), (12, 7, 2, 223), (12, 7, 3, 223), (12, 7, 4, 223),
   (12, 7, 5, 223), (12, 7, 6, 144)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_21_8_c4_pass :
    ∀ e ∈ certRowsW_12_21_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_21_8_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_12_21_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 7, 95)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_21_8_c5_pass :
    ∀ e ∈ certRowsW_12_21_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_21_8_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_12_21_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 7, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_21_8_c6_pass :
    ∀ e ∈ certRowsW_12_21_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_21_8_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_12_21_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 7, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_21_8_c7_pass :
    ∀ e ∈ certRowsW_12_21_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_21_8_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_12_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 342), (12, 4, 1, 342), (12, 4, 2, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_43_16_c0_pass :
    ∀ e ∈ certRowsW_12_43_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_12_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 312), (12, 5, 1, 312), (12, 5, 2, 312), (12, 5, 3, 312), (12, 5, 4, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_43_16_c1_pass :
    ∀ e ∈ certRowsW_12_43_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_12_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 271), (12, 6, 1, 271), (12, 6, 2, 271), (12, 6, 3, 271), (12, 6, 4, 271),
   (12, 6, 5, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_43_16_c2_pass :
    ∀ e ∈ certRowsW_12_43_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_12_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 6, 143)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_43_16_c3_pass :
    ∀ e ∈ certRowsW_12_43_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_12_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 169), (12, 8, 1, 169), (12, 8, 2, 169), (12, 8, 3, 169), (12, 8, 4, 169),
   (12, 8, 5, 169), (12, 8, 6, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_43_16_c4_pass :
    ∀ e ∈ certRowsW_12_43_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_12_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 114), (12, 9, 1, 114), (12, 9, 2, 114), (12, 9, 3, 114), (12, 9, 4, 114),
   (12, 9, 5, 114), (12, 9, 6, 114), (12, 9, 8, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_43_16_c5_pass :
    ∀ e ∈ certRowsW_12_43_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_12_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 3, 43), (12, 10, 4, 40), (12, 10, 6, 31), (12, 10, 8, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_43_16_c6_pass :
    ∀ e ∈ certRowsW_12_43_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_12_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 341), (12, 4, 1, 341), (12, 4, 2, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_11_4_c0_pass :
    ∀ e ∈ certRowsW_12_11_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_12_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 311), (12, 5, 1, 311), (12, 5, 2, 311), (12, 5, 3, 311), (12, 5, 4, 213)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_11_4_c1_pass :
    ∀ e ∈ certRowsW_12_11_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_12_11_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 270), (12, 6, 1, 270), (12, 6, 2, 270), (12, 6, 3, 270), (12, 6, 4, 270),
   (12, 6, 5, 183)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_11_4_c2_pass :
    ∀ e ∈ certRowsW_12_11_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_4_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_12_11_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 222), (12, 7, 1, 222), (12, 7, 2, 222), (12, 7, 3, 222), (12, 7, 4, 222),
   (12, 7, 5, 222), (12, 7, 6, 142)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_11_4_c3_pass :
    ∀ e ∈ certRowsW_12_11_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_4_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_12_11_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 7, 94)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_11_4_c4_pass :
    ∀ e ∈ certRowsW_12_11_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_4_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_12_11_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 7, 89)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_11_4_c5_pass :
    ∀ e ∈ certRowsW_12_11_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_4_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_12_11_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 5, 36), (12, 10, 7, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_11_4_c6_pass :
    ∀ e ∈ certRowsW_12_11_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_4_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_12_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 340), (12, 4, 1, 340), (12, 4, 2, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_45_16_c0_pass :
    ∀ e ∈ certRowsW_12_45_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_12_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 310), (12, 5, 1, 310), (12, 5, 2, 310), (12, 5, 3, 310), (12, 5, 4, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_45_16_c1_pass :
    ∀ e ∈ certRowsW_12_45_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_12_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 269), (12, 6, 1, 269), (12, 6, 2, 269), (12, 6, 3, 269), (12, 6, 4, 269),
   (12, 6, 5, 182)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_45_16_c2_pass :
    ∀ e ∈ certRowsW_12_45_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_12_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 221), (12, 7, 1, 221), (12, 7, 2, 221), (12, 7, 3, 221), (12, 7, 4, 221),
   (12, 7, 5, 221), (12, 7, 6, 141)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_45_16_c3_pass :
    ∀ e ∈ certRowsW_12_45_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_12_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 168), (12, 8, 1, 168), (12, 8, 2, 168), (12, 8, 3, 168), (12, 8, 4, 168),
   (12, 8, 5, 168), (12, 8, 6, 168), (12, 8, 7, 93)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_45_16_c4_pass :
    ∀ e ∈ certRowsW_12_45_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_12_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 113), (12, 9, 1, 113), (12, 9, 2, 113), (12, 9, 3, 113), (12, 9, 4, 113),
   (12, 9, 5, 113), (12, 9, 6, 113), (12, 9, 7, 88), (12, 9, 8, 40)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_45_16_c5_pass :
    ∀ e ∈ certRowsW_12_45_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_12_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 3, 42), (12, 10, 4, 39), (12, 10, 6, 30), (12, 10, 8, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_45_16_c6_pass :
    ∀ e ∈ certRowsW_12_45_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_12_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 339), (12, 4, 1, 339), (12, 4, 2, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_47_16_c0_pass :
    ∀ e ∈ certRowsW_12_47_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_12_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 309), (12, 5, 1, 309), (12, 5, 2, 309), (12, 5, 3, 309), (12, 5, 4, 211)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_47_16_c1_pass :
    ∀ e ∈ certRowsW_12_47_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_12_47_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 268), (12, 6, 1, 268), (12, 6, 2, 268), (12, 6, 3, 268), (12, 6, 4, 268),
   (12, 6, 5, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_47_16_c2_pass :
    ∀ e ∈ certRowsW_12_47_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_47_16_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_12_47_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 220), (12, 7, 1, 220), (12, 7, 2, 220), (12, 7, 3, 220), (12, 7, 4, 220),
   (12, 7, 5, 220), (12, 7, 6, 140)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_47_16_c3_pass :
    ∀ e ∈ certRowsW_12_47_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_47_16_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_12_47_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 167), (12, 8, 1, 167), (12, 8, 2, 167), (12, 8, 3, 167), (12, 8, 4, 167),
   (12, 8, 5, 167), (12, 8, 6, 167), (12, 8, 7, 92)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_47_16_c4_pass :
    ∀ e ∈ certRowsW_12_47_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_47_16_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_12_47_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 112), (12, 9, 1, 112), (12, 9, 2, 112), (12, 9, 3, 112), (12, 9, 4, 112),
   (12, 9, 5, 112), (12, 9, 6, 112), (12, 9, 7, 87), (12, 9, 8, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_47_16_c5_pass :
    ∀ e ∈ certRowsW_12_47_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_47_16_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_12_47_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 2, 43), (12, 10, 3, 41), (12, 10, 4, 38), (12, 10, 5, 35), (12, 10, 6, 29),
   (12, 10, 7, 22), (12, 10, 8, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_47_16_c6_pass :
    ∀ e ∈ certRowsW_12_47_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_47_16_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_12_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 304), (12, 5, 1, 304), (12, 5, 2, 304), (12, 5, 3, 304)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_27_8_c0_pass :
    ∀ e ∈ certRowsW_12_27_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_12_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 264), (12, 6, 1, 264), (12, 6, 2, 264), (12, 6, 3, 264), (12, 6, 4, 264),
   (12, 6, 5, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_27_8_c1_pass :
    ∀ e ∈ certRowsW_12_27_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_12_27_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 216), (12, 7, 1, 216), (12, 7, 2, 216), (12, 7, 3, 216), (12, 7, 4, 216),
   (12, 7, 5, 216), (12, 7, 6, 136)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_27_8_c2_pass :
    ∀ e ∈ certRowsW_12_27_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_27_8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_12_27_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 163), (12, 8, 1, 163), (12, 8, 2, 163), (12, 8, 3, 163), (12, 8, 4, 163),
   (12, 8, 5, 163), (12, 8, 6, 163), (12, 8, 7, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_27_8_c3_pass :
    ∀ e ∈ certRowsW_12_27_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_27_8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_12_27_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 109), (12, 9, 1, 109), (12, 9, 2, 109), (12, 9, 3, 109), (12, 9, 4, 109),
   (12, 9, 5, 109), (12, 9, 6, 109), (12, 9, 7, 84), (12, 9, 8, 35)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_27_8_c4_pass :
    ∀ e ∈ certRowsW_12_27_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_27_8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_12_27_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 1, 43), (12, 10, 2, 41), (12, 10, 3, 39), (12, 10, 4, 36), (12, 10, 5, 32),
   (12, 10, 6, 27), (12, 10, 7, 19), (12, 10, 8, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_27_8_c5_pass :
    ∀ e ∈ certRowsW_12_27_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_27_8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_12_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c0_pass :
    ∀ e ∈ certRowsW_12_6_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 2, 0, 369), (12, 2, 1, 224)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c1_pass :
    ∀ e ∈ certRowsW_12_6_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 361), (12, 3, 1, 361), (12, 3, 2, 241)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c2_pass :
    ∀ e ∈ certRowsW_12_6_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 337), (12, 4, 1, 337), (12, 4, 2, 337), (12, 4, 3, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c3_pass :
    ∀ e ∈ certRowsW_12_6_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c3 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 301), (12, 5, 1, 301), (12, 5, 2, 301), (12, 5, 3, 301), (12, 5, 4, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c4_pass :
    ∀ e ∈ certRowsW_12_6_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c4 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 256), (12, 6, 1, 256), (12, 6, 2, 256), (12, 6, 3, 256), (12, 6, 4, 256),
   (12, 6, 5, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c5_pass :
    ∀ e ∈ certRowsW_12_6_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c5 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 207), (12, 7, 1, 207), (12, 7, 2, 207), (12, 7, 3, 207), (12, 7, 4, 207),
   (12, 7, 5, 207), (12, 7, 6, 128)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c6_pass :
    ∀ e ∈ certRowsW_12_6_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c6 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 154), (12, 8, 1, 154), (12, 8, 2, 154), (12, 8, 3, 154), (12, 8, 4, 154),
   (12, 8, 5, 154), (12, 8, 6, 154), (12, 8, 7, 79)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c7_pass :
    ∀ e ∈ certRowsW_12_6_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c7 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 101), (12, 9, 1, 101), (12, 9, 2, 101), (12, 9, 3, 101), (12, 9, 4, 101),
   (12, 9, 5, 101), (12, 9, 6, 101), (12, 9, 7, 77), (12, 9, 8, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c8_pass :
    ∀ e ∈ certRowsW_12_6_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c8 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 0, 40), (12, 10, 1, 38), (12, 10, 2, 36), (12, 10, 3, 34), (12, 10, 4, 31),
   (12, 10, 5, 27), (12, 10, 6, 21), (12, 10, 7, 13), (12, 10, 8, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_12_6_1_c9_pass :
    ∀ e ∈ certRowsW_12_6_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c9 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certTableW_12 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((13 : ℚ) / 8, certRowsW_12_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_12_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_12_13_8_c2),
  ((13 : ℚ) / 8, certRowsW_12_13_8_c3),
  ((13 : ℚ) / 8, certRowsW_12_13_8_c4),
  ((13 : ℚ) / 8, certRowsW_12_13_8_c5),
  ((13 : ℚ) / 8, certRowsW_12_13_8_c6),
  ((13 : ℚ) / 8, certRowsW_12_13_8_c7),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c0),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c1),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c2),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c3),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c4),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c5),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c6),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c7),
  ((31 : ℚ) / 16, certRowsW_12_31_16_c8),
  ((35 : ℚ) / 16, certRowsW_12_35_16_c0),
  ((35 : ℚ) / 16, certRowsW_12_35_16_c1),
  ((35 : ℚ) / 16, certRowsW_12_35_16_c2),
  ((35 : ℚ) / 16, certRowsW_12_35_16_c3),
  ((35 : ℚ) / 16, certRowsW_12_35_16_c4),
  ((35 : ℚ) / 16, certRowsW_12_35_16_c5),
  ((35 : ℚ) / 16, certRowsW_12_35_16_c6),
  ((35 : ℚ) / 16, certRowsW_12_35_16_c7),
  ((37 : ℚ) / 16, certRowsW_12_37_16_c0),
  ((37 : ℚ) / 16, certRowsW_12_37_16_c1),
  ((37 : ℚ) / 16, certRowsW_12_37_16_c2),
  ((37 : ℚ) / 16, certRowsW_12_37_16_c3),
  ((37 : ℚ) / 16, certRowsW_12_37_16_c4),
  ((37 : ℚ) / 16, certRowsW_12_37_16_c5),
  ((37 : ℚ) / 16, certRowsW_12_37_16_c6),
  ((37 : ℚ) / 16, certRowsW_12_37_16_c7),
  ((39 : ℚ) / 16, certRowsW_12_39_16_c0),
  ((39 : ℚ) / 16, certRowsW_12_39_16_c1),
  ((39 : ℚ) / 16, certRowsW_12_39_16_c2),
  ((39 : ℚ) / 16, certRowsW_12_39_16_c3),
  ((39 : ℚ) / 16, certRowsW_12_39_16_c4),
  ((39 : ℚ) / 16, certRowsW_12_39_16_c5),
  ((39 : ℚ) / 16, certRowsW_12_39_16_c6),
  ((21 : ℚ) / 8, certRowsW_12_21_8_c0),
  ((21 : ℚ) / 8, certRowsW_12_21_8_c1),
  ((21 : ℚ) / 8, certRowsW_12_21_8_c2),
  ((21 : ℚ) / 8, certRowsW_12_21_8_c3),
  ((21 : ℚ) / 8, certRowsW_12_21_8_c4),
  ((21 : ℚ) / 8, certRowsW_12_21_8_c5),
  ((21 : ℚ) / 8, certRowsW_12_21_8_c6),
  ((21 : ℚ) / 8, certRowsW_12_21_8_c7),
  ((43 : ℚ) / 16, certRowsW_12_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_12_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_12_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_12_43_16_c3),
  ((43 : ℚ) / 16, certRowsW_12_43_16_c4),
  ((43 : ℚ) / 16, certRowsW_12_43_16_c5),
  ((43 : ℚ) / 16, certRowsW_12_43_16_c6),
  ((11 : ℚ) / 4, certRowsW_12_11_4_c0),
  ((11 : ℚ) / 4, certRowsW_12_11_4_c1),
  ((11 : ℚ) / 4, certRowsW_12_11_4_c2),
  ((11 : ℚ) / 4, certRowsW_12_11_4_c3),
  ((11 : ℚ) / 4, certRowsW_12_11_4_c4),
  ((11 : ℚ) / 4, certRowsW_12_11_4_c5),
  ((11 : ℚ) / 4, certRowsW_12_11_4_c6),
  ((45 : ℚ) / 16, certRowsW_12_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_12_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_12_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_12_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_12_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_12_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_12_45_16_c6),
  ((47 : ℚ) / 16, certRowsW_12_47_16_c0),
  ((47 : ℚ) / 16, certRowsW_12_47_16_c1),
  ((47 : ℚ) / 16, certRowsW_12_47_16_c2),
  ((47 : ℚ) / 16, certRowsW_12_47_16_c3),
  ((47 : ℚ) / 16, certRowsW_12_47_16_c4),
  ((47 : ℚ) / 16, certRowsW_12_47_16_c5),
  ((47 : ℚ) / 16, certRowsW_12_47_16_c6),
  ((27 : ℚ) / 8, certRowsW_12_27_8_c0),
  ((27 : ℚ) / 8, certRowsW_12_27_8_c1),
  ((27 : ℚ) / 8, certRowsW_12_27_8_c2),
  ((27 : ℚ) / 8, certRowsW_12_27_8_c3),
  ((27 : ℚ) / 8, certRowsW_12_27_8_c4),
  ((27 : ℚ) / 8, certRowsW_12_27_8_c5),
  ((6 : ℚ), certRowsW_12_6_1_c0),
  ((6 : ℚ), certRowsW_12_6_1_c1),
  ((6 : ℚ), certRowsW_12_6_1_c2),
  ((6 : ℚ), certRowsW_12_6_1_c3),
  ((6 : ℚ), certRowsW_12_6_1_c4),
  ((6 : ℚ), certRowsW_12_6_1_c5),
  ((6 : ℚ), certRowsW_12_6_1_c6),
  ((6 : ℚ), certRowsW_12_6_1_c7),
  ((6 : ℚ), certRowsW_12_6_1_c8),
  ((6 : ℚ), certRowsW_12_6_1_c9)
]

theorem certTableW_12_pass :
    ∀ p ∈ certTableW_12, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  simp only [certTableW_12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_12_13_8_c0_pass e he
  · exact certRowsW_12_13_8_c1_pass e he
  · exact certRowsW_12_13_8_c2_pass e he
  · exact certRowsW_12_13_8_c3_pass e he
  · exact certRowsW_12_13_8_c4_pass e he
  · exact certRowsW_12_13_8_c5_pass e he
  · exact certRowsW_12_13_8_c6_pass e he
  · exact certRowsW_12_13_8_c7_pass e he
  · exact certRowsW_12_31_16_c0_pass e he
  · exact certRowsW_12_31_16_c1_pass e he
  · exact certRowsW_12_31_16_c2_pass e he
  · exact certRowsW_12_31_16_c3_pass e he
  · exact certRowsW_12_31_16_c4_pass e he
  · exact certRowsW_12_31_16_c5_pass e he
  · exact certRowsW_12_31_16_c6_pass e he
  · exact certRowsW_12_31_16_c7_pass e he
  · exact certRowsW_12_31_16_c8_pass e he
  · exact certRowsW_12_35_16_c0_pass e he
  · exact certRowsW_12_35_16_c1_pass e he
  · exact certRowsW_12_35_16_c2_pass e he
  · exact certRowsW_12_35_16_c3_pass e he
  · exact certRowsW_12_35_16_c4_pass e he
  · exact certRowsW_12_35_16_c5_pass e he
  · exact certRowsW_12_35_16_c6_pass e he
  · exact certRowsW_12_35_16_c7_pass e he
  · exact certRowsW_12_37_16_c0_pass e he
  · exact certRowsW_12_37_16_c1_pass e he
  · exact certRowsW_12_37_16_c2_pass e he
  · exact certRowsW_12_37_16_c3_pass e he
  · exact certRowsW_12_37_16_c4_pass e he
  · exact certRowsW_12_37_16_c5_pass e he
  · exact certRowsW_12_37_16_c6_pass e he
  · exact certRowsW_12_37_16_c7_pass e he
  · exact certRowsW_12_39_16_c0_pass e he
  · exact certRowsW_12_39_16_c1_pass e he
  · exact certRowsW_12_39_16_c2_pass e he
  · exact certRowsW_12_39_16_c3_pass e he
  · exact certRowsW_12_39_16_c4_pass e he
  · exact certRowsW_12_39_16_c5_pass e he
  · exact certRowsW_12_39_16_c6_pass e he
  · exact certRowsW_12_21_8_c0_pass e he
  · exact certRowsW_12_21_8_c1_pass e he
  · exact certRowsW_12_21_8_c2_pass e he
  · exact certRowsW_12_21_8_c3_pass e he
  · exact certRowsW_12_21_8_c4_pass e he
  · exact certRowsW_12_21_8_c5_pass e he
  · exact certRowsW_12_21_8_c6_pass e he
  · exact certRowsW_12_21_8_c7_pass e he
  · exact certRowsW_12_43_16_c0_pass e he
  · exact certRowsW_12_43_16_c1_pass e he
  · exact certRowsW_12_43_16_c2_pass e he
  · exact certRowsW_12_43_16_c3_pass e he
  · exact certRowsW_12_43_16_c4_pass e he
  · exact certRowsW_12_43_16_c5_pass e he
  · exact certRowsW_12_43_16_c6_pass e he
  · exact certRowsW_12_11_4_c0_pass e he
  · exact certRowsW_12_11_4_c1_pass e he
  · exact certRowsW_12_11_4_c2_pass e he
  · exact certRowsW_12_11_4_c3_pass e he
  · exact certRowsW_12_11_4_c4_pass e he
  · exact certRowsW_12_11_4_c5_pass e he
  · exact certRowsW_12_11_4_c6_pass e he
  · exact certRowsW_12_45_16_c0_pass e he
  · exact certRowsW_12_45_16_c1_pass e he
  · exact certRowsW_12_45_16_c2_pass e he
  · exact certRowsW_12_45_16_c3_pass e he
  · exact certRowsW_12_45_16_c4_pass e he
  · exact certRowsW_12_45_16_c5_pass e he
  · exact certRowsW_12_45_16_c6_pass e he
  · exact certRowsW_12_47_16_c0_pass e he
  · exact certRowsW_12_47_16_c1_pass e he
  · exact certRowsW_12_47_16_c2_pass e he
  · exact certRowsW_12_47_16_c3_pass e he
  · exact certRowsW_12_47_16_c4_pass e he
  · exact certRowsW_12_47_16_c5_pass e he
  · exact certRowsW_12_47_16_c6_pass e he
  · exact certRowsW_12_27_8_c0_pass e he
  · exact certRowsW_12_27_8_c1_pass e he
  · exact certRowsW_12_27_8_c2_pass e he
  · exact certRowsW_12_27_8_c3_pass e he
  · exact certRowsW_12_27_8_c4_pass e he
  · exact certRowsW_12_27_8_c5_pass e he
  · exact certRowsW_12_6_1_c0_pass e he
  · exact certRowsW_12_6_1_c1_pass e he
  · exact certRowsW_12_6_1_c2_pass e he
  · exact certRowsW_12_6_1_c3_pass e he
  · exact certRowsW_12_6_1_c4_pass e he
  · exact certRowsW_12_6_1_c5_pass e he
  · exact certRowsW_12_6_1_c6_pass e he
  · exact certRowsW_12_6_1_c7_pass e he
  · exact certRowsW_12_6_1_c8_pass e he
  · exact certRowsW_12_6_1_c9_pass e he

/-! ## Per-Slice Tables (`n = 12`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 13/8`, `M = 512`. -/
def tableRppW_12_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 370), (12, 2, 1, 224), (12, 3, 0, 374), (12, 3, 1, 374),
   (12, 3, 2, 242), (12, 4, 0, 359), (12, 4, 1, 359), (12, 4, 2, 359), (12, 4, 3, 246),
   (12, 5, 0, 329), (12, 5, 1, 329), (12, 5, 2, 329), (12, 5, 3, 329), (12, 5, 4, 231),
   (12, 6, 0, 288), (12, 6, 1, 288), (12, 6, 2, 288), (12, 6, 3, 288), (12, 6, 4, 288),
   (12, 6, 5, 201), (12, 7, 0, 238), (12, 7, 1, 238), (12, 7, 2, 238), (12, 7, 3, 238),
   (12, 7, 4, 238), (12, 7, 5, 238), (12, 7, 6, 160), (12, 8, 0, 183), (12, 8, 1, 183),
   (12, 8, 2, 183), (12, 8, 3, 183), (12, 8, 4, 183), (12, 8, 5, 183), (12, 8, 6, 183),
   (12, 8, 7, 110), (12, 9, 0, 125), (12, 9, 1, 125), (12, 9, 2, 125), (12, 9, 3, 125),
   (12, 9, 4, 125), (12, 9, 5, 125), (12, 9, 6, 125), (12, 9, 7, 102), (12, 9, 8, 55),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 43), (12, 10, 4, 43),
   (12, 10, 5, 43), (12, 10, 6, 41), (12, 10, 7, 33), (12, 10, 8, 21)]

theorem tableRppW_12_13_8_pass :
    ∀ e ∈ tableRppW_12_13_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 31/16`, `M = 512`. -/
def tableRppW_12_31_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 370), (12, 2, 1, 224), (12, 3, 0, 368), (12, 3, 1, 368),
   (12, 3, 2, 242), (12, 4, 0, 353), (12, 4, 1, 353), (12, 4, 2, 353), (12, 4, 3, 240),
   (12, 5, 0, 323), (12, 5, 1, 323), (12, 5, 2, 323), (12, 5, 3, 323), (12, 5, 4, 225),
   (12, 6, 0, 282), (12, 6, 1, 282), (12, 6, 2, 282), (12, 6, 3, 282), (12, 6, 4, 282),
   (12, 6, 5, 195), (12, 7, 0, 232), (12, 7, 1, 232), (12, 7, 2, 232), (12, 7, 3, 232),
   (12, 7, 4, 232), (12, 7, 5, 232), (12, 7, 6, 154), (12, 8, 0, 178), (12, 8, 1, 178),
   (12, 8, 2, 178), (12, 8, 3, 178), (12, 8, 4, 178), (12, 8, 5, 178), (12, 8, 6, 178),
   (12, 8, 7, 104), (12, 9, 0, 121), (12, 9, 1, 121), (12, 9, 2, 121), (12, 9, 3, 121),
   (12, 9, 4, 121), (12, 9, 5, 121), (12, 9, 6, 121), (12, 9, 7, 97), (12, 9, 8, 50),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 43), (12, 10, 4, 43),
   (12, 10, 5, 42), (12, 10, 6, 37), (12, 10, 7, 30), (12, 10, 8, 17)]

theorem tableRppW_12_31_16_pass :
    ∀ e ∈ tableRppW_12_31_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 35/16`, `M = 512`. -/
def tableRppW_12_35_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 364), (12, 3, 1, 364),
   (12, 3, 2, 241), (12, 4, 0, 349), (12, 4, 1, 349), (12, 4, 2, 349), (12, 4, 3, 236),
   (12, 5, 0, 319), (12, 5, 1, 319), (12, 5, 2, 319), (12, 5, 3, 319), (12, 5, 4, 221),
   (12, 6, 0, 278), (12, 6, 1, 278), (12, 6, 2, 278), (12, 6, 3, 278), (12, 6, 4, 278),
   (12, 6, 5, 191), (12, 7, 0, 229), (12, 7, 1, 229), (12, 7, 2, 229), (12, 7, 3, 229),
   (12, 7, 4, 229), (12, 7, 5, 229), (12, 7, 6, 150), (12, 8, 0, 174), (12, 8, 1, 174),
   (12, 8, 2, 174), (12, 8, 3, 174), (12, 8, 4, 174), (12, 8, 5, 174), (12, 8, 6, 174),
   (12, 8, 7, 101), (12, 9, 0, 118), (12, 9, 1, 118), (12, 9, 2, 118), (12, 9, 3, 118),
   (12, 9, 4, 118), (12, 9, 5, 118), (12, 9, 6, 118), (12, 9, 7, 94), (12, 9, 8, 46),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 43), (12, 10, 4, 43),
   (12, 10, 5, 40), (12, 10, 6, 35), (12, 10, 7, 27), (12, 10, 8, 15)]

theorem tableRppW_12_35_16_pass :
    ∀ e ∈ tableRppW_12_35_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((35 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 37/16`, `M = 512`. -/
def tableRppW_12_37_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 363), (12, 3, 1, 363),
   (12, 3, 2, 241), (12, 4, 0, 347), (12, 4, 1, 347), (12, 4, 2, 347), (12, 4, 3, 235),
   (12, 5, 0, 317), (12, 5, 1, 317), (12, 5, 2, 317), (12, 5, 3, 317), (12, 5, 4, 219),
   (12, 6, 0, 276), (12, 6, 1, 276), (12, 6, 2, 276), (12, 6, 3, 276), (12, 6, 4, 276),
   (12, 6, 5, 189), (12, 7, 0, 227), (12, 7, 1, 227), (12, 7, 2, 227), (12, 7, 3, 227),
   (12, 7, 4, 227), (12, 7, 5, 227), (12, 7, 6, 148), (12, 8, 0, 173), (12, 8, 1, 173),
   (12, 8, 2, 173), (12, 8, 3, 173), (12, 8, 4, 173), (12, 8, 5, 173), (12, 8, 6, 173),
   (12, 8, 7, 99), (12, 9, 0, 117), (12, 9, 1, 117), (12, 9, 2, 117), (12, 9, 3, 117),
   (12, 9, 4, 117), (12, 9, 5, 117), (12, 9, 6, 117), (12, 9, 7, 93), (12, 9, 8, 45),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 43), (12, 10, 4, 42),
   (12, 10, 5, 39), (12, 10, 6, 34), (12, 10, 7, 26), (12, 10, 8, 14)]

theorem tableRppW_12_37_16_pass :
    ∀ e ∈ tableRppW_12_37_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((37 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 39/16`, `M = 512`. -/
def tableRppW_12_39_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 362), (12, 3, 1, 362),
   (12, 3, 2, 241), (12, 4, 0, 345), (12, 4, 1, 345), (12, 4, 2, 345), (12, 4, 3, 234),
   (12, 5, 0, 315), (12, 5, 1, 315), (12, 5, 2, 315), (12, 5, 3, 315), (12, 5, 4, 217),
   (12, 6, 0, 274), (12, 6, 1, 274), (12, 6, 2, 274), (12, 6, 3, 274), (12, 6, 4, 274),
   (12, 6, 5, 187), (12, 7, 0, 225), (12, 7, 1, 225), (12, 7, 2, 225), (12, 7, 3, 225),
   (12, 7, 4, 225), (12, 7, 5, 225), (12, 7, 6, 146), (12, 8, 0, 171), (12, 8, 1, 171),
   (12, 8, 2, 171), (12, 8, 3, 171), (12, 8, 4, 171), (12, 8, 5, 171), (12, 8, 6, 171),
   (12, 8, 7, 97), (12, 9, 0, 116), (12, 9, 1, 116), (12, 9, 2, 116), (12, 9, 3, 116),
   (12, 9, 4, 116), (12, 9, 5, 116), (12, 9, 6, 116), (12, 9, 7, 92), (12, 9, 8, 43),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 43), (12, 10, 4, 41),
   (12, 10, 5, 38), (12, 10, 6, 33), (12, 10, 7, 25), (12, 10, 8, 13)]

theorem tableRppW_12_39_16_pass :
    ∀ e ∈ tableRppW_12_39_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 21/8`, `M = 512`. -/
def tableRppW_12_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 362), (12, 3, 1, 362),
   (12, 3, 2, 241), (12, 4, 0, 343), (12, 4, 1, 343), (12, 4, 2, 343), (12, 4, 3, 234),
   (12, 5, 0, 313), (12, 5, 1, 313), (12, 5, 2, 313), (12, 5, 3, 313), (12, 5, 4, 215),
   (12, 6, 0, 272), (12, 6, 1, 272), (12, 6, 2, 272), (12, 6, 3, 272), (12, 6, 4, 272),
   (12, 6, 5, 185), (12, 7, 0, 223), (12, 7, 1, 223), (12, 7, 2, 223), (12, 7, 3, 223),
   (12, 7, 4, 223), (12, 7, 5, 223), (12, 7, 6, 144), (12, 8, 0, 169), (12, 8, 1, 169),
   (12, 8, 2, 169), (12, 8, 3, 169), (12, 8, 4, 169), (12, 8, 5, 169), (12, 8, 6, 169),
   (12, 8, 7, 95), (12, 9, 0, 114), (12, 9, 1, 114), (12, 9, 2, 114), (12, 9, 3, 114),
   (12, 9, 4, 114), (12, 9, 5, 114), (12, 9, 6, 114), (12, 9, 7, 90), (12, 9, 8, 41),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 43), (12, 10, 4, 40),
   (12, 10, 5, 36), (12, 10, 6, 31), (12, 10, 7, 24), (12, 10, 8, 11)]

theorem tableRppW_12_21_8_pass :
    ∀ e ∈ tableRppW_12_21_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 43/16`, `M = 512`. -/
def tableRppW_12_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 361), (12, 3, 1, 361),
   (12, 3, 2, 241), (12, 4, 0, 342), (12, 4, 1, 342), (12, 4, 2, 342), (12, 4, 3, 233),
   (12, 5, 0, 312), (12, 5, 1, 312), (12, 5, 2, 312), (12, 5, 3, 312), (12, 5, 4, 214),
   (12, 6, 0, 271), (12, 6, 1, 271), (12, 6, 2, 271), (12, 6, 3, 271), (12, 6, 4, 271),
   (12, 6, 5, 184), (12, 7, 0, 222), (12, 7, 1, 222), (12, 7, 2, 222), (12, 7, 3, 222),
   (12, 7, 4, 222), (12, 7, 5, 222), (12, 7, 6, 143), (12, 8, 0, 169), (12, 8, 1, 169),
   (12, 8, 2, 169), (12, 8, 3, 169), (12, 8, 4, 169), (12, 8, 5, 169), (12, 8, 6, 169),
   (12, 8, 7, 94), (12, 9, 0, 114), (12, 9, 1, 114), (12, 9, 2, 114), (12, 9, 3, 114),
   (12, 9, 4, 114), (12, 9, 5, 114), (12, 9, 6, 114), (12, 9, 7, 89), (12, 9, 8, 41),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 43), (12, 10, 4, 40),
   (12, 10, 5, 36), (12, 10, 6, 31), (12, 10, 7, 23), (12, 10, 8, 11)]

theorem tableRppW_12_43_16_pass :
    ∀ e ∈ tableRppW_12_43_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 11/4`, `M = 512`. -/
def tableRppW_12_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 361), (12, 3, 1, 361),
   (12, 3, 2, 241), (12, 4, 0, 341), (12, 4, 1, 341), (12, 4, 2, 341), (12, 4, 3, 233),
   (12, 5, 0, 311), (12, 5, 1, 311), (12, 5, 2, 311), (12, 5, 3, 311), (12, 5, 4, 213),
   (12, 6, 0, 270), (12, 6, 1, 270), (12, 6, 2, 270), (12, 6, 3, 270), (12, 6, 4, 270),
   (12, 6, 5, 183), (12, 7, 0, 222), (12, 7, 1, 222), (12, 7, 2, 222), (12, 7, 3, 222),
   (12, 7, 4, 222), (12, 7, 5, 222), (12, 7, 6, 142), (12, 8, 0, 168), (12, 8, 1, 168),
   (12, 8, 2, 168), (12, 8, 3, 168), (12, 8, 4, 168), (12, 8, 5, 168), (12, 8, 6, 168),
   (12, 8, 7, 94), (12, 9, 0, 113), (12, 9, 1, 113), (12, 9, 2, 113), (12, 9, 3, 113),
   (12, 9, 4, 113), (12, 9, 5, 113), (12, 9, 6, 113), (12, 9, 7, 89), (12, 9, 8, 40),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 42), (12, 10, 4, 39),
   (12, 10, 5, 36), (12, 10, 6, 30), (12, 10, 7, 23), (12, 10, 8, 10)]

theorem tableRppW_12_11_4_pass :
    ∀ e ∈ tableRppW_12_11_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 45/16`, `M = 512`. -/
def tableRppW_12_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 361), (12, 3, 1, 361),
   (12, 3, 2, 241), (12, 4, 0, 340), (12, 4, 1, 340), (12, 4, 2, 340), (12, 4, 3, 233),
   (12, 5, 0, 310), (12, 5, 1, 310), (12, 5, 2, 310), (12, 5, 3, 310), (12, 5, 4, 212),
   (12, 6, 0, 269), (12, 6, 1, 269), (12, 6, 2, 269), (12, 6, 3, 269), (12, 6, 4, 269),
   (12, 6, 5, 182), (12, 7, 0, 221), (12, 7, 1, 221), (12, 7, 2, 221), (12, 7, 3, 221),
   (12, 7, 4, 221), (12, 7, 5, 221), (12, 7, 6, 141), (12, 8, 0, 168), (12, 8, 1, 168),
   (12, 8, 2, 168), (12, 8, 3, 168), (12, 8, 4, 168), (12, 8, 5, 168), (12, 8, 6, 168),
   (12, 8, 7, 93), (12, 9, 0, 113), (12, 9, 1, 113), (12, 9, 2, 113), (12, 9, 3, 113),
   (12, 9, 4, 113), (12, 9, 5, 113), (12, 9, 6, 113), (12, 9, 7, 88), (12, 9, 8, 40),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 42), (12, 10, 4, 39),
   (12, 10, 5, 35), (12, 10, 6, 30), (12, 10, 7, 22), (12, 10, 8, 10)]

theorem tableRppW_12_45_16_pass :
    ∀ e ∈ tableRppW_12_45_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 47/16`, `M = 512`. -/
def tableRppW_12_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 361), (12, 3, 1, 361),
   (12, 3, 2, 241), (12, 4, 0, 339), (12, 4, 1, 339), (12, 4, 2, 339), (12, 4, 3, 233),
   (12, 5, 0, 309), (12, 5, 1, 309), (12, 5, 2, 309), (12, 5, 3, 309), (12, 5, 4, 211),
   (12, 6, 0, 268), (12, 6, 1, 268), (12, 6, 2, 268), (12, 6, 3, 268), (12, 6, 4, 268),
   (12, 6, 5, 181), (12, 7, 0, 220), (12, 7, 1, 220), (12, 7, 2, 220), (12, 7, 3, 220),
   (12, 7, 4, 220), (12, 7, 5, 220), (12, 7, 6, 140), (12, 8, 0, 167), (12, 8, 1, 167),
   (12, 8, 2, 167), (12, 8, 3, 167), (12, 8, 4, 167), (12, 8, 5, 167), (12, 8, 6, 167),
   (12, 8, 7, 92), (12, 9, 0, 112), (12, 9, 1, 112), (12, 9, 2, 112), (12, 9, 3, 112),
   (12, 9, 4, 112), (12, 9, 5, 112), (12, 9, 6, 112), (12, 9, 7, 87), (12, 9, 8, 39),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 43), (12, 10, 3, 41), (12, 10, 4, 38),
   (12, 10, 5, 35), (12, 10, 6, 29), (12, 10, 7, 22), (12, 10, 8, 9)]

theorem tableRppW_12_47_16_pass :
    ∀ e ∈ tableRppW_12_47_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 27/8`, `M = 512`. -/
def tableRppW_12_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 361), (12, 3, 1, 361),
   (12, 3, 2, 241), (12, 4, 0, 337), (12, 4, 1, 337), (12, 4, 2, 337), (12, 4, 3, 233),
   (12, 5, 0, 304), (12, 5, 1, 304), (12, 5, 2, 304), (12, 5, 3, 304), (12, 5, 4, 209),
   (12, 6, 0, 264), (12, 6, 1, 264), (12, 6, 2, 264), (12, 6, 3, 264), (12, 6, 4, 264),
   (12, 6, 5, 176), (12, 7, 0, 216), (12, 7, 1, 216), (12, 7, 2, 216), (12, 7, 3, 216),
   (12, 7, 4, 216), (12, 7, 5, 216), (12, 7, 6, 136), (12, 8, 0, 163), (12, 8, 1, 163),
   (12, 8, 2, 163), (12, 8, 3, 163), (12, 8, 4, 163), (12, 8, 5, 163), (12, 8, 6, 163),
   (12, 8, 7, 88), (12, 9, 0, 109), (12, 9, 1, 109), (12, 9, 2, 109), (12, 9, 3, 109),
   (12, 9, 4, 109), (12, 9, 5, 109), (12, 9, 6, 109), (12, 9, 7, 84), (12, 9, 8, 35),
   (12, 10, 0, 40), (12, 10, 1, 43), (12, 10, 2, 41), (12, 10, 3, 39), (12, 10, 4, 36),
   (12, 10, 5, 32), (12, 10, 6, 27), (12, 10, 7, 19), (12, 10, 8, 7)]

theorem tableRppW_12_27_8_pass :
    ∀ e ∈ tableRppW_12_27_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 12`, `W_hi = 6/1`, `M = 512`. -/
def tableRppW_12_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 154), (12, 2, 0, 369), (12, 2, 1, 224), (12, 3, 0, 361), (12, 3, 1, 361),
   (12, 3, 2, 241), (12, 4, 0, 337), (12, 4, 1, 337), (12, 4, 2, 337), (12, 4, 3, 233),
   (12, 5, 0, 301), (12, 5, 1, 301), (12, 5, 2, 301), (12, 5, 3, 301), (12, 5, 4, 209),
   (12, 6, 0, 256), (12, 6, 1, 256), (12, 6, 2, 256), (12, 6, 3, 256), (12, 6, 4, 256),
   (12, 6, 5, 173), (12, 7, 0, 207), (12, 7, 1, 207), (12, 7, 2, 207), (12, 7, 3, 207),
   (12, 7, 4, 207), (12, 7, 5, 207), (12, 7, 6, 128), (12, 8, 0, 154), (12, 8, 1, 154),
   (12, 8, 2, 154), (12, 8, 3, 154), (12, 8, 4, 154), (12, 8, 5, 154), (12, 8, 6, 154),
   (12, 8, 7, 79), (12, 9, 0, 101), (12, 9, 1, 101), (12, 9, 2, 101), (12, 9, 3, 101),
   (12, 9, 4, 101), (12, 9, 5, 101), (12, 9, 6, 101), (12, 9, 7, 77), (12, 9, 8, 26),
   (12, 10, 0, 40), (12, 10, 1, 38), (12, 10, 2, 36), (12, 10, 3, 34), (12, 10, 4, 31),
   (12, 10, 5, 27), (12, 10, 6, 21), (12, 10, 7, 13), (12, 10, 8, 0)]

theorem tableRppW_12_6_1_pass :
    ∀ e ∈ tableRppW_12_6_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((6 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 13`) -/

def certRowsW_13_21_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 2, 0, 405)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c0_pass :
    ∀ e ∈ certRowsW_13_21_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 419), (13, 3, 1, 419), (13, 3, 2, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c1_pass :
    ∀ e ∈ certRowsW_13_21_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 411), (13, 4, 1, 411), (13, 4, 2, 411), (13, 4, 3, 291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c2_pass :
    ∀ e ∈ certRowsW_13_21_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 386), (13, 5, 1, 386), (13, 5, 2, 386), (13, 5, 3, 386), (13, 5, 4, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c3_pass :
    ∀ e ∈ certRowsW_13_21_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 349), (13, 6, 1, 349), (13, 6, 2, 349), (13, 6, 3, 349), (13, 6, 4, 349),
   (13, 6, 5, 258)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c4_pass :
    ∀ e ∈ certRowsW_13_21_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 302), (13, 7, 1, 302), (13, 7, 2, 302), (13, 7, 3, 302), (13, 7, 4, 302),
   (13, 7, 5, 302), (13, 7, 6, 221)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c5_pass :
    ∀ e ∈ certRowsW_13_21_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 248), (13, 8, 1, 248), (13, 8, 2, 248), (13, 8, 3, 248), (13, 8, 4, 248),
   (13, 8, 5, 248), (13, 8, 6, 248), (13, 8, 7, 174)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c6_pass :
    ∀ e ∈ certRowsW_13_21_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 190), (13, 9, 1, 190), (13, 9, 2, 190), (13, 9, 3, 190), (13, 9, 4, 190),
   (13, 9, 5, 190), (13, 9, 6, 190), (13, 9, 7, 190), (13, 9, 8, 120)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c7_pass :
    ∀ e ∈ certRowsW_13_21_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 131), (13, 10, 1, 131), (13, 10, 2, 131), (13, 10, 3, 131), (13, 10, 4, 131),
   (13, 10, 5, 131), (13, 10, 6, 131), (13, 10, 7, 131), (13, 10, 8, 108), (13, 10, 9, 62)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c8_pass :
    ∀ e ∈ certRowsW_13_21_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_21_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 8, 38), (13, 11, 9, 26), (13, 11, 10, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_21_16_c9_pass :
    ∀ e ∈ certRowsW_13_21_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_16_c9 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((21 : ℚ) / 16) by norm_num] at h

def certRowsW_13_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 2, 0, 404)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c0_pass :
    ∀ e ∈ certRowsW_13_11_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 418), (13, 3, 1, 418), (13, 3, 2, 276)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c1_pass :
    ∀ e ∈ certRowsW_13_11_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 409), (13, 4, 1, 409), (13, 4, 2, 409), (13, 4, 3, 290)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c2_pass :
    ∀ e ∈ certRowsW_13_11_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 385), (13, 5, 1, 385), (13, 5, 2, 385), (13, 5, 3, 385), (13, 5, 4, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c3_pass :
    ∀ e ∈ certRowsW_13_11_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 347), (13, 6, 1, 347), (13, 6, 2, 347), (13, 6, 3, 347), (13, 6, 4, 347),
   (13, 6, 5, 257)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c4_pass :
    ∀ e ∈ certRowsW_13_11_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 301), (13, 7, 1, 301), (13, 7, 2, 301), (13, 7, 3, 301), (13, 7, 4, 301),
   (13, 7, 5, 301), (13, 7, 6, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c5_pass :
    ∀ e ∈ certRowsW_13_11_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 247), (13, 8, 1, 247), (13, 8, 2, 247), (13, 8, 3, 247), (13, 8, 4, 247),
   (13, 8, 5, 247), (13, 8, 6, 247), (13, 8, 7, 173)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c6_pass :
    ∀ e ∈ certRowsW_13_11_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 189), (13, 9, 1, 189), (13, 9, 2, 189), (13, 9, 3, 189), (13, 9, 4, 189),
   (13, 9, 5, 189), (13, 9, 6, 189), (13, 9, 7, 189), (13, 9, 8, 119)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c7_pass :
    ∀ e ∈ certRowsW_13_11_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 130), (13, 10, 1, 130), (13, 10, 2, 130), (13, 10, 3, 130), (13, 10, 4, 130),
   (13, 10, 5, 130), (13, 10, 6, 130), (13, 10, 7, 130), (13, 10, 8, 107), (13, 10, 9, 61)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c8_pass :
    ∀ e ∈ certRowsW_13_11_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 8, 36), (13, 11, 9, 25), (13, 11, 10, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_11_8_c9_pass :
    ∀ e ∈ certRowsW_13_11_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_23_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 416), (13, 3, 1, 416)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c0_pass :
    ∀ e ∈ certRowsW_13_23_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_23_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 408), (13, 4, 1, 408), (13, 4, 2, 408), (13, 4, 3, 288)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c1_pass :
    ∀ e ∈ certRowsW_13_23_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_23_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 383), (13, 5, 1, 383), (13, 5, 2, 383), (13, 5, 3, 383), (13, 5, 4, 280)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c2_pass :
    ∀ e ∈ certRowsW_13_23_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c2 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_23_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 346), (13, 6, 1, 346), (13, 6, 2, 346), (13, 6, 3, 346), (13, 6, 4, 346),
   (13, 6, 5, 255)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c3_pass :
    ∀ e ∈ certRowsW_13_23_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c3 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_23_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 299), (13, 7, 1, 299), (13, 7, 2, 299), (13, 7, 3, 299), (13, 7, 4, 299),
   (13, 7, 5, 299), (13, 7, 6, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c4_pass :
    ∀ e ∈ certRowsW_13_23_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c4 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_23_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 246), (13, 8, 1, 246), (13, 8, 2, 246), (13, 8, 3, 246), (13, 8, 4, 246),
   (13, 8, 5, 246), (13, 8, 6, 246), (13, 8, 7, 171)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c5_pass :
    ∀ e ∈ certRowsW_13_23_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c5 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_23_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 188), (13, 9, 1, 188), (13, 9, 2, 188), (13, 9, 3, 188), (13, 9, 4, 188),
   (13, 9, 5, 188), (13, 9, 6, 188), (13, 9, 7, 188), (13, 9, 8, 118)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c6_pass :
    ∀ e ∈ certRowsW_13_23_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c6 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_23_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 128), (13, 10, 1, 128), (13, 10, 2, 128), (13, 10, 3, 128), (13, 10, 4, 128),
   (13, 10, 5, 128), (13, 10, 6, 128), (13, 10, 7, 128), (13, 10, 8, 105), (13, 10, 9, 60)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c7_pass :
    ∀ e ∈ certRowsW_13_23_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c7 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_23_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 9, 24), (13, 11, 10, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_23_16_c8_pass :
    ∀ e ∈ certRowsW_13_23_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_23_16_c8 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((23 : ℚ) / 16) by norm_num] at h

def certRowsW_13_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 2, 0, 403)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c0_pass :
    ∀ e ∈ certRowsW_13_3_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 415), (13, 3, 1, 415), (13, 3, 2, 275)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c1_pass :
    ∀ e ∈ certRowsW_13_3_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 407), (13, 4, 1, 407), (13, 4, 2, 407), (13, 4, 3, 287)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c2_pass :
    ∀ e ∈ certRowsW_13_3_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 382), (13, 5, 1, 382), (13, 5, 2, 382), (13, 5, 3, 382), (13, 5, 4, 279)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c3_pass :
    ∀ e ∈ certRowsW_13_3_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c3 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 345), (13, 6, 1, 345), (13, 6, 2, 345), (13, 6, 3, 345), (13, 6, 4, 345),
   (13, 6, 5, 254)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c4_pass :
    ∀ e ∈ certRowsW_13_3_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c4 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 298), (13, 7, 1, 298), (13, 7, 2, 298), (13, 7, 3, 298), (13, 7, 4, 298),
   (13, 7, 5, 298), (13, 7, 6, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c5_pass :
    ∀ e ∈ certRowsW_13_3_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c5 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 244), (13, 8, 1, 244), (13, 8, 2, 244), (13, 8, 3, 244), (13, 8, 4, 244),
   (13, 8, 5, 244), (13, 8, 6, 244), (13, 8, 7, 170)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c6_pass :
    ∀ e ∈ certRowsW_13_3_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c6 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 187), (13, 9, 1, 187), (13, 9, 2, 187), (13, 9, 3, 187), (13, 9, 4, 187),
   (13, 9, 5, 187), (13, 9, 6, 187), (13, 9, 7, 187), (13, 9, 8, 116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c7_pass :
    ∀ e ∈ certRowsW_13_3_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c7 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 127), (13, 10, 1, 127), (13, 10, 2, 127), (13, 10, 3, 127), (13, 10, 4, 127),
   (13, 10, 5, 127), (13, 10, 6, 127), (13, 10, 7, 127), (13, 10, 8, 104), (13, 10, 9, 59)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c8_pass :
    ∀ e ∈ certRowsW_13_3_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c8 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_3_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 7, 42), (13, 11, 8, 35), (13, 11, 9, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_3_2_c9_pass :
    ∀ e ∈ certRowsW_13_3_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c9 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_25_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 414), (13, 3, 1, 414)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c0_pass :
    ∀ e ∈ certRowsW_13_25_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c0 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_25_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 405), (13, 4, 1, 405), (13, 4, 2, 405), (13, 4, 3, 286)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c1_pass :
    ∀ e ∈ certRowsW_13_25_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c1 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_25_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 380), (13, 5, 1, 380), (13, 5, 2, 380), (13, 5, 3, 380), (13, 5, 4, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c2_pass :
    ∀ e ∈ certRowsW_13_25_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c2 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_25_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 343), (13, 6, 1, 343), (13, 6, 2, 343), (13, 6, 3, 343), (13, 6, 4, 343),
   (13, 6, 5, 252)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c3_pass :
    ∀ e ∈ certRowsW_13_25_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c3 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_25_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 296), (13, 7, 1, 296), (13, 7, 2, 296), (13, 7, 3, 296), (13, 7, 4, 296),
   (13, 7, 5, 296), (13, 7, 6, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c4_pass :
    ∀ e ∈ certRowsW_13_25_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c4 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_25_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 243), (13, 8, 1, 243), (13, 8, 2, 243), (13, 8, 3, 243), (13, 8, 4, 243),
   (13, 8, 5, 243), (13, 8, 6, 243), (13, 8, 7, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c5_pass :
    ∀ e ∈ certRowsW_13_25_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c5 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_25_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 185), (13, 9, 1, 185), (13, 9, 2, 185), (13, 9, 3, 185), (13, 9, 4, 185),
   (13, 9, 5, 185), (13, 9, 6, 185), (13, 9, 7, 185), (13, 9, 8, 115)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c6_pass :
    ∀ e ∈ certRowsW_13_25_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c6 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_25_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 126), (13, 10, 1, 126), (13, 10, 2, 126), (13, 10, 3, 126), (13, 10, 4, 126),
   (13, 10, 5, 126), (13, 10, 6, 126), (13, 10, 7, 126), (13, 10, 8, 103), (13, 10, 9, 57)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c7_pass :
    ∀ e ∈ certRowsW_13_25_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c7 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_25_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 7, 41), (13, 11, 8, 34), (13, 11, 9, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_25_16_c8_pass :
    ∀ e ∈ certRowsW_13_25_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_25_16_c8 (by decide +kernel)
  rwa [show (((25 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((25 : ℚ) / 16) by norm_num] at h

def certRowsW_13_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 412), (13, 3, 1, 412)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c0_pass :
    ∀ e ∈ certRowsW_13_13_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 404), (13, 4, 1, 404), (13, 4, 2, 404), (13, 4, 3, 284)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c1_pass :
    ∀ e ∈ certRowsW_13_13_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 379), (13, 5, 1, 379), (13, 5, 2, 379), (13, 5, 3, 379), (13, 5, 4, 276)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c2_pass :
    ∀ e ∈ certRowsW_13_13_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 342), (13, 6, 1, 342), (13, 6, 2, 342), (13, 6, 3, 342), (13, 6, 4, 342),
   (13, 6, 5, 251)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c3_pass :
    ∀ e ∈ certRowsW_13_13_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 295), (13, 7, 1, 295), (13, 7, 2, 295), (13, 7, 3, 295), (13, 7, 4, 295),
   (13, 7, 5, 295), (13, 7, 6, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c4_pass :
    ∀ e ∈ certRowsW_13_13_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 242), (13, 8, 1, 242), (13, 8, 2, 242), (13, 8, 3, 242), (13, 8, 4, 242),
   (13, 8, 5, 242), (13, 8, 6, 242), (13, 8, 7, 167)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c5_pass :
    ∀ e ∈ certRowsW_13_13_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 184), (13, 9, 1, 184), (13, 9, 2, 184), (13, 9, 3, 184), (13, 9, 4, 184),
   (13, 9, 5, 184), (13, 9, 6, 184), (13, 9, 7, 184), (13, 9, 8, 114)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c6_pass :
    ∀ e ∈ certRowsW_13_13_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 125), (13, 10, 1, 125), (13, 10, 2, 125), (13, 10, 3, 125), (13, 10, 4, 125),
   (13, 10, 5, 125), (13, 10, 6, 125), (13, 10, 7, 125), (13, 10, 8, 102), (13, 10, 9, 56)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c7_pass :
    ∀ e ∈ certRowsW_13_13_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 7, 40), (13, 11, 8, 33), (13, 11, 9, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_8_c8_pass :
    ∀ e ∈ certRowsW_13_13_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_27_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 411), (13, 3, 1, 411)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c0_pass :
    ∀ e ∈ certRowsW_13_27_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_27_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 403), (13, 4, 1, 403), (13, 4, 2, 403), (13, 4, 3, 283)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c1_pass :
    ∀ e ∈ certRowsW_13_27_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_27_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 378), (13, 5, 1, 378), (13, 5, 2, 378), (13, 5, 3, 378), (13, 5, 4, 275)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c2_pass :
    ∀ e ∈ certRowsW_13_27_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_27_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 340), (13, 6, 1, 340), (13, 6, 2, 340), (13, 6, 3, 340), (13, 6, 4, 340),
   (13, 6, 5, 250)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c3_pass :
    ∀ e ∈ certRowsW_13_27_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_27_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 294), (13, 7, 1, 294), (13, 7, 2, 294), (13, 7, 3, 294), (13, 7, 4, 294),
   (13, 7, 5, 294), (13, 7, 6, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c4_pass :
    ∀ e ∈ certRowsW_13_27_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_27_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 241), (13, 8, 1, 241), (13, 8, 2, 241), (13, 8, 3, 241), (13, 8, 4, 241),
   (13, 8, 5, 241), (13, 8, 6, 241), (13, 8, 7, 166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c5_pass :
    ∀ e ∈ certRowsW_13_27_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_27_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 183), (13, 9, 1, 183), (13, 9, 2, 183), (13, 9, 3, 183), (13, 9, 4, 183),
   (13, 9, 5, 183), (13, 9, 6, 183), (13, 9, 7, 183), (13, 9, 8, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c6_pass :
    ∀ e ∈ certRowsW_13_27_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_27_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 8, 101), (13, 10, 9, 55)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c7_pass :
    ∀ e ∈ certRowsW_13_27_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_27_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 7, 39), (13, 11, 8, 32), (13, 11, 9, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_27_16_c8_pass :
    ∀ e ∈ certRowsW_13_27_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_27_16_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((27 : ℚ) / 16) by norm_num] at h

def certRowsW_13_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 2, 0, 402)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c0_pass :
    ∀ e ∈ certRowsW_13_7_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 410), (13, 3, 1, 410), (13, 3, 2, 274)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c1_pass :
    ∀ e ∈ certRowsW_13_7_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 401), (13, 4, 1, 401), (13, 4, 2, 401), (13, 4, 3, 282)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c2_pass :
    ∀ e ∈ certRowsW_13_7_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 376), (13, 5, 1, 376), (13, 5, 2, 376), (13, 5, 3, 376), (13, 5, 4, 273)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c3_pass :
    ∀ e ∈ certRowsW_13_7_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 339), (13, 6, 1, 339), (13, 6, 2, 339), (13, 6, 3, 339), (13, 6, 4, 339),
   (13, 6, 5, 248)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c4_pass :
    ∀ e ∈ certRowsW_13_7_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 293), (13, 7, 1, 293), (13, 7, 2, 293), (13, 7, 3, 293), (13, 7, 4, 293),
   (13, 7, 5, 293), (13, 7, 6, 211)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c5_pass :
    ∀ e ∈ certRowsW_13_7_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 239), (13, 8, 1, 239), (13, 8, 2, 239), (13, 8, 3, 239), (13, 8, 4, 239),
   (13, 8, 5, 239), (13, 8, 6, 239), (13, 8, 7, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c6_pass :
    ∀ e ∈ certRowsW_13_7_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 182), (13, 9, 1, 182), (13, 9, 2, 182), (13, 9, 3, 182), (13, 9, 4, 182),
   (13, 9, 5, 182), (13, 9, 6, 182), (13, 9, 7, 182), (13, 9, 8, 111)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c7_pass :
    ∀ e ∈ certRowsW_13_7_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 124), (13, 10, 1, 124), (13, 10, 2, 124), (13, 10, 3, 124), (13, 10, 4, 124),
   (13, 10, 5, 124), (13, 10, 6, 124), (13, 10, 7, 124), (13, 10, 8, 100), (13, 10, 9, 54)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c8_pass :
    ∀ e ∈ certRowsW_13_7_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_7_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 8, 31), (13, 11, 9, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_7_4_c9_pass :
    ∀ e ∈ certRowsW_13_7_4_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_29_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 409), (13, 3, 1, 409)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c0_pass :
    ∀ e ∈ certRowsW_13_29_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_29_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 400), (13, 4, 1, 400), (13, 4, 2, 400), (13, 4, 3, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c1_pass :
    ∀ e ∈ certRowsW_13_29_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_29_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 375), (13, 5, 1, 375), (13, 5, 2, 375), (13, 5, 3, 375), (13, 5, 4, 272)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c2_pass :
    ∀ e ∈ certRowsW_13_29_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_29_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 338), (13, 6, 1, 338), (13, 6, 2, 338), (13, 6, 3, 338), (13, 6, 4, 338),
   (13, 6, 5, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c3_pass :
    ∀ e ∈ certRowsW_13_29_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_29_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 291), (13, 7, 1, 291), (13, 7, 2, 291), (13, 7, 3, 291), (13, 7, 4, 291),
   (13, 7, 5, 291), (13, 7, 6, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c4_pass :
    ∀ e ∈ certRowsW_13_29_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_29_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 238), (13, 8, 1, 238), (13, 8, 2, 238), (13, 8, 3, 238), (13, 8, 4, 238),
   (13, 8, 5, 238), (13, 8, 6, 238), (13, 8, 7, 163)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c5_pass :
    ∀ e ∈ certRowsW_13_29_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_29_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 181), (13, 9, 1, 181), (13, 9, 2, 181), (13, 9, 3, 181), (13, 9, 4, 181),
   (13, 9, 5, 181), (13, 9, 6, 181), (13, 9, 7, 181), (13, 9, 8, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c6_pass :
    ∀ e ∈ certRowsW_13_29_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_29_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 123), (13, 10, 1, 123), (13, 10, 2, 123), (13, 10, 3, 123), (13, 10, 4, 123),
   (13, 10, 5, 123), (13, 10, 6, 123), (13, 10, 7, 123), (13, 10, 8, 99), (13, 10, 9, 53)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c7_pass :
    ∀ e ∈ certRowsW_13_29_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_29_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 7, 38)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_29_16_c8_pass :
    ∀ e ∈ certRowsW_13_29_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_29_16_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((29 : ℚ) / 16) by norm_num] at h

def certRowsW_13_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 408), (13, 3, 1, 408)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c0_pass :
    ∀ e ∈ certRowsW_13_15_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 399), (13, 4, 1, 399), (13, 4, 2, 399), (13, 4, 3, 280)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c1_pass :
    ∀ e ∈ certRowsW_13_15_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 374), (13, 5, 1, 374), (13, 5, 2, 374), (13, 5, 3, 374), (13, 5, 4, 271)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c2_pass :
    ∀ e ∈ certRowsW_13_15_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 337), (13, 6, 1, 337), (13, 6, 2, 337), (13, 6, 3, 337), (13, 6, 4, 337),
   (13, 6, 5, 246)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c3_pass :
    ∀ e ∈ certRowsW_13_15_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 290), (13, 7, 1, 290), (13, 7, 2, 290), (13, 7, 3, 290), (13, 7, 4, 290),
   (13, 7, 5, 290), (13, 7, 6, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c4_pass :
    ∀ e ∈ certRowsW_13_15_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 237), (13, 8, 1, 237), (13, 8, 2, 237), (13, 8, 3, 237), (13, 8, 4, 237),
   (13, 8, 5, 237), (13, 8, 6, 237), (13, 8, 7, 162)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c5_pass :
    ∀ e ∈ certRowsW_13_15_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 180), (13, 9, 1, 180), (13, 9, 2, 180), (13, 9, 3, 180), (13, 9, 4, 180),
   (13, 9, 5, 180), (13, 9, 6, 180), (13, 9, 7, 180), (13, 9, 8, 109)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c6_pass :
    ∀ e ∈ certRowsW_13_15_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 122), (13, 10, 1, 122), (13, 10, 2, 122), (13, 10, 3, 122), (13, 10, 4, 122),
   (13, 10, 5, 122), (13, 10, 6, 122), (13, 10, 7, 122), (13, 10, 9, 52)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c7_pass :
    ∀ e ∈ certRowsW_13_15_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c7 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 6, 42), (13, 11, 7, 37), (13, 11, 8, 30), (13, 11, 9, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_8_c8_pass :
    ∀ e ∈ certRowsW_13_15_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c8 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_31_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 406), (13, 3, 1, 406)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c0_pass :
    ∀ e ∈ certRowsW_13_31_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_31_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 398), (13, 4, 1, 398), (13, 4, 2, 398), (13, 4, 3, 278)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c1_pass :
    ∀ e ∈ certRowsW_13_31_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_31_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 373), (13, 5, 1, 373), (13, 5, 2, 373), (13, 5, 3, 373), (13, 5, 4, 270)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c2_pass :
    ∀ e ∈ certRowsW_13_31_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_31_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 336), (13, 6, 1, 336), (13, 6, 2, 336), (13, 6, 3, 336), (13, 6, 4, 336),
   (13, 6, 5, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c3_pass :
    ∀ e ∈ certRowsW_13_31_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_31_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 289), (13, 7, 1, 289), (13, 7, 2, 289), (13, 7, 3, 289), (13, 7, 4, 289),
   (13, 7, 5, 289), (13, 7, 6, 208)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c4_pass :
    ∀ e ∈ certRowsW_13_31_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_31_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 236), (13, 8, 1, 236), (13, 8, 2, 236), (13, 8, 3, 236), (13, 8, 4, 236),
   (13, 8, 5, 236), (13, 8, 6, 236), (13, 8, 7, 161)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c5_pass :
    ∀ e ∈ certRowsW_13_31_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_31_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 179), (13, 9, 1, 179), (13, 9, 2, 179), (13, 9, 3, 179), (13, 9, 4, 179),
   (13, 9, 5, 179), (13, 9, 6, 179), (13, 9, 7, 179), (13, 9, 8, 108)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c6_pass :
    ∀ e ∈ certRowsW_13_31_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_31_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 121), (13, 10, 1, 121), (13, 10, 2, 121), (13, 10, 3, 121), (13, 10, 4, 121),
   (13, 10, 5, 121), (13, 10, 6, 121), (13, 10, 7, 121), (13, 10, 8, 98), (13, 10, 9, 51)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c7_pass :
    ∀ e ∈ certRowsW_13_31_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_31_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 6, 41), (13, 11, 7, 36), (13, 11, 8, 29), (13, 11, 9, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_31_16_c8_pass :
    ∀ e ∈ certRowsW_13_31_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_31_16_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 404), (13, 3, 1, 404)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c0_pass :
    ∀ e ∈ certRowsW_13_33_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c0 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 395), (13, 4, 1, 395), (13, 4, 2, 395), (13, 4, 3, 276)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c1_pass :
    ∀ e ∈ certRowsW_13_33_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c1 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 371), (13, 5, 1, 371), (13, 5, 2, 371), (13, 5, 3, 371), (13, 5, 4, 267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c2_pass :
    ∀ e ∈ certRowsW_13_33_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c2 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 333), (13, 6, 1, 333), (13, 6, 2, 333), (13, 6, 3, 333), (13, 6, 4, 333),
   (13, 6, 5, 243)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c3_pass :
    ∀ e ∈ certRowsW_13_33_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c3 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 287), (13, 7, 1, 287), (13, 7, 2, 287), (13, 7, 3, 287), (13, 7, 4, 287),
   (13, 7, 5, 287), (13, 7, 6, 205)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c4_pass :
    ∀ e ∈ certRowsW_13_33_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c4 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 234), (13, 8, 1, 234), (13, 8, 2, 234), (13, 8, 3, 234), (13, 8, 4, 234),
   (13, 8, 5, 234), (13, 8, 6, 234), (13, 8, 7, 159)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c5_pass :
    ∀ e ∈ certRowsW_13_33_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c5 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 177), (13, 9, 1, 177), (13, 9, 2, 177), (13, 9, 3, 177), (13, 9, 4, 177),
   (13, 9, 5, 177), (13, 9, 6, 177), (13, 9, 7, 177), (13, 9, 8, 106)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c6_pass :
    ∀ e ∈ certRowsW_13_33_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c6 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 120), (13, 10, 1, 120), (13, 10, 2, 120), (13, 10, 3, 120), (13, 10, 4, 120),
   (13, 10, 5, 120), (13, 10, 6, 120), (13, 10, 7, 120), (13, 10, 8, 96), (13, 10, 9, 49)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c7_pass :
    ∀ e ∈ certRowsW_13_33_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c7 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_33_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 6, 40), (13, 11, 7, 35), (13, 11, 8, 28), (13, 11, 9, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_33_16_c8_pass :
    ∀ e ∈ certRowsW_13_33_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_33_16_c8 (by decide +kernel)
  rwa [show (((33 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((33 : ℚ) / 16) by norm_num] at h

def certRowsW_13_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 402), (13, 3, 1, 402)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c0_pass :
    ∀ e ∈ certRowsW_13_9_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 392), (13, 4, 1, 392), (13, 4, 2, 392), (13, 4, 3, 274)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c1_pass :
    ∀ e ∈ certRowsW_13_9_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_9_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 367), (13, 5, 1, 367), (13, 5, 2, 367), (13, 5, 3, 367), (13, 5, 4, 264)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c2_pass :
    ∀ e ∈ certRowsW_13_9_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_9_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 330), (13, 6, 1, 330), (13, 6, 2, 330), (13, 6, 3, 330), (13, 6, 4, 330),
   (13, 6, 5, 239)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c3_pass :
    ∀ e ∈ certRowsW_13_9_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_9_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 284), (13, 7, 1, 284), (13, 7, 2, 284), (13, 7, 3, 284), (13, 7, 4, 284),
   (13, 7, 5, 284), (13, 7, 6, 202)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c4_pass :
    ∀ e ∈ certRowsW_13_9_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c4 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_9_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 231), (13, 8, 1, 231), (13, 8, 2, 231), (13, 8, 3, 231), (13, 8, 4, 231),
   (13, 8, 5, 231), (13, 8, 6, 231), (13, 8, 7, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c5_pass :
    ∀ e ∈ certRowsW_13_9_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c5 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_9_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 175), (13, 9, 1, 175), (13, 9, 2, 175), (13, 9, 3, 175), (13, 9, 4, 175),
   (13, 9, 5, 175), (13, 9, 6, 175), (13, 9, 7, 175), (13, 9, 8, 103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c6_pass :
    ∀ e ∈ certRowsW_13_9_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c6 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_9_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 118), (13, 10, 1, 118), (13, 10, 2, 118), (13, 10, 3, 118), (13, 10, 4, 118),
   (13, 10, 5, 118), (13, 10, 6, 118), (13, 10, 7, 118), (13, 10, 8, 94), (13, 10, 9, 47)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c7_pass :
    ∀ e ∈ certRowsW_13_9_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c7 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_9_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 5, 42), (13, 11, 6, 38), (13, 11, 7, 33), (13, 11, 8, 26), (13, 11, 9, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_9_4_c8_pass :
    ∀ e ∈ certRowsW_13_9_4_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_4_c8 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_13_39_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 400), (13, 3, 1, 400)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c0_pass :
    ∀ e ∈ certRowsW_13_39_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_39_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 389), (13, 4, 1, 389), (13, 4, 2, 389), (13, 4, 3, 272)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c1_pass :
    ∀ e ∈ certRowsW_13_39_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_39_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 364), (13, 5, 1, 364), (13, 5, 2, 364), (13, 5, 3, 364), (13, 5, 4, 261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c2_pass :
    ∀ e ∈ certRowsW_13_39_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_39_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 327), (13, 6, 1, 327), (13, 6, 2, 327), (13, 6, 3, 327), (13, 6, 4, 327),
   (13, 6, 5, 236)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c3_pass :
    ∀ e ∈ certRowsW_13_39_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_39_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 281), (13, 7, 1, 281), (13, 7, 2, 281), (13, 7, 3, 281), (13, 7, 4, 281),
   (13, 7, 5, 281), (13, 7, 6, 199)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c4_pass :
    ∀ e ∈ certRowsW_13_39_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_39_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 229), (13, 8, 1, 229), (13, 8, 2, 229), (13, 8, 3, 229), (13, 8, 4, 229),
   (13, 8, 5, 229), (13, 8, 6, 229), (13, 8, 7, 153)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c5_pass :
    ∀ e ∈ certRowsW_13_39_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_39_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 173), (13, 9, 1, 173), (13, 9, 2, 173), (13, 9, 3, 173), (13, 9, 4, 173),
   (13, 9, 5, 173), (13, 9, 6, 173), (13, 9, 7, 173), (13, 9, 8, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c6_pass :
    ∀ e ∈ certRowsW_13_39_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_39_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 116), (13, 10, 1, 116), (13, 10, 2, 116), (13, 10, 3, 116), (13, 10, 4, 116),
   (13, 10, 5, 116), (13, 10, 6, 116), (13, 10, 7, 116), (13, 10, 8, 92), (13, 10, 9, 45)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c7_pass :
    ∀ e ∈ certRowsW_13_39_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_39_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 5, 41), (13, 11, 6, 37), (13, 11, 7, 32), (13, 11, 8, 24), (13, 11, 9, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_39_16_c8_pass :
    ∀ e ∈ certRowsW_13_39_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_39_16_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_13_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 386), (13, 4, 1, 386), (13, 4, 2, 386)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_43_16_c0_pass :
    ∀ e ∈ certRowsW_13_43_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_13_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 361), (13, 5, 1, 361), (13, 5, 2, 361), (13, 5, 3, 361), (13, 5, 4, 258)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_43_16_c1_pass :
    ∀ e ∈ certRowsW_13_43_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_13_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 324), (13, 6, 1, 324), (13, 6, 2, 324), (13, 6, 3, 324), (13, 6, 4, 324),
   (13, 6, 5, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_43_16_c2_pass :
    ∀ e ∈ certRowsW_13_43_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_13_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 278), (13, 7, 1, 278), (13, 7, 2, 278), (13, 7, 3, 278), (13, 7, 4, 278),
   (13, 7, 5, 278), (13, 7, 6, 196)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_43_16_c3_pass :
    ∀ e ∈ certRowsW_13_43_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_13_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 226), (13, 8, 1, 226), (13, 8, 2, 226), (13, 8, 3, 226), (13, 8, 4, 226),
   (13, 8, 5, 226), (13, 8, 6, 226), (13, 8, 7, 150)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_43_16_c4_pass :
    ∀ e ∈ certRowsW_13_43_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_13_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 170), (13, 9, 1, 170), (13, 9, 2, 170), (13, 9, 3, 170), (13, 9, 4, 170),
   (13, 9, 5, 170), (13, 9, 6, 170), (13, 9, 7, 170), (13, 9, 8, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_43_16_c5_pass :
    ∀ e ∈ certRowsW_13_43_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_13_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 114), (13, 10, 1, 114), (13, 10, 2, 114), (13, 10, 3, 114), (13, 10, 4, 114),
   (13, 10, 5, 114), (13, 10, 6, 114), (13, 10, 7, 114), (13, 10, 8, 90), (13, 10, 9, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_43_16_c6_pass :
    ∀ e ∈ certRowsW_13_43_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_13_43_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 4, 42), (13, 11, 5, 39), (13, 11, 6, 35), (13, 11, 7, 30), (13, 11, 9, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_43_16_c7_pass :
    ∀ e ∈ certRowsW_13_43_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_43_16_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_13_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 384), (13, 4, 1, 384), (13, 4, 2, 384)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_45_16_c0_pass :
    ∀ e ∈ certRowsW_13_45_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_13_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 359), (13, 5, 1, 359), (13, 5, 2, 359), (13, 5, 3, 359), (13, 5, 4, 256)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_45_16_c1_pass :
    ∀ e ∈ certRowsW_13_45_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_13_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 322), (13, 6, 1, 322), (13, 6, 2, 322), (13, 6, 3, 322), (13, 6, 4, 322),
   (13, 6, 5, 231)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_45_16_c2_pass :
    ∀ e ∈ certRowsW_13_45_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_13_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 276), (13, 7, 1, 276), (13, 7, 2, 276), (13, 7, 3, 276), (13, 7, 4, 276),
   (13, 7, 5, 276), (13, 7, 6, 194)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_45_16_c3_pass :
    ∀ e ∈ certRowsW_13_45_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_13_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 224), (13, 8, 1, 224), (13, 8, 2, 224), (13, 8, 3, 224), (13, 8, 4, 224),
   (13, 8, 5, 224), (13, 8, 6, 224), (13, 8, 7, 148)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_45_16_c4_pass :
    ∀ e ∈ certRowsW_13_45_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_13_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 169), (13, 9, 1, 169), (13, 9, 2, 169), (13, 9, 3, 169), (13, 9, 4, 169),
   (13, 9, 5, 169), (13, 9, 6, 169), (13, 9, 7, 169), (13, 9, 8, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_45_16_c5_pass :
    ∀ e ∈ certRowsW_13_45_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_13_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 113), (13, 10, 1, 113), (13, 10, 2, 113), (13, 10, 3, 113), (13, 10, 4, 113),
   (13, 10, 5, 113), (13, 10, 6, 113), (13, 10, 7, 113), (13, 10, 8, 89), (13, 10, 9, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_45_16_c6_pass :
    ∀ e ∈ certRowsW_13_45_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_13_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 4, 41), (13, 11, 5, 38), (13, 11, 6, 34), (13, 11, 7, 29), (13, 11, 8, 22),
   (13, 11, 9, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_45_16_c7_pass :
    ∀ e ∈ certRowsW_13_45_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_13_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 381), (13, 4, 1, 381), (13, 4, 2, 381)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_49_16_c0_pass :
    ∀ e ∈ certRowsW_13_49_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_13_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 356), (13, 5, 1, 356), (13, 5, 2, 356), (13, 5, 3, 356), (13, 5, 4, 253)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_49_16_c1_pass :
    ∀ e ∈ certRowsW_13_49_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_13_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 319), (13, 6, 1, 319), (13, 6, 2, 319), (13, 6, 3, 319), (13, 6, 4, 319),
   (13, 6, 5, 228)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_49_16_c2_pass :
    ∀ e ∈ certRowsW_13_49_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_13_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 274), (13, 7, 1, 274), (13, 7, 2, 274), (13, 7, 3, 274), (13, 7, 4, 274),
   (13, 7, 5, 274), (13, 7, 6, 191)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_49_16_c3_pass :
    ∀ e ∈ certRowsW_13_49_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_13_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 222), (13, 8, 1, 222), (13, 8, 2, 222), (13, 8, 3, 222), (13, 8, 4, 222),
   (13, 8, 5, 222), (13, 8, 6, 222), (13, 8, 7, 146)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_49_16_c4_pass :
    ∀ e ∈ certRowsW_13_49_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_13_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 167), (13, 9, 1, 167), (13, 9, 2, 167), (13, 9, 3, 167), (13, 9, 4, 167),
   (13, 9, 5, 167), (13, 9, 6, 167), (13, 9, 7, 167), (13, 9, 8, 94)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_49_16_c5_pass :
    ∀ e ∈ certRowsW_13_49_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_13_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 111), (13, 10, 1, 111), (13, 10, 2, 111), (13, 10, 3, 111), (13, 10, 4, 111),
   (13, 10, 5, 111), (13, 10, 6, 111), (13, 10, 7, 111), (13, 10, 8, 87), (13, 10, 9, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_49_16_c6_pass :
    ∀ e ∈ certRowsW_13_49_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_13_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 39), (13, 11, 5, 37), (13, 11, 6, 33),
   (13, 11, 7, 28), (13, 11, 8, 20), (13, 11, 9, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_49_16_c7_pass :
    ∀ e ∈ certRowsW_13_49_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_13_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 349), (13, 5, 1, 349), (13, 5, 2, 349), (13, 5, 3, 349)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_4_c0_pass :
    ∀ e ∈ certRowsW_13_15_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 312), (13, 6, 1, 312), (13, 6, 2, 312), (13, 6, 3, 312), (13, 6, 4, 312),
   (13, 6, 5, 221)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_4_c1_pass :
    ∀ e ∈ certRowsW_13_15_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 267), (13, 7, 1, 267), (13, 7, 2, 267), (13, 7, 3, 267), (13, 7, 4, 267),
   (13, 7, 5, 267), (13, 7, 6, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_4_c2_pass :
    ∀ e ∈ certRowsW_13_15_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 216), (13, 8, 1, 216), (13, 8, 2, 216), (13, 8, 3, 216), (13, 8, 4, 216),
   (13, 8, 5, 216), (13, 8, 6, 216), (13, 8, 7, 139)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_4_c3_pass :
    ∀ e ∈ certRowsW_13_15_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 162), (13, 9, 1, 162), (13, 9, 2, 162), (13, 9, 3, 162), (13, 9, 4, 162),
   (13, 9, 5, 162), (13, 9, 6, 162), (13, 9, 7, 162), (13, 9, 8, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_4_c4_pass :
    ∀ e ∈ certRowsW_13_15_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 107), (13, 10, 1, 107), (13, 10, 2, 107), (13, 10, 3, 107), (13, 10, 4, 107),
   (13, 10, 5, 107), (13, 10, 6, 107), (13, 10, 7, 107), (13, 10, 8, 82), (13, 10, 9, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_4_c5_pass :
    ∀ e ∈ certRowsW_13_15_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 1, 42), (13, 11, 2, 40), (13, 11, 3, 39), (13, 11, 4, 36), (13, 11, 5, 34),
   (13, 11, 6, 30), (13, 11, 7, 25), (13, 11, 8, 17), (13, 11, 9, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_15_4_c6_pass :
    ∀ e ∈ certRowsW_13_15_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_65_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 309), (13, 6, 1, 309), (13, 6, 2, 309), (13, 6, 3, 309), (13, 6, 4, 309)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_65_16_c0_pass :
    ∀ e ∈ certRowsW_13_65_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_65_16_c0 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_13_65_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 264), (13, 7, 1, 264), (13, 7, 2, 264), (13, 7, 3, 264), (13, 7, 4, 264),
   (13, 7, 5, 264), (13, 7, 6, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_65_16_c1_pass :
    ∀ e ∈ certRowsW_13_65_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_65_16_c1 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_13_65_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 214), (13, 8, 1, 214), (13, 8, 2, 214), (13, 8, 3, 214), (13, 8, 4, 214),
   (13, 8, 5, 214), (13, 8, 6, 214), (13, 8, 7, 136)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_65_16_c2_pass :
    ∀ e ∈ certRowsW_13_65_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_65_16_c2 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_13_65_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 160), (13, 9, 1, 160), (13, 9, 2, 160), (13, 9, 3, 160), (13, 9, 4, 160),
   (13, 9, 5, 160), (13, 9, 6, 160), (13, 9, 7, 160), (13, 9, 8, 86)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_65_16_c3_pass :
    ∀ e ∈ certRowsW_13_65_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_65_16_c3 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_13_65_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 105), (13, 10, 1, 105), (13, 10, 2, 105), (13, 10, 3, 105), (13, 10, 4, 105),
   (13, 10, 5, 105), (13, 10, 6, 105), (13, 10, 7, 105), (13, 10, 8, 81), (13, 10, 9, 32)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_65_16_c4_pass :
    ∀ e ∈ certRowsW_13_65_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_65_16_c4 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_13_65_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 1, 41), (13, 11, 2, 39), (13, 11, 3, 38), (13, 11, 4, 35), (13, 11, 5, 32),
   (13, 11, 6, 29), (13, 11, 7, 23), (13, 11, 8, 16), (13, 11, 9, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_65_16_c5_pass :
    ∀ e ∈ certRowsW_13_65_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_65_16_c5 (by decide +kernel)
  rwa [show (((65 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((65 : ℚ) / 16) by norm_num] at h

def certRowsW_13_13_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c0_pass :
    ∀ e ∈ certRowsW_13_13_2_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 2, 0, 401), (13, 2, 1, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c1_pass :
    ∀ e ∈ certRowsW_13_13_2_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 399), (13, 3, 1, 399), (13, 3, 2, 273)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c2_pass :
    ∀ e ∈ certRowsW_13_13_2_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 380), (13, 4, 1, 380), (13, 4, 2, 380), (13, 4, 3, 271)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c3_pass :
    ∀ e ∈ certRowsW_13_13_2_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 348), (13, 5, 1, 348), (13, 5, 2, 348), (13, 5, 3, 348), (13, 5, 4, 252)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c4_pass :
    ∀ e ∈ certRowsW_13_13_2_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 307), (13, 6, 1, 307), (13, 6, 2, 307), (13, 6, 3, 307), (13, 6, 4, 307),
   (13, 6, 5, 220)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c5_pass :
    ∀ e ∈ certRowsW_13_13_2_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 259), (13, 7, 1, 259), (13, 7, 2, 259), (13, 7, 3, 259), (13, 7, 4, 259),
   (13, 7, 5, 259), (13, 7, 6, 179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c6_pass :
    ∀ e ∈ certRowsW_13_13_2_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 207), (13, 8, 1, 207), (13, 8, 2, 207), (13, 8, 3, 207), (13, 8, 4, 207),
   (13, 8, 5, 207), (13, 8, 6, 207), (13, 8, 7, 131)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c7_pass :
    ∀ e ∈ certRowsW_13_13_2_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 153), (13, 9, 1, 153), (13, 9, 2, 153), (13, 9, 3, 153), (13, 9, 4, 153),
   (13, 9, 5, 153), (13, 9, 6, 153), (13, 9, 7, 153), (13, 9, 8, 79)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c8_pass :
    ∀ e ∈ certRowsW_13_13_2_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 99), (13, 10, 1, 99), (13, 10, 2, 99), (13, 10, 3, 99), (13, 10, 4, 99),
   (13, 10, 5, 99), (13, 10, 6, 99), (13, 10, 7, 99), (13, 10, 8, 75), (13, 10, 9, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c9_pass :
    ∀ e ∈ certRowsW_13_13_2_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 0, 39), (13, 11, 1, 38), (13, 11, 2, 36), (13, 11, 3, 34), (13, 11, 4, 32),
   (13, 11, 5, 29), (13, 11, 6, 25), (13, 11, 7, 19), (13, 11, 8, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_13_13_2_c10_pass :
    ∀ e ∈ certRowsW_13_13_2_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastWQ_sound 128 2 512 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certTableW_13 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((21 : ℚ) / 16, certRowsW_13_21_16_c0),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c1),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c2),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c3),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c4),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c5),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c6),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c7),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c8),
  ((21 : ℚ) / 16, certRowsW_13_21_16_c9),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c1),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c2),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c3),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c4),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c5),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c6),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c7),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c8),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c9),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c0),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c1),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c2),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c3),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c4),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c5),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c6),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c7),
  ((23 : ℚ) / 16, certRowsW_13_23_16_c8),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c0),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c1),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c2),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c3),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c4),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c5),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c6),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c7),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c8),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c9),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c0),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c1),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c2),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c3),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c4),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c5),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c6),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c7),
  ((25 : ℚ) / 16, certRowsW_13_25_16_c8),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c2),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c3),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c4),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c5),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c6),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c7),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c8),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c0),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c1),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c2),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c3),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c4),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c5),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c6),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c7),
  ((27 : ℚ) / 16, certRowsW_13_27_16_c8),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c0),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c1),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c2),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c3),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c4),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c5),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c6),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c7),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c8),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c9),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c0),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c1),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c2),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c3),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c4),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c5),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c6),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c7),
  ((29 : ℚ) / 16, certRowsW_13_29_16_c8),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c2),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c3),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c4),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c5),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c6),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c7),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c8),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c0),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c1),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c2),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c3),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c4),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c5),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c6),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c7),
  ((31 : ℚ) / 16, certRowsW_13_31_16_c8),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c0),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c1),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c2),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c3),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c4),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c5),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c6),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c7),
  ((33 : ℚ) / 16, certRowsW_13_33_16_c8),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c1),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c2),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c3),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c4),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c5),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c6),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c7),
  ((9 : ℚ) / 4, certRowsW_13_9_4_c8),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c0),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c1),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c2),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c3),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c4),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c5),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c6),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c7),
  ((39 : ℚ) / 16, certRowsW_13_39_16_c8),
  ((43 : ℚ) / 16, certRowsW_13_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_13_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_13_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_13_43_16_c3),
  ((43 : ℚ) / 16, certRowsW_13_43_16_c4),
  ((43 : ℚ) / 16, certRowsW_13_43_16_c5),
  ((43 : ℚ) / 16, certRowsW_13_43_16_c6),
  ((43 : ℚ) / 16, certRowsW_13_43_16_c7),
  ((45 : ℚ) / 16, certRowsW_13_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_13_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_13_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_13_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_13_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_13_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_13_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_13_45_16_c7),
  ((49 : ℚ) / 16, certRowsW_13_49_16_c0),
  ((49 : ℚ) / 16, certRowsW_13_49_16_c1),
  ((49 : ℚ) / 16, certRowsW_13_49_16_c2),
  ((49 : ℚ) / 16, certRowsW_13_49_16_c3),
  ((49 : ℚ) / 16, certRowsW_13_49_16_c4),
  ((49 : ℚ) / 16, certRowsW_13_49_16_c5),
  ((49 : ℚ) / 16, certRowsW_13_49_16_c6),
  ((49 : ℚ) / 16, certRowsW_13_49_16_c7),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c0),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c1),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c2),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c3),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c4),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c5),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c6),
  ((65 : ℚ) / 16, certRowsW_13_65_16_c0),
  ((65 : ℚ) / 16, certRowsW_13_65_16_c1),
  ((65 : ℚ) / 16, certRowsW_13_65_16_c2),
  ((65 : ℚ) / 16, certRowsW_13_65_16_c3),
  ((65 : ℚ) / 16, certRowsW_13_65_16_c4),
  ((65 : ℚ) / 16, certRowsW_13_65_16_c5),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c0),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c1),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c2),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c3),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c4),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c5),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c6),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c7),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c8),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c9),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c10)
]

theorem certTableW_13_pass :
    ∀ p ∈ certTableW_13, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  unfold certTableW_13 at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_21_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_11_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_23_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_3_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_25_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_27_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_7_4_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_29_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_31_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_33_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_9_4_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_39_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_43_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_43_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_43_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_43_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_43_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_43_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_43_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_43_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_45_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_45_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_45_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_45_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_45_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_45_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_45_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_45_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_49_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_49_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_49_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_49_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_49_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_49_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_49_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_49_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_15_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_65_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_65_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_65_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_65_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_65_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_65_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_13_13_2_c10_pass e he
  cases hp

/-! ## Per-Slice Tables (`n = 13`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 21/16`, `M = 512`. -/
def tableRppW_13_21_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 405), (13, 2, 1, 247), (13, 3, 0, 419), (13, 3, 1, 419),
   (13, 3, 2, 277), (13, 4, 0, 411), (13, 4, 1, 411), (13, 4, 2, 411), (13, 4, 3, 291),
   (13, 5, 0, 386), (13, 5, 1, 386), (13, 5, 2, 386), (13, 5, 3, 386), (13, 5, 4, 283),
   (13, 6, 0, 349), (13, 6, 1, 349), (13, 6, 2, 349), (13, 6, 3, 349), (13, 6, 4, 349),
   (13, 6, 5, 258), (13, 7, 0, 302), (13, 7, 1, 302), (13, 7, 2, 302), (13, 7, 3, 302),
   (13, 7, 4, 302), (13, 7, 5, 302), (13, 7, 6, 221), (13, 8, 0, 248), (13, 8, 1, 248),
   (13, 8, 2, 248), (13, 8, 3, 248), (13, 8, 4, 248), (13, 8, 5, 248), (13, 8, 6, 248),
   (13, 8, 7, 174), (13, 9, 0, 190), (13, 9, 1, 190), (13, 9, 2, 190), (13, 9, 3, 190),
   (13, 9, 4, 190), (13, 9, 5, 190), (13, 9, 6, 190), (13, 9, 7, 190), (13, 9, 8, 120),
   (13, 10, 0, 131), (13, 10, 1, 131), (13, 10, 2, 131), (13, 10, 3, 131), (13, 10, 4, 131),
   (13, 10, 5, 131), (13, 10, 6, 131), (13, 10, 7, 131), (13, 10, 8, 108), (13, 10, 9, 62),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 42), (13, 11, 8, 38), (13, 11, 9, 26),
   (13, 11, 10, 3)]

theorem tableRppW_13_21_16_pass :
    ∀ e ∈ tableRppW_13_21_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 11/8`, `M = 512`. -/
def tableRppW_13_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 404), (13, 2, 1, 247), (13, 3, 0, 418), (13, 3, 1, 418),
   (13, 3, 2, 276), (13, 4, 0, 409), (13, 4, 1, 409), (13, 4, 2, 409), (13, 4, 3, 290),
   (13, 5, 0, 385), (13, 5, 1, 385), (13, 5, 2, 385), (13, 5, 3, 385), (13, 5, 4, 281),
   (13, 6, 0, 347), (13, 6, 1, 347), (13, 6, 2, 347), (13, 6, 3, 347), (13, 6, 4, 347),
   (13, 6, 5, 257), (13, 7, 0, 301), (13, 7, 1, 301), (13, 7, 2, 301), (13, 7, 3, 301),
   (13, 7, 4, 301), (13, 7, 5, 301), (13, 7, 6, 219), (13, 8, 0, 247), (13, 8, 1, 247),
   (13, 8, 2, 247), (13, 8, 3, 247), (13, 8, 4, 247), (13, 8, 5, 247), (13, 8, 6, 247),
   (13, 8, 7, 173), (13, 9, 0, 189), (13, 9, 1, 189), (13, 9, 2, 189), (13, 9, 3, 189),
   (13, 9, 4, 189), (13, 9, 5, 189), (13, 9, 6, 189), (13, 9, 7, 189), (13, 9, 8, 119),
   (13, 10, 0, 130), (13, 10, 1, 130), (13, 10, 2, 130), (13, 10, 3, 130), (13, 10, 4, 130),
   (13, 10, 5, 130), (13, 10, 6, 130), (13, 10, 7, 130), (13, 10, 8, 107), (13, 10, 9, 61),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 42), (13, 11, 8, 36), (13, 11, 9, 25),
   (13, 11, 10, 2)]

theorem tableRppW_13_11_8_pass :
    ∀ e ∈ tableRppW_13_11_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 23/16`, `M = 512`. -/
def tableRppW_13_23_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 403), (13, 2, 1, 247), (13, 3, 0, 416), (13, 3, 1, 416),
   (13, 3, 2, 275), (13, 4, 0, 408), (13, 4, 1, 408), (13, 4, 2, 408), (13, 4, 3, 288),
   (13, 5, 0, 383), (13, 5, 1, 383), (13, 5, 2, 383), (13, 5, 3, 383), (13, 5, 4, 280),
   (13, 6, 0, 346), (13, 6, 1, 346), (13, 6, 2, 346), (13, 6, 3, 346), (13, 6, 4, 346),
   (13, 6, 5, 255), (13, 7, 0, 299), (13, 7, 1, 299), (13, 7, 2, 299), (13, 7, 3, 299),
   (13, 7, 4, 299), (13, 7, 5, 299), (13, 7, 6, 218), (13, 8, 0, 246), (13, 8, 1, 246),
   (13, 8, 2, 246), (13, 8, 3, 246), (13, 8, 4, 246), (13, 8, 5, 246), (13, 8, 6, 246),
   (13, 8, 7, 171), (13, 9, 0, 188), (13, 9, 1, 188), (13, 9, 2, 188), (13, 9, 3, 188),
   (13, 9, 4, 188), (13, 9, 5, 188), (13, 9, 6, 188), (13, 9, 7, 188), (13, 9, 8, 118),
   (13, 10, 0, 128), (13, 10, 1, 128), (13, 10, 2, 128), (13, 10, 3, 128), (13, 10, 4, 128),
   (13, 10, 5, 128), (13, 10, 6, 128), (13, 10, 7, 128), (13, 10, 8, 105), (13, 10, 9, 60),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 42), (13, 11, 8, 35), (13, 11, 9, 24),
   (13, 11, 10, 0)]

theorem tableRppW_13_23_16_pass :
    ∀ e ∈ tableRppW_13_23_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((23 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 3/2`, `M = 512`. -/
def tableRppW_13_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 403), (13, 2, 1, 247), (13, 3, 0, 415), (13, 3, 1, 415),
   (13, 3, 2, 275), (13, 4, 0, 407), (13, 4, 1, 407), (13, 4, 2, 407), (13, 4, 3, 287),
   (13, 5, 0, 382), (13, 5, 1, 382), (13, 5, 2, 382), (13, 5, 3, 382), (13, 5, 4, 279),
   (13, 6, 0, 345), (13, 6, 1, 345), (13, 6, 2, 345), (13, 6, 3, 345), (13, 6, 4, 345),
   (13, 6, 5, 254), (13, 7, 0, 298), (13, 7, 1, 298), (13, 7, 2, 298), (13, 7, 3, 298),
   (13, 7, 4, 298), (13, 7, 5, 298), (13, 7, 6, 217), (13, 8, 0, 244), (13, 8, 1, 244),
   (13, 8, 2, 244), (13, 8, 3, 244), (13, 8, 4, 244), (13, 8, 5, 244), (13, 8, 6, 244),
   (13, 8, 7, 170), (13, 9, 0, 187), (13, 9, 1, 187), (13, 9, 2, 187), (13, 9, 3, 187),
   (13, 9, 4, 187), (13, 9, 5, 187), (13, 9, 6, 187), (13, 9, 7, 187), (13, 9, 8, 116),
   (13, 10, 0, 127), (13, 10, 1, 127), (13, 10, 2, 127), (13, 10, 3, 127), (13, 10, 4, 127),
   (13, 10, 5, 127), (13, 10, 6, 127), (13, 10, 7, 127), (13, 10, 8, 104), (13, 10, 9, 59),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 42), (13, 11, 8, 35), (13, 11, 9, 23)]

theorem tableRppW_13_3_2_pass :
    ∀ e ∈ tableRppW_13_3_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 25/16`, `M = 512`. -/
def tableRppW_13_25_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 402), (13, 2, 1, 247), (13, 3, 0, 414), (13, 3, 1, 414),
   (13, 3, 2, 274), (13, 4, 0, 405), (13, 4, 1, 405), (13, 4, 2, 405), (13, 4, 3, 286),
   (13, 5, 0, 380), (13, 5, 1, 380), (13, 5, 2, 380), (13, 5, 3, 380), (13, 5, 4, 277),
   (13, 6, 0, 343), (13, 6, 1, 343), (13, 6, 2, 343), (13, 6, 3, 343), (13, 6, 4, 343),
   (13, 6, 5, 252), (13, 7, 0, 296), (13, 7, 1, 296), (13, 7, 2, 296), (13, 7, 3, 296),
   (13, 7, 4, 296), (13, 7, 5, 296), (13, 7, 6, 215), (13, 8, 0, 243), (13, 8, 1, 243),
   (13, 8, 2, 243), (13, 8, 3, 243), (13, 8, 4, 243), (13, 8, 5, 243), (13, 8, 6, 243),
   (13, 8, 7, 168), (13, 9, 0, 185), (13, 9, 1, 185), (13, 9, 2, 185), (13, 9, 3, 185),
   (13, 9, 4, 185), (13, 9, 5, 185), (13, 9, 6, 185), (13, 9, 7, 185), (13, 9, 8, 115),
   (13, 10, 0, 126), (13, 10, 1, 126), (13, 10, 2, 126), (13, 10, 3, 126), (13, 10, 4, 126),
   (13, 10, 5, 126), (13, 10, 6, 126), (13, 10, 7, 126), (13, 10, 8, 103), (13, 10, 9, 57),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 41), (13, 11, 8, 34), (13, 11, 9, 22)]

theorem tableRppW_13_25_16_pass :
    ∀ e ∈ tableRppW_13_25_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((25 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 13/8`, `M = 512`. -/
def tableRppW_13_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 402), (13, 2, 1, 247), (13, 3, 0, 412), (13, 3, 1, 412),
   (13, 3, 2, 274), (13, 4, 0, 404), (13, 4, 1, 404), (13, 4, 2, 404), (13, 4, 3, 284),
   (13, 5, 0, 379), (13, 5, 1, 379), (13, 5, 2, 379), (13, 5, 3, 379), (13, 5, 4, 276),
   (13, 6, 0, 342), (13, 6, 1, 342), (13, 6, 2, 342), (13, 6, 3, 342), (13, 6, 4, 342),
   (13, 6, 5, 251), (13, 7, 0, 295), (13, 7, 1, 295), (13, 7, 2, 295), (13, 7, 3, 295),
   (13, 7, 4, 295), (13, 7, 5, 295), (13, 7, 6, 214), (13, 8, 0, 242), (13, 8, 1, 242),
   (13, 8, 2, 242), (13, 8, 3, 242), (13, 8, 4, 242), (13, 8, 5, 242), (13, 8, 6, 242),
   (13, 8, 7, 167), (13, 9, 0, 184), (13, 9, 1, 184), (13, 9, 2, 184), (13, 9, 3, 184),
   (13, 9, 4, 184), (13, 9, 5, 184), (13, 9, 6, 184), (13, 9, 7, 184), (13, 9, 8, 114),
   (13, 10, 0, 125), (13, 10, 1, 125), (13, 10, 2, 125), (13, 10, 3, 125), (13, 10, 4, 125),
   (13, 10, 5, 125), (13, 10, 6, 125), (13, 10, 7, 125), (13, 10, 8, 102), (13, 10, 9, 56),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 40), (13, 11, 8, 33), (13, 11, 9, 21)]

theorem tableRppW_13_13_8_pass :
    ∀ e ∈ tableRppW_13_13_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 27/16`, `M = 512`. -/
def tableRppW_13_27_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 402), (13, 2, 1, 247), (13, 3, 0, 411), (13, 3, 1, 411),
   (13, 3, 2, 274), (13, 4, 0, 403), (13, 4, 1, 403), (13, 4, 2, 403), (13, 4, 3, 283),
   (13, 5, 0, 378), (13, 5, 1, 378), (13, 5, 2, 378), (13, 5, 3, 378), (13, 5, 4, 275),
   (13, 6, 0, 340), (13, 6, 1, 340), (13, 6, 2, 340), (13, 6, 3, 340), (13, 6, 4, 340),
   (13, 6, 5, 250), (13, 7, 0, 294), (13, 7, 1, 294), (13, 7, 2, 294), (13, 7, 3, 294),
   (13, 7, 4, 294), (13, 7, 5, 294), (13, 7, 6, 212), (13, 8, 0, 241), (13, 8, 1, 241),
   (13, 8, 2, 241), (13, 8, 3, 241), (13, 8, 4, 241), (13, 8, 5, 241), (13, 8, 6, 241),
   (13, 8, 7, 166), (13, 9, 0, 183), (13, 9, 1, 183), (13, 9, 2, 183), (13, 9, 3, 183),
   (13, 9, 4, 183), (13, 9, 5, 183), (13, 9, 6, 183), (13, 9, 7, 183), (13, 9, 8, 113),
   (13, 10, 0, 124), (13, 10, 1, 124), (13, 10, 2, 124), (13, 10, 3, 124), (13, 10, 4, 124),
   (13, 10, 5, 124), (13, 10, 6, 124), (13, 10, 7, 124), (13, 10, 8, 101), (13, 10, 9, 55),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 39), (13, 11, 8, 32), (13, 11, 9, 20)]

theorem tableRppW_13_27_16_pass :
    ∀ e ∈ tableRppW_13_27_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((27 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 7/4`, `M = 512`. -/
def tableRppW_13_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 402), (13, 2, 1, 247), (13, 3, 0, 410), (13, 3, 1, 410),
   (13, 3, 2, 274), (13, 4, 0, 401), (13, 4, 1, 401), (13, 4, 2, 401), (13, 4, 3, 282),
   (13, 5, 0, 376), (13, 5, 1, 376), (13, 5, 2, 376), (13, 5, 3, 376), (13, 5, 4, 273),
   (13, 6, 0, 339), (13, 6, 1, 339), (13, 6, 2, 339), (13, 6, 3, 339), (13, 6, 4, 339),
   (13, 6, 5, 248), (13, 7, 0, 293), (13, 7, 1, 293), (13, 7, 2, 293), (13, 7, 3, 293),
   (13, 7, 4, 293), (13, 7, 5, 293), (13, 7, 6, 211), (13, 8, 0, 239), (13, 8, 1, 239),
   (13, 8, 2, 239), (13, 8, 3, 239), (13, 8, 4, 239), (13, 8, 5, 239), (13, 8, 6, 239),
   (13, 8, 7, 165), (13, 9, 0, 182), (13, 9, 1, 182), (13, 9, 2, 182), (13, 9, 3, 182),
   (13, 9, 4, 182), (13, 9, 5, 182), (13, 9, 6, 182), (13, 9, 7, 182), (13, 9, 8, 111),
   (13, 10, 0, 124), (13, 10, 1, 124), (13, 10, 2, 124), (13, 10, 3, 124), (13, 10, 4, 124),
   (13, 10, 5, 124), (13, 10, 6, 124), (13, 10, 7, 124), (13, 10, 8, 100), (13, 10, 9, 54),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 38), (13, 11, 8, 31), (13, 11, 9, 19)]

theorem tableRppW_13_7_4_pass :
    ∀ e ∈ tableRppW_13_7_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 29/16`, `M = 512`. -/
def tableRppW_13_29_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 409), (13, 3, 1, 409),
   (13, 3, 2, 273), (13, 4, 0, 400), (13, 4, 1, 400), (13, 4, 2, 400), (13, 4, 3, 281),
   (13, 5, 0, 375), (13, 5, 1, 375), (13, 5, 2, 375), (13, 5, 3, 375), (13, 5, 4, 272),
   (13, 6, 0, 338), (13, 6, 1, 338), (13, 6, 2, 338), (13, 6, 3, 338), (13, 6, 4, 338),
   (13, 6, 5, 247), (13, 7, 0, 291), (13, 7, 1, 291), (13, 7, 2, 291), (13, 7, 3, 291),
   (13, 7, 4, 291), (13, 7, 5, 291), (13, 7, 6, 210), (13, 8, 0, 238), (13, 8, 1, 238),
   (13, 8, 2, 238), (13, 8, 3, 238), (13, 8, 4, 238), (13, 8, 5, 238), (13, 8, 6, 238),
   (13, 8, 7, 163), (13, 9, 0, 181), (13, 9, 1, 181), (13, 9, 2, 181), (13, 9, 3, 181),
   (13, 9, 4, 181), (13, 9, 5, 181), (13, 9, 6, 181), (13, 9, 7, 181), (13, 9, 8, 110),
   (13, 10, 0, 123), (13, 10, 1, 123), (13, 10, 2, 123), (13, 10, 3, 123), (13, 10, 4, 123),
   (13, 10, 5, 123), (13, 10, 6, 123), (13, 10, 7, 123), (13, 10, 8, 99), (13, 10, 9, 53),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 38), (13, 11, 8, 30), (13, 11, 9, 18)]

theorem tableRppW_13_29_16_pass :
    ∀ e ∈ tableRppW_13_29_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((29 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 15/8`, `M = 512`. -/
def tableRppW_13_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 408), (13, 3, 1, 408),
   (13, 3, 2, 273), (13, 4, 0, 399), (13, 4, 1, 399), (13, 4, 2, 399), (13, 4, 3, 280),
   (13, 5, 0, 374), (13, 5, 1, 374), (13, 5, 2, 374), (13, 5, 3, 374), (13, 5, 4, 271),
   (13, 6, 0, 337), (13, 6, 1, 337), (13, 6, 2, 337), (13, 6, 3, 337), (13, 6, 4, 337),
   (13, 6, 5, 246), (13, 7, 0, 290), (13, 7, 1, 290), (13, 7, 2, 290), (13, 7, 3, 290),
   (13, 7, 4, 290), (13, 7, 5, 290), (13, 7, 6, 209), (13, 8, 0, 237), (13, 8, 1, 237),
   (13, 8, 2, 237), (13, 8, 3, 237), (13, 8, 4, 237), (13, 8, 5, 237), (13, 8, 6, 237),
   (13, 8, 7, 162), (13, 9, 0, 180), (13, 9, 1, 180), (13, 9, 2, 180), (13, 9, 3, 180),
   (13, 9, 4, 180), (13, 9, 5, 180), (13, 9, 6, 180), (13, 9, 7, 180), (13, 9, 8, 109),
   (13, 10, 0, 122), (13, 10, 1, 122), (13, 10, 2, 122), (13, 10, 3, 122), (13, 10, 4, 122),
   (13, 10, 5, 122), (13, 10, 6, 122), (13, 10, 7, 122), (13, 10, 8, 98), (13, 10, 9, 52),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 42), (13, 11, 7, 37), (13, 11, 8, 30), (13, 11, 9, 18)]

theorem tableRppW_13_15_8_pass :
    ∀ e ∈ tableRppW_13_15_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 31/16`, `M = 512`. -/
def tableRppW_13_31_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 406), (13, 3, 1, 406),
   (13, 3, 2, 273), (13, 4, 0, 398), (13, 4, 1, 398), (13, 4, 2, 398), (13, 4, 3, 278),
   (13, 5, 0, 373), (13, 5, 1, 373), (13, 5, 2, 373), (13, 5, 3, 373), (13, 5, 4, 270),
   (13, 6, 0, 336), (13, 6, 1, 336), (13, 6, 2, 336), (13, 6, 3, 336), (13, 6, 4, 336),
   (13, 6, 5, 245), (13, 7, 0, 289), (13, 7, 1, 289), (13, 7, 2, 289), (13, 7, 3, 289),
   (13, 7, 4, 289), (13, 7, 5, 289), (13, 7, 6, 208), (13, 8, 0, 236), (13, 8, 1, 236),
   (13, 8, 2, 236), (13, 8, 3, 236), (13, 8, 4, 236), (13, 8, 5, 236), (13, 8, 6, 236),
   (13, 8, 7, 161), (13, 9, 0, 179), (13, 9, 1, 179), (13, 9, 2, 179), (13, 9, 3, 179),
   (13, 9, 4, 179), (13, 9, 5, 179), (13, 9, 6, 179), (13, 9, 7, 179), (13, 9, 8, 108),
   (13, 10, 0, 121), (13, 10, 1, 121), (13, 10, 2, 121), (13, 10, 3, 121), (13, 10, 4, 121),
   (13, 10, 5, 121), (13, 10, 6, 121), (13, 10, 7, 121), (13, 10, 8, 98), (13, 10, 9, 51),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 41), (13, 11, 7, 36), (13, 11, 8, 29), (13, 11, 9, 17)]

theorem tableRppW_13_31_16_pass :
    ∀ e ∈ tableRppW_13_31_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 33/16`, `M = 512`. -/
def tableRppW_13_33_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 404), (13, 3, 1, 404),
   (13, 3, 2, 273), (13, 4, 0, 395), (13, 4, 1, 395), (13, 4, 2, 395), (13, 4, 3, 276),
   (13, 5, 0, 371), (13, 5, 1, 371), (13, 5, 2, 371), (13, 5, 3, 371), (13, 5, 4, 267),
   (13, 6, 0, 333), (13, 6, 1, 333), (13, 6, 2, 333), (13, 6, 3, 333), (13, 6, 4, 333),
   (13, 6, 5, 243), (13, 7, 0, 287), (13, 7, 1, 287), (13, 7, 2, 287), (13, 7, 3, 287),
   (13, 7, 4, 287), (13, 7, 5, 287), (13, 7, 6, 205), (13, 8, 0, 234), (13, 8, 1, 234),
   (13, 8, 2, 234), (13, 8, 3, 234), (13, 8, 4, 234), (13, 8, 5, 234), (13, 8, 6, 234),
   (13, 8, 7, 159), (13, 9, 0, 177), (13, 9, 1, 177), (13, 9, 2, 177), (13, 9, 3, 177),
   (13, 9, 4, 177), (13, 9, 5, 177), (13, 9, 6, 177), (13, 9, 7, 177), (13, 9, 8, 106),
   (13, 10, 0, 120), (13, 10, 1, 120), (13, 10, 2, 120), (13, 10, 3, 120), (13, 10, 4, 120),
   (13, 10, 5, 120), (13, 10, 6, 120), (13, 10, 7, 120), (13, 10, 8, 96), (13, 10, 9, 49),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 40), (13, 11, 7, 35), (13, 11, 8, 28), (13, 11, 9, 15)]

theorem tableRppW_13_33_16_pass :
    ∀ e ∈ tableRppW_13_33_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((33 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 9/4`, `M = 512`. -/
def tableRppW_13_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 402), (13, 3, 1, 402),
   (13, 3, 2, 273), (13, 4, 0, 392), (13, 4, 1, 392), (13, 4, 2, 392), (13, 4, 3, 274),
   (13, 5, 0, 367), (13, 5, 1, 367), (13, 5, 2, 367), (13, 5, 3, 367), (13, 5, 4, 264),
   (13, 6, 0, 330), (13, 6, 1, 330), (13, 6, 2, 330), (13, 6, 3, 330), (13, 6, 4, 330),
   (13, 6, 5, 239), (13, 7, 0, 284), (13, 7, 1, 284), (13, 7, 2, 284), (13, 7, 3, 284),
   (13, 7, 4, 284), (13, 7, 5, 284), (13, 7, 6, 202), (13, 8, 0, 231), (13, 8, 1, 231),
   (13, 8, 2, 231), (13, 8, 3, 231), (13, 8, 4, 231), (13, 8, 5, 231), (13, 8, 6, 231),
   (13, 8, 7, 156), (13, 9, 0, 175), (13, 9, 1, 175), (13, 9, 2, 175), (13, 9, 3, 175),
   (13, 9, 4, 175), (13, 9, 5, 175), (13, 9, 6, 175), (13, 9, 7, 175), (13, 9, 8, 103),
   (13, 10, 0, 118), (13, 10, 1, 118), (13, 10, 2, 118), (13, 10, 3, 118), (13, 10, 4, 118),
   (13, 10, 5, 118), (13, 10, 6, 118), (13, 10, 7, 118), (13, 10, 8, 94), (13, 10, 9, 47),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 42), (13, 11, 6, 38), (13, 11, 7, 33), (13, 11, 8, 26), (13, 11, 9, 14)]

theorem tableRppW_13_9_4_pass :
    ∀ e ∈ tableRppW_13_9_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 39/16`, `M = 512`. -/
def tableRppW_13_39_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 400), (13, 3, 1, 400),
   (13, 3, 2, 273), (13, 4, 0, 389), (13, 4, 1, 389), (13, 4, 2, 389), (13, 4, 3, 272),
   (13, 5, 0, 364), (13, 5, 1, 364), (13, 5, 2, 364), (13, 5, 3, 364), (13, 5, 4, 261),
   (13, 6, 0, 327), (13, 6, 1, 327), (13, 6, 2, 327), (13, 6, 3, 327), (13, 6, 4, 327),
   (13, 6, 5, 236), (13, 7, 0, 281), (13, 7, 1, 281), (13, 7, 2, 281), (13, 7, 3, 281),
   (13, 7, 4, 281), (13, 7, 5, 281), (13, 7, 6, 199), (13, 8, 0, 229), (13, 8, 1, 229),
   (13, 8, 2, 229), (13, 8, 3, 229), (13, 8, 4, 229), (13, 8, 5, 229), (13, 8, 6, 229),
   (13, 8, 7, 153), (13, 9, 0, 173), (13, 9, 1, 173), (13, 9, 2, 173), (13, 9, 3, 173),
   (13, 9, 4, 173), (13, 9, 5, 173), (13, 9, 6, 173), (13, 9, 7, 173), (13, 9, 8, 101),
   (13, 10, 0, 116), (13, 10, 1, 116), (13, 10, 2, 116), (13, 10, 3, 116), (13, 10, 4, 116),
   (13, 10, 5, 116), (13, 10, 6, 116), (13, 10, 7, 116), (13, 10, 8, 92), (13, 10, 9, 45),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 41), (13, 11, 6, 37), (13, 11, 7, 32), (13, 11, 8, 24), (13, 11, 9, 12)]

theorem tableRppW_13_39_16_pass :
    ∀ e ∈ tableRppW_13_39_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((39 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 43/16`, `M = 512`. -/
def tableRppW_13_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 399), (13, 3, 1, 399),
   (13, 3, 2, 273), (13, 4, 0, 386), (13, 4, 1, 386), (13, 4, 2, 386), (13, 4, 3, 271),
   (13, 5, 0, 361), (13, 5, 1, 361), (13, 5, 2, 361), (13, 5, 3, 361), (13, 5, 4, 258),
   (13, 6, 0, 324), (13, 6, 1, 324), (13, 6, 2, 324), (13, 6, 3, 324), (13, 6, 4, 324),
   (13, 6, 5, 233), (13, 7, 0, 278), (13, 7, 1, 278), (13, 7, 2, 278), (13, 7, 3, 278),
   (13, 7, 4, 278), (13, 7, 5, 278), (13, 7, 6, 196), (13, 8, 0, 226), (13, 8, 1, 226),
   (13, 8, 2, 226), (13, 8, 3, 226), (13, 8, 4, 226), (13, 8, 5, 226), (13, 8, 6, 226),
   (13, 8, 7, 150), (13, 9, 0, 170), (13, 9, 1, 170), (13, 9, 2, 170), (13, 9, 3, 170),
   (13, 9, 4, 170), (13, 9, 5, 170), (13, 9, 6, 170), (13, 9, 7, 170), (13, 9, 8, 98),
   (13, 10, 0, 114), (13, 10, 1, 114), (13, 10, 2, 114), (13, 10, 3, 114), (13, 10, 4, 114),
   (13, 10, 5, 114), (13, 10, 6, 114), (13, 10, 7, 114), (13, 10, 8, 90), (13, 10, 9, 42),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 42),
   (13, 11, 5, 39), (13, 11, 6, 35), (13, 11, 7, 30), (13, 11, 8, 22), (13, 11, 9, 10)]

theorem tableRppW_13_43_16_pass :
    ∀ e ∈ tableRppW_13_43_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 45/16`, `M = 512`. -/
def tableRppW_13_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 399), (13, 3, 1, 399),
   (13, 3, 2, 273), (13, 4, 0, 384), (13, 4, 1, 384), (13, 4, 2, 384), (13, 4, 3, 271),
   (13, 5, 0, 359), (13, 5, 1, 359), (13, 5, 2, 359), (13, 5, 3, 359), (13, 5, 4, 256),
   (13, 6, 0, 322), (13, 6, 1, 322), (13, 6, 2, 322), (13, 6, 3, 322), (13, 6, 4, 322),
   (13, 6, 5, 231), (13, 7, 0, 276), (13, 7, 1, 276), (13, 7, 2, 276), (13, 7, 3, 276),
   (13, 7, 4, 276), (13, 7, 5, 276), (13, 7, 6, 194), (13, 8, 0, 224), (13, 8, 1, 224),
   (13, 8, 2, 224), (13, 8, 3, 224), (13, 8, 4, 224), (13, 8, 5, 224), (13, 8, 6, 224),
   (13, 8, 7, 148), (13, 9, 0, 169), (13, 9, 1, 169), (13, 9, 2, 169), (13, 9, 3, 169),
   (13, 9, 4, 169), (13, 9, 5, 169), (13, 9, 6, 169), (13, 9, 7, 169), (13, 9, 8, 96),
   (13, 10, 0, 113), (13, 10, 1, 113), (13, 10, 2, 113), (13, 10, 3, 113), (13, 10, 4, 113),
   (13, 10, 5, 113), (13, 10, 6, 113), (13, 10, 7, 113), (13, 10, 8, 89), (13, 10, 9, 41),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 41),
   (13, 11, 5, 38), (13, 11, 6, 34), (13, 11, 7, 29), (13, 11, 8, 22), (13, 11, 9, 9)]

theorem tableRppW_13_45_16_pass :
    ∀ e ∈ tableRppW_13_45_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 49/16`, `M = 512`. -/
def tableRppW_13_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 399), (13, 3, 1, 399),
   (13, 3, 2, 273), (13, 4, 0, 381), (13, 4, 1, 381), (13, 4, 2, 381), (13, 4, 3, 271),
   (13, 5, 0, 356), (13, 5, 1, 356), (13, 5, 2, 356), (13, 5, 3, 356), (13, 5, 4, 253),
   (13, 6, 0, 319), (13, 6, 1, 319), (13, 6, 2, 319), (13, 6, 3, 319), (13, 6, 4, 319),
   (13, 6, 5, 228), (13, 7, 0, 274), (13, 7, 1, 274), (13, 7, 2, 274), (13, 7, 3, 274),
   (13, 7, 4, 274), (13, 7, 5, 274), (13, 7, 6, 191), (13, 8, 0, 222), (13, 8, 1, 222),
   (13, 8, 2, 222), (13, 8, 3, 222), (13, 8, 4, 222), (13, 8, 5, 222), (13, 8, 6, 222),
   (13, 8, 7, 146), (13, 9, 0, 167), (13, 9, 1, 167), (13, 9, 2, 167), (13, 9, 3, 167),
   (13, 9, 4, 167), (13, 9, 5, 167), (13, 9, 6, 167), (13, 9, 7, 167), (13, 9, 8, 94),
   (13, 10, 0, 111), (13, 10, 1, 111), (13, 10, 2, 111), (13, 10, 3, 111), (13, 10, 4, 111),
   (13, 10, 5, 111), (13, 10, 6, 111), (13, 10, 7, 111), (13, 10, 8, 87), (13, 10, 9, 39),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 42), (13, 11, 3, 42), (13, 11, 4, 39),
   (13, 11, 5, 37), (13, 11, 6, 33), (13, 11, 7, 28), (13, 11, 8, 20), (13, 11, 9, 8)]

theorem tableRppW_13_49_16_pass :
    ∀ e ∈ tableRppW_13_49_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 15/4`, `M = 512`. -/
def tableRppW_13_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 399), (13, 3, 1, 399),
   (13, 3, 2, 273), (13, 4, 0, 380), (13, 4, 1, 380), (13, 4, 2, 380), (13, 4, 3, 271),
   (13, 5, 0, 349), (13, 5, 1, 349), (13, 5, 2, 349), (13, 5, 3, 349), (13, 5, 4, 252),
   (13, 6, 0, 312), (13, 6, 1, 312), (13, 6, 2, 312), (13, 6, 3, 312), (13, 6, 4, 312),
   (13, 6, 5, 221), (13, 7, 0, 267), (13, 7, 1, 267), (13, 7, 2, 267), (13, 7, 3, 267),
   (13, 7, 4, 267), (13, 7, 5, 267), (13, 7, 6, 184), (13, 8, 0, 216), (13, 8, 1, 216),
   (13, 8, 2, 216), (13, 8, 3, 216), (13, 8, 4, 216), (13, 8, 5, 216), (13, 8, 6, 216),
   (13, 8, 7, 139), (13, 9, 0, 162), (13, 9, 1, 162), (13, 9, 2, 162), (13, 9, 3, 162),
   (13, 9, 4, 162), (13, 9, 5, 162), (13, 9, 6, 162), (13, 9, 7, 162), (13, 9, 8, 88),
   (13, 10, 0, 107), (13, 10, 1, 107), (13, 10, 2, 107), (13, 10, 3, 107), (13, 10, 4, 107),
   (13, 10, 5, 107), (13, 10, 6, 107), (13, 10, 7, 107), (13, 10, 8, 82), (13, 10, 9, 34),
   (13, 11, 0, 39), (13, 11, 1, 42), (13, 11, 2, 40), (13, 11, 3, 39), (13, 11, 4, 36),
   (13, 11, 5, 34), (13, 11, 6, 30), (13, 11, 7, 25), (13, 11, 8, 17), (13, 11, 9, 4)]

theorem tableRppW_13_15_4_pass :
    ∀ e ∈ tableRppW_13_15_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 65/16`, `M = 512`. -/
def tableRppW_13_65_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 399), (13, 3, 1, 399),
   (13, 3, 2, 273), (13, 4, 0, 380), (13, 4, 1, 380), (13, 4, 2, 380), (13, 4, 3, 271),
   (13, 5, 0, 348), (13, 5, 1, 348), (13, 5, 2, 348), (13, 5, 3, 348), (13, 5, 4, 252),
   (13, 6, 0, 309), (13, 6, 1, 309), (13, 6, 2, 309), (13, 6, 3, 309), (13, 6, 4, 309),
   (13, 6, 5, 220), (13, 7, 0, 264), (13, 7, 1, 264), (13, 7, 2, 264), (13, 7, 3, 264),
   (13, 7, 4, 264), (13, 7, 5, 264), (13, 7, 6, 181), (13, 8, 0, 214), (13, 8, 1, 214),
   (13, 8, 2, 214), (13, 8, 3, 214), (13, 8, 4, 214), (13, 8, 5, 214), (13, 8, 6, 214),
   (13, 8, 7, 136), (13, 9, 0, 160), (13, 9, 1, 160), (13, 9, 2, 160), (13, 9, 3, 160),
   (13, 9, 4, 160), (13, 9, 5, 160), (13, 9, 6, 160), (13, 9, 7, 160), (13, 9, 8, 86),
   (13, 10, 0, 105), (13, 10, 1, 105), (13, 10, 2, 105), (13, 10, 3, 105), (13, 10, 4, 105),
   (13, 10, 5, 105), (13, 10, 6, 105), (13, 10, 7, 105), (13, 10, 8, 81), (13, 10, 9, 32),
   (13, 11, 0, 39), (13, 11, 1, 41), (13, 11, 2, 39), (13, 11, 3, 38), (13, 11, 4, 35),
   (13, 11, 5, 32), (13, 11, 6, 29), (13, 11, 7, 23), (13, 11, 8, 16), (13, 11, 9, 3)]

theorem tableRppW_13_65_16_pass :
    ∀ e ∈ tableRppW_13_65_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((65 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 13`, `W_hi = 13/2`, `M = 512`. -/
def tableRppW_13_13_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 165), (13, 2, 0, 401), (13, 2, 1, 247), (13, 3, 0, 399), (13, 3, 1, 399),
   (13, 3, 2, 273), (13, 4, 0, 380), (13, 4, 1, 380), (13, 4, 2, 380), (13, 4, 3, 271),
   (13, 5, 0, 348), (13, 5, 1, 348), (13, 5, 2, 348), (13, 5, 3, 348), (13, 5, 4, 252),
   (13, 6, 0, 307), (13, 6, 1, 307), (13, 6, 2, 307), (13, 6, 3, 307), (13, 6, 4, 307),
   (13, 6, 5, 220), (13, 7, 0, 259), (13, 7, 1, 259), (13, 7, 2, 259), (13, 7, 3, 259),
   (13, 7, 4, 259), (13, 7, 5, 259), (13, 7, 6, 179), (13, 8, 0, 207), (13, 8, 1, 207),
   (13, 8, 2, 207), (13, 8, 3, 207), (13, 8, 4, 207), (13, 8, 5, 207), (13, 8, 6, 207),
   (13, 8, 7, 131), (13, 9, 0, 153), (13, 9, 1, 153), (13, 9, 2, 153), (13, 9, 3, 153),
   (13, 9, 4, 153), (13, 9, 5, 153), (13, 9, 6, 153), (13, 9, 7, 153), (13, 9, 8, 79),
   (13, 10, 0, 99), (13, 10, 1, 99), (13, 10, 2, 99), (13, 10, 3, 99), (13, 10, 4, 99),
   (13, 10, 5, 99), (13, 10, 6, 99), (13, 10, 7, 99), (13, 10, 8, 75), (13, 10, 9, 25),
   (13, 11, 0, 39), (13, 11, 1, 38), (13, 11, 2, 36), (13, 11, 3, 34), (13, 11, 4, 32),
   (13, 11, 5, 29), (13, 11, 6, 25), (13, 11, 7, 19), (13, 11, 8, 11)]

theorem tableRppW_13_13_2_pass :
    ∀ e ∈ tableRppW_13_13_2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((13 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 14`) -/

def certRowsW_14_31_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 0, 444), (14, 3, 1, 444)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c0_pass :
    ∀ e ∈ certRowsW_14_31_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 441), (14, 4, 1, 441), (14, 4, 2, 441), (14, 4, 3, 316)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c1_pass :
    ∀ e ∈ certRowsW_14_31_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 422), (14, 5, 1, 422), (14, 5, 2, 422), (14, 5, 3, 422), (14, 5, 4, 313)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c2_pass :
    ∀ e ∈ certRowsW_14_31_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 389), (14, 6, 1, 389), (14, 6, 2, 389), (14, 6, 3, 389), (14, 6, 4, 389),
   (14, 6, 5, 294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c3_pass :
    ∀ e ∈ certRowsW_14_31_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 346), (14, 7, 1, 346), (14, 7, 2, 346), (14, 7, 3, 346), (14, 7, 4, 346),
   (14, 7, 5, 346), (14, 7, 6, 261)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c4_pass :
    ∀ e ∈ certRowsW_14_31_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 296), (14, 8, 1, 296), (14, 8, 2, 296), (14, 8, 3, 296), (14, 8, 4, 296),
   (14, 8, 5, 296), (14, 8, 6, 296), (14, 8, 7, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c5_pass :
    ∀ e ∈ certRowsW_14_31_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 240), (14, 9, 1, 240), (14, 9, 2, 240), (14, 9, 3, 240), (14, 9, 4, 240),
   (14, 9, 5, 240), (14, 9, 6, 240), (14, 9, 7, 240), (14, 9, 8, 168)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c6_pass :
    ∀ e ∈ certRowsW_14_31_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 180), (14, 10, 1, 180), (14, 10, 2, 180), (14, 10, 3, 180), (14, 10, 4, 180),
   (14, 10, 5, 180), (14, 10, 6, 180), (14, 10, 7, 180), (14, 10, 8, 180), (14, 10, 9, 112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c7_pass :
    ∀ e ∈ certRowsW_14_31_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 121), (14, 11, 1, 121), (14, 11, 2, 121), (14, 11, 3, 121), (14, 11, 4, 121),
   (14, 11, 5, 121), (14, 11, 6, 121), (14, 11, 7, 121), (14, 11, 8, 121), (14, 11, 9, 98),
   (14, 11, 10, 52)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c8_pass :
    ∀ e ∈ certRowsW_14_31_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_31_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 8, 36)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_31_16_c9_pass :
    ∀ e ∈ certRowsW_14_31_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_31_16_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((31 : ℚ) / 16) by norm_num] at h

def certRowsW_14_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 0, 443), (14, 3, 1, 443)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c0_pass :
    ∀ e ∈ certRowsW_14_2_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 440), (14, 4, 1, 440), (14, 4, 2, 440), (14, 4, 3, 315)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c1_pass :
    ∀ e ∈ certRowsW_14_2_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 421), (14, 5, 1, 421), (14, 5, 2, 421), (14, 5, 3, 421), (14, 5, 4, 312)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c2_pass :
    ∀ e ∈ certRowsW_14_2_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 388), (14, 6, 1, 388), (14, 6, 2, 388), (14, 6, 3, 388), (14, 6, 4, 388),
   (14, 6, 5, 293)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c3_pass :
    ∀ e ∈ certRowsW_14_2_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c3 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 345), (14, 7, 1, 345), (14, 7, 2, 345), (14, 7, 3, 345), (14, 7, 4, 345),
   (14, 7, 5, 345), (14, 7, 6, 260)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c4_pass :
    ∀ e ∈ certRowsW_14_2_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c4 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 294), (14, 8, 1, 294), (14, 8, 2, 294), (14, 8, 3, 294), (14, 8, 4, 294),
   (14, 8, 5, 294), (14, 8, 6, 294), (14, 8, 7, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c5_pass :
    ∀ e ∈ certRowsW_14_2_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c5 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 238), (14, 9, 1, 238), (14, 9, 2, 238), (14, 9, 3, 238), (14, 9, 4, 238),
   (14, 9, 5, 238), (14, 9, 6, 238), (14, 9, 7, 238), (14, 9, 8, 166)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c6_pass :
    ∀ e ∈ certRowsW_14_2_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c6 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 179), (14, 10, 1, 179), (14, 10, 2, 179), (14, 10, 3, 179), (14, 10, 4, 179),
   (14, 10, 5, 179), (14, 10, 6, 179), (14, 10, 7, 179), (14, 10, 8, 179), (14, 10, 9, 110)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c7_pass :
    ∀ e ∈ certRowsW_14_2_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c7 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 120), (14, 11, 1, 120), (14, 11, 2, 120), (14, 11, 3, 120), (14, 11, 4, 120),
   (14, 11, 5, 120), (14, 11, 6, 120), (14, 11, 7, 120), (14, 11, 8, 120), (14, 11, 9, 97),
   (14, 11, 10, 51)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c8_pass :
    ∀ e ∈ certRowsW_14_2_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c8 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 7, 40), (14, 12, 8, 35), (14, 12, 9, 28), (14, 12, 10, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_2_1_c9_pass :
    ∀ e ∈ certRowsW_14_2_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c9 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 0, 438), (14, 3, 1, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c0_pass :
    ∀ e ∈ certRowsW_14_19_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 434), (14, 4, 1, 434), (14, 4, 2, 434), (14, 4, 3, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c1_pass :
    ∀ e ∈ certRowsW_14_19_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c1 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 414), (14, 5, 1, 414), (14, 5, 2, 414), (14, 5, 3, 414), (14, 5, 4, 306)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c2_pass :
    ∀ e ∈ certRowsW_14_19_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c2 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 381), (14, 6, 1, 381), (14, 6, 2, 381), (14, 6, 3, 381), (14, 6, 4, 381),
   (14, 6, 5, 286)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c3_pass :
    ∀ e ∈ certRowsW_14_19_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c3 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 339), (14, 7, 1, 339), (14, 7, 2, 339), (14, 7, 3, 339), (14, 7, 4, 339),
   (14, 7, 5, 339), (14, 7, 6, 253)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c4_pass :
    ∀ e ∈ certRowsW_14_19_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c4 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 288), (14, 8, 1, 288), (14, 8, 2, 288), (14, 8, 3, 288), (14, 8, 4, 288),
   (14, 8, 5, 288), (14, 8, 6, 288), (14, 8, 7, 211)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c5_pass :
    ∀ e ∈ certRowsW_14_19_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c5 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 233), (14, 9, 1, 233), (14, 9, 2, 233), (14, 9, 3, 233), (14, 9, 4, 233),
   (14, 9, 5, 233), (14, 9, 6, 233), (14, 9, 7, 233), (14, 9, 8, 160)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c6_pass :
    ∀ e ∈ certRowsW_14_19_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c6 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 175), (14, 10, 1, 175), (14, 10, 2, 175), (14, 10, 3, 175), (14, 10, 4, 175),
   (14, 10, 5, 175), (14, 10, 6, 175), (14, 10, 7, 175), (14, 10, 8, 175), (14, 10, 9, 105)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c7_pass :
    ∀ e ∈ certRowsW_14_19_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c7 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 116), (14, 11, 1, 116), (14, 11, 2, 116), (14, 11, 3, 116), (14, 11, 4, 116),
   (14, 11, 5, 116), (14, 11, 6, 116), (14, 11, 7, 116), (14, 11, 8, 116), (14, 11, 9, 93),
   (14, 11, 10, 47)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c8_pass :
    ∀ e ∈ certRowsW_14_19_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c8 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_19_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 6, 40), (14, 12, 7, 37), (14, 12, 8, 32), (14, 12, 9, 24), (14, 12, 10, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_19_8_c9_pass :
    ∀ e ∈ certRowsW_14_19_8_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c9 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 430), (14, 4, 1, 430), (14, 4, 2, 430)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c0_pass :
    ∀ e ∈ certRowsW_14_21_8_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 410), (14, 5, 1, 410), (14, 5, 2, 410), (14, 5, 3, 410), (14, 5, 4, 302)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c1_pass :
    ∀ e ∈ certRowsW_14_21_8_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c1 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 377), (14, 6, 1, 377), (14, 6, 2, 377), (14, 6, 3, 377), (14, 6, 4, 377),
   (14, 6, 5, 282)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c2_pass :
    ∀ e ∈ certRowsW_14_21_8_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c2 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 335), (14, 7, 1, 335), (14, 7, 2, 335), (14, 7, 3, 335), (14, 7, 4, 335),
   (14, 7, 5, 335), (14, 7, 6, 249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c3_pass :
    ∀ e ∈ certRowsW_14_21_8_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c3 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 285), (14, 8, 1, 285), (14, 8, 2, 285), (14, 8, 3, 285), (14, 8, 4, 285),
   (14, 8, 5, 285), (14, 8, 6, 285), (14, 8, 7, 207)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c4_pass :
    ∀ e ∈ certRowsW_14_21_8_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c4 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 230), (14, 9, 1, 230), (14, 9, 2, 230), (14, 9, 3, 230), (14, 9, 4, 230),
   (14, 9, 5, 230), (14, 9, 6, 230), (14, 9, 7, 230), (14, 9, 8, 157)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c5_pass :
    ∀ e ∈ certRowsW_14_21_8_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c5 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 172), (14, 10, 1, 172), (14, 10, 2, 172), (14, 10, 3, 172), (14, 10, 4, 172),
   (14, 10, 5, 172), (14, 10, 6, 172), (14, 10, 7, 172), (14, 10, 8, 172), (14, 10, 9, 102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c6_pass :
    ∀ e ∈ certRowsW_14_21_8_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c6 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 114), (14, 11, 1, 114), (14, 11, 2, 114), (14, 11, 3, 114), (14, 11, 4, 114),
   (14, 11, 5, 114), (14, 11, 6, 114), (14, 11, 7, 114), (14, 11, 8, 114), (14, 11, 10, 44)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c7_pass :
    ∀ e ∈ certRowsW_14_21_8_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c7 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_21_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 7, 35), (14, 12, 8, 30), (14, 12, 10, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_21_8_c8_pass :
    ∀ e ∈ certRowsW_14_21_8_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastWQ_sound 128 2 512 21 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_21_8_c8 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_14_43_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 429), (14, 4, 1, 429), (14, 4, 2, 429)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c0_pass :
    ∀ e ∈ certRowsW_14_43_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c0 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_43_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 409), (14, 5, 1, 409), (14, 5, 2, 409), (14, 5, 3, 409), (14, 5, 4, 301)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c1_pass :
    ∀ e ∈ certRowsW_14_43_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c1 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_43_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 376), (14, 6, 1, 376), (14, 6, 2, 376), (14, 6, 3, 376), (14, 6, 4, 376),
   (14, 6, 5, 281)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c2_pass :
    ∀ e ∈ certRowsW_14_43_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c2 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_43_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 334), (14, 7, 1, 334), (14, 7, 2, 334), (14, 7, 3, 334), (14, 7, 4, 334),
   (14, 7, 5, 334), (14, 7, 6, 248)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c3_pass :
    ∀ e ∈ certRowsW_14_43_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c3 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_43_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 284), (14, 8, 1, 284), (14, 8, 2, 284), (14, 8, 3, 284), (14, 8, 4, 284),
   (14, 8, 5, 284), (14, 8, 6, 284), (14, 8, 7, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c4_pass :
    ∀ e ∈ certRowsW_14_43_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c4 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_43_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 229), (14, 9, 1, 229), (14, 9, 2, 229), (14, 9, 3, 229), (14, 9, 4, 229),
   (14, 9, 5, 229), (14, 9, 6, 229), (14, 9, 7, 229), (14, 9, 8, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c5_pass :
    ∀ e ∈ certRowsW_14_43_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c5 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_43_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 171), (14, 10, 1, 171), (14, 10, 2, 171), (14, 10, 3, 171), (14, 10, 4, 171),
   (14, 10, 5, 171), (14, 10, 6, 171), (14, 10, 7, 171), (14, 10, 8, 171), (14, 10, 9, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c6_pass :
    ∀ e ∈ certRowsW_14_43_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c6 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_43_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 9, 90), (14, 11, 10, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c7_pass :
    ∀ e ∈ certRowsW_14_43_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c7 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_43_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 9, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_43_16_c8_pass :
    ∀ e ∈ certRowsW_14_43_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_43_16_c8 (by decide +kernel)
  rwa [show (((43 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((43 : ℚ) / 16) by norm_num] at h

def certRowsW_14_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 428), (14, 4, 1, 428), (14, 4, 2, 428)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_11_4_c0_pass :
    ∀ e ∈ certRowsW_14_11_4_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 408), (14, 5, 1, 408), (14, 5, 2, 408), (14, 5, 3, 408), (14, 5, 4, 300)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_11_4_c1_pass :
    ∀ e ∈ certRowsW_14_11_4_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_11_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 5, 280)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_11_4_c2_pass :
    ∀ e ∈ certRowsW_14_11_4_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_11_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 333), (14, 7, 1, 333), (14, 7, 2, 333), (14, 7, 3, 333), (14, 7, 4, 333),
   (14, 7, 5, 333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_11_4_c3_pass :
    ∀ e ∈ certRowsW_14_11_4_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_11_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 283), (14, 8, 1, 283), (14, 8, 2, 283), (14, 8, 3, 283), (14, 8, 4, 283),
   (14, 8, 5, 283), (14, 8, 6, 283), (14, 8, 7, 205)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_11_4_c4_pass :
    ∀ e ∈ certRowsW_14_11_4_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_11_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 8, 155)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_11_4_c5_pass :
    ∀ e ∈ certRowsW_14_11_4_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_11_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 113), (14, 11, 1, 113), (14, 11, 2, 113), (14, 11, 3, 113), (14, 11, 4, 113),
   (14, 11, 5, 113), (14, 11, 6, 113), (14, 11, 7, 113), (14, 11, 8, 113)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_11_4_c6_pass :
    ∀ e ∈ certRowsW_14_11_4_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_11_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 6, 38), (14, 12, 8, 29)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_11_4_c7_pass :
    ∀ e ∈ certRowsW_14_11_4_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastWQ_sound 128 2 512 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 0, 437), (14, 3, 1, 437)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c0_pass :
    ∀ e ∈ certRowsW_14_45_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 427), (14, 4, 1, 427), (14, 4, 2, 427), (14, 4, 3, 309)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c1_pass :
    ∀ e ∈ certRowsW_14_45_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 407), (14, 5, 1, 407), (14, 5, 2, 407), (14, 5, 3, 407), (14, 5, 4, 299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c2_pass :
    ∀ e ∈ certRowsW_14_45_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 375), (14, 6, 1, 375), (14, 6, 2, 375), (14, 6, 3, 375), (14, 6, 4, 375),
   (14, 6, 5, 279)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c3_pass :
    ∀ e ∈ certRowsW_14_45_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 332), (14, 7, 1, 332), (14, 7, 2, 332), (14, 7, 3, 332), (14, 7, 4, 332),
   (14, 7, 5, 332), (14, 7, 6, 247)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c4_pass :
    ∀ e ∈ certRowsW_14_45_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 282), (14, 8, 1, 282), (14, 8, 2, 282), (14, 8, 3, 282), (14, 8, 4, 282),
   (14, 8, 5, 282), (14, 8, 6, 282), (14, 8, 7, 204)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c5_pass :
    ∀ e ∈ certRowsW_14_45_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 228), (14, 9, 1, 228), (14, 9, 2, 228), (14, 9, 3, 228), (14, 9, 4, 228),
   (14, 9, 5, 228), (14, 9, 6, 228), (14, 9, 7, 228), (14, 9, 8, 154)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c6_pass :
    ∀ e ∈ certRowsW_14_45_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 170), (14, 10, 1, 170), (14, 10, 2, 170), (14, 10, 3, 170), (14, 10, 4, 170),
   (14, 10, 5, 170), (14, 10, 6, 170), (14, 10, 7, 170), (14, 10, 8, 170), (14, 10, 9, 100)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c7_pass :
    ∀ e ∈ certRowsW_14_45_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 112), (14, 11, 1, 112), (14, 11, 2, 112), (14, 11, 3, 112), (14, 11, 4, 112),
   (14, 11, 5, 112), (14, 11, 6, 112), (14, 11, 7, 112), (14, 11, 8, 112), (14, 11, 9, 89),
   (14, 11, 10, 42)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c8_pass :
    ∀ e ∈ certRowsW_14_45_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 5, 40), (14, 12, 6, 37), (14, 12, 7, 34), (14, 12, 9, 21), (14, 12, 10, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_45_16_c9_pass :
    ∀ e ∈ certRowsW_14_45_16_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 425), (14, 4, 1, 425), (14, 4, 2, 425)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c0_pass :
    ∀ e ∈ certRowsW_14_47_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c0 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 405), (14, 5, 1, 405), (14, 5, 2, 405), (14, 5, 3, 405), (14, 5, 4, 297)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c1_pass :
    ∀ e ∈ certRowsW_14_47_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c1 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 373), (14, 6, 1, 373), (14, 6, 2, 373), (14, 6, 3, 373), (14, 6, 4, 373),
   (14, 6, 5, 277)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c2_pass :
    ∀ e ∈ certRowsW_14_47_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c2 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 331), (14, 7, 1, 331), (14, 7, 2, 331), (14, 7, 3, 331), (14, 7, 4, 331),
   (14, 7, 5, 331), (14, 7, 6, 245)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c3_pass :
    ∀ e ∈ certRowsW_14_47_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c3 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 281), (14, 8, 1, 281), (14, 8, 2, 281), (14, 8, 3, 281), (14, 8, 4, 281),
   (14, 8, 5, 281), (14, 8, 6, 281), (14, 8, 7, 203)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c4_pass :
    ∀ e ∈ certRowsW_14_47_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c4 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 226), (14, 9, 1, 226), (14, 9, 2, 226), (14, 9, 3, 226), (14, 9, 4, 226),
   (14, 9, 5, 226), (14, 9, 6, 226), (14, 9, 7, 226), (14, 9, 8, 153)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c5_pass :
    ∀ e ∈ certRowsW_14_47_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c5 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 169), (14, 10, 1, 169), (14, 10, 2, 169), (14, 10, 3, 169), (14, 10, 4, 169),
   (14, 10, 5, 169), (14, 10, 6, 169), (14, 10, 7, 169), (14, 10, 8, 169), (14, 10, 9, 98)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c6_pass :
    ∀ e ∈ certRowsW_14_47_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c6 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 111), (14, 11, 1, 111), (14, 11, 2, 111), (14, 11, 3, 111), (14, 11, 4, 111),
   (14, 11, 5, 111), (14, 11, 6, 111), (14, 11, 7, 111), (14, 11, 8, 111), (14, 11, 9, 88),
   (14, 11, 10, 41)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c7_pass :
    ∀ e ∈ certRowsW_14_47_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c7 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_47_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 5, 39), (14, 12, 6, 36), (14, 12, 7, 33), (14, 12, 8, 28), (14, 12, 9, 20),
   (14, 12, 10, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_47_16_c8_pass :
    ∀ e ∈ certRowsW_14_47_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_47_16_c8 (by decide +kernel)
  rwa [show (((47 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((47 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 423), (14, 4, 1, 423), (14, 4, 2, 423)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c0_pass :
    ∀ e ∈ certRowsW_14_51_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c0 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 402), (14, 5, 1, 402), (14, 5, 2, 402), (14, 5, 3, 402), (14, 5, 4, 295)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c1_pass :
    ∀ e ∈ certRowsW_14_51_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c1 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 370), (14, 6, 1, 370), (14, 6, 2, 370), (14, 6, 3, 370), (14, 6, 4, 370),
   (14, 6, 5, 274)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c2_pass :
    ∀ e ∈ certRowsW_14_51_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c2 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 327), (14, 7, 1, 327), (14, 7, 2, 327), (14, 7, 3, 327), (14, 7, 4, 327),
   (14, 7, 5, 327), (14, 7, 6, 242)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c3_pass :
    ∀ e ∈ certRowsW_14_51_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c3 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 278), (14, 8, 1, 278), (14, 8, 2, 278), (14, 8, 3, 278), (14, 8, 4, 278),
   (14, 8, 5, 278), (14, 8, 6, 278), (14, 8, 7, 199)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c4_pass :
    ∀ e ∈ certRowsW_14_51_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c4 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 224), (14, 9, 1, 224), (14, 9, 2, 224), (14, 9, 3, 224), (14, 9, 4, 224),
   (14, 9, 5, 224), (14, 9, 6, 224), (14, 9, 7, 224), (14, 9, 8, 150)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c5_pass :
    ∀ e ∈ certRowsW_14_51_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c5 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 167), (14, 10, 1, 167), (14, 10, 2, 167), (14, 10, 3, 167), (14, 10, 4, 167),
   (14, 10, 5, 167), (14, 10, 6, 167), (14, 10, 7, 167), (14, 10, 8, 167), (14, 10, 9, 96)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c6_pass :
    ∀ e ∈ certRowsW_14_51_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c6 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 110), (14, 11, 1, 110), (14, 11, 2, 110), (14, 11, 3, 110), (14, 11, 4, 110),
   (14, 11, 5, 110), (14, 11, 6, 110), (14, 11, 7, 110), (14, 11, 8, 110), (14, 11, 9, 86),
   (14, 11, 10, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c7_pass :
    ∀ e ∈ certRowsW_14_51_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c7 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_51_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 3, 40), (14, 12, 4, 40), (14, 12, 5, 38), (14, 12, 6, 35), (14, 12, 7, 31),
   (14, 12, 8, 26), (14, 12, 9, 19), (14, 12, 10, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_51_16_c8_pass :
    ∀ e ∈ certRowsW_14_51_16_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_51_16_c8 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_14_61_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 396), (14, 5, 1, 396), (14, 5, 2, 396), (14, 5, 3, 396)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_61_16_c0_pass :
    ∀ e ∈ certRowsW_14_61_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_61_16_c0 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_14_61_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 363), (14, 6, 1, 363), (14, 6, 2, 363), (14, 6, 3, 363), (14, 6, 4, 363),
   (14, 6, 5, 268)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_61_16_c1_pass :
    ∀ e ∈ certRowsW_14_61_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_61_16_c1 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_14_61_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 321), (14, 7, 1, 321), (14, 7, 2, 321), (14, 7, 3, 321), (14, 7, 4, 321),
   (14, 7, 5, 321), (14, 7, 6, 235)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_61_16_c2_pass :
    ∀ e ∈ certRowsW_14_61_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_61_16_c2 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_14_61_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 272), (14, 8, 1, 272), (14, 8, 2, 272), (14, 8, 3, 272), (14, 8, 4, 272),
   (14, 8, 5, 272), (14, 8, 6, 272), (14, 8, 7, 193)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_61_16_c3_pass :
    ∀ e ∈ certRowsW_14_61_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_61_16_c3 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_14_61_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 218), (14, 9, 1, 218), (14, 9, 2, 218), (14, 9, 3, 218), (14, 9, 4, 218),
   (14, 9, 5, 218), (14, 9, 6, 218), (14, 9, 7, 218), (14, 9, 8, 144)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_61_16_c4_pass :
    ∀ e ∈ certRowsW_14_61_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_61_16_c4 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_14_61_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 162), (14, 10, 1, 162), (14, 10, 2, 162), (14, 10, 3, 162), (14, 10, 4, 162),
   (14, 10, 5, 162), (14, 10, 6, 162), (14, 10, 7, 162), (14, 10, 8, 162), (14, 10, 9, 90)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_61_16_c5_pass :
    ∀ e ∈ certRowsW_14_61_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_61_16_c5 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_14_61_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 9, 82), (14, 11, 10, 34)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_61_16_c6_pass :
    ∀ e ∈ certRowsW_14_61_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_61_16_c6 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_14_61_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 4, 38), (14, 12, 7, 29), (14, 12, 9, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_61_16_c7_pass :
    ∀ e ∈ certRowsW_14_61_16_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_61_16_c7 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_14_63_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 361), (14, 6, 1, 361), (14, 6, 2, 361), (14, 6, 3, 361), (14, 6, 4, 361)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_63_16_c0_pass :
    ∀ e ∈ certRowsW_14_63_16_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_63_16_c0 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_14_63_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 320), (14, 7, 1, 320), (14, 7, 2, 320), (14, 7, 3, 320), (14, 7, 4, 320),
   (14, 7, 5, 320), (14, 7, 6, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_63_16_c1_pass :
    ∀ e ∈ certRowsW_14_63_16_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_63_16_c1 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_14_63_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 271), (14, 8, 1, 271), (14, 8, 2, 271), (14, 8, 3, 271), (14, 8, 4, 271),
   (14, 8, 5, 271), (14, 8, 6, 271), (14, 8, 7, 192)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_63_16_c2_pass :
    ∀ e ∈ certRowsW_14_63_16_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_63_16_c2 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_14_63_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 217), (14, 9, 1, 217), (14, 9, 2, 217), (14, 9, 3, 217), (14, 9, 4, 217),
   (14, 9, 5, 217), (14, 9, 6, 217), (14, 9, 7, 217), (14, 9, 8, 143)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_63_16_c3_pass :
    ∀ e ∈ certRowsW_14_63_16_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_63_16_c3 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_14_63_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 161), (14, 10, 1, 161), (14, 10, 2, 161), (14, 10, 3, 161), (14, 10, 4, 161),
   (14, 10, 5, 161), (14, 10, 6, 161), (14, 10, 7, 161), (14, 10, 8, 161), (14, 10, 9, 89)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_63_16_c4_pass :
    ∀ e ∈ certRowsW_14_63_16_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_63_16_c4 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_14_63_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 106), (14, 11, 1, 106), (14, 11, 2, 106), (14, 11, 3, 106), (14, 11, 4, 106),
   (14, 11, 5, 106), (14, 11, 6, 106), (14, 11, 7, 106), (14, 11, 8, 106), (14, 11, 9, 81),
   (14, 11, 10, 33)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_63_16_c5_pass :
    ∀ e ∈ certRowsW_14_63_16_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_63_16_c5 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_14_63_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 39), (14, 12, 4, 37), (14, 12, 5, 35),
   (14, 12, 6, 32), (14, 12, 7, 28), (14, 12, 8, 23), (14, 12, 9, 15), (14, 12, 10, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_63_16_c6_pass :
    ∀ e ∈ certRowsW_14_63_16_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  have h := rppPassTableFastWQ_sound 128 2 512 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_63_16_c6 (by decide +kernel)
  rwa [show (((63 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((63 : ℚ) / 16) by norm_num] at h

def certRowsW_14_7_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c0_pass :
    ∀ e ∈ certRowsW_14_7_1_c0, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 2, 0, 432), (14, 2, 1, 268)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c1_pass :
    ∀ e ∈ certRowsW_14_7_1_c1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 0, 436), (14, 3, 1, 436), (14, 3, 2, 304)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c2_pass :
    ∀ e ∈ certRowsW_14_7_1_c2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 422), (14, 4, 1, 422), (14, 4, 2, 422), (14, 4, 3, 308)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c3_pass :
    ∀ e ∈ certRowsW_14_7_1_c3, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 395), (14, 5, 1, 395), (14, 5, 2, 395), (14, 5, 3, 395), (14, 5, 4, 294)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c4_pass :
    ∀ e ∈ certRowsW_14_7_1_c4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 357), (14, 6, 1, 357), (14, 6, 2, 357), (14, 6, 3, 357), (14, 6, 4, 357),
   (14, 6, 5, 267)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c5_pass :
    ∀ e ∈ certRowsW_14_7_1_c5, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 312), (14, 7, 1, 312), (14, 7, 2, 312), (14, 7, 3, 312), (14, 7, 4, 312),
   (14, 7, 5, 312), (14, 7, 6, 229)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c6_pass :
    ∀ e ∈ certRowsW_14_7_1_c6, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 261), (14, 8, 1, 261), (14, 8, 2, 261), (14, 8, 3, 261), (14, 8, 4, 261),
   (14, 8, 5, 261), (14, 8, 6, 261), (14, 8, 7, 184)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c7_pass :
    ∀ e ∈ certRowsW_14_7_1_c7, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 207), (14, 9, 1, 207), (14, 9, 2, 207), (14, 9, 3, 207), (14, 9, 4, 207),
   (14, 9, 5, 207), (14, 9, 6, 207), (14, 9, 7, 207), (14, 9, 8, 133)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c8_pass :
    ∀ e ∈ certRowsW_14_7_1_c8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 151), (14, 10, 1, 151), (14, 10, 2, 151), (14, 10, 3, 151), (14, 10, 4, 151),
   (14, 10, 5, 151), (14, 10, 6, 151), (14, 10, 7, 151), (14, 10, 8, 151), (14, 10, 9, 79)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c9_pass :
    ∀ e ∈ certRowsW_14_7_1_c9, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 97), (14, 11, 1, 97), (14, 11, 2, 97), (14, 11, 3, 97), (14, 11, 4, 97),
   (14, 11, 5, 97), (14, 11, 6, 97), (14, 11, 7, 97), (14, 11, 8, 97), (14, 11, 9, 73),
   (14, 11, 10, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c10_pass :
    ∀ e ∈ certRowsW_14_7_1_c10, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 0, 38), (14, 12, 1, 37), (14, 12, 2, 36), (14, 12, 3, 34), (14, 12, 4, 32),
   (14, 12, 5, 30), (14, 12, 6, 27), (14, 12, 7, 23), (14, 12, 8, 17), (14, 12, 9, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_14_7_1_c11_pass :
    ∀ e ∈ certRowsW_14_7_1_c11, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  have h := rppPassTableFastWQ_sound 128 2 512 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certTableW_14 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((31 : ℚ) / 16, certRowsW_14_31_16_c0),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c1),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c2),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c3),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c4),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c5),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c6),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c7),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c8),
  ((31 : ℚ) / 16, certRowsW_14_31_16_c9),
  ((2 : ℚ), certRowsW_14_2_1_c0),
  ((2 : ℚ), certRowsW_14_2_1_c1),
  ((2 : ℚ), certRowsW_14_2_1_c2),
  ((2 : ℚ), certRowsW_14_2_1_c3),
  ((2 : ℚ), certRowsW_14_2_1_c4),
  ((2 : ℚ), certRowsW_14_2_1_c5),
  ((2 : ℚ), certRowsW_14_2_1_c6),
  ((2 : ℚ), certRowsW_14_2_1_c7),
  ((2 : ℚ), certRowsW_14_2_1_c8),
  ((2 : ℚ), certRowsW_14_2_1_c9),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c0),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c1),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c2),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c3),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c4),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c5),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c6),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c7),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c8),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c9),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c0),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c1),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c2),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c3),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c4),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c5),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c6),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c7),
  ((21 : ℚ) / 8, certRowsW_14_21_8_c8),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c0),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c1),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c2),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c3),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c4),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c5),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c6),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c7),
  ((43 : ℚ) / 16, certRowsW_14_43_16_c8),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c0),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c1),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c2),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c3),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c4),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c5),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c6),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c7),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c0),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c1),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c2),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c3),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c4),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c5),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c6),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c7),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c8),
  ((45 : ℚ) / 16, certRowsW_14_45_16_c9),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c0),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c1),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c2),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c3),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c4),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c5),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c6),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c7),
  ((47 : ℚ) / 16, certRowsW_14_47_16_c8),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c0),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c1),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c2),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c3),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c4),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c5),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c6),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c7),
  ((51 : ℚ) / 16, certRowsW_14_51_16_c8),
  ((61 : ℚ) / 16, certRowsW_14_61_16_c0),
  ((61 : ℚ) / 16, certRowsW_14_61_16_c1),
  ((61 : ℚ) / 16, certRowsW_14_61_16_c2),
  ((61 : ℚ) / 16, certRowsW_14_61_16_c3),
  ((61 : ℚ) / 16, certRowsW_14_61_16_c4),
  ((61 : ℚ) / 16, certRowsW_14_61_16_c5),
  ((61 : ℚ) / 16, certRowsW_14_61_16_c6),
  ((61 : ℚ) / 16, certRowsW_14_61_16_c7),
  ((63 : ℚ) / 16, certRowsW_14_63_16_c0),
  ((63 : ℚ) / 16, certRowsW_14_63_16_c1),
  ((63 : ℚ) / 16, certRowsW_14_63_16_c2),
  ((63 : ℚ) / 16, certRowsW_14_63_16_c3),
  ((63 : ℚ) / 16, certRowsW_14_63_16_c4),
  ((63 : ℚ) / 16, certRowsW_14_63_16_c5),
  ((63 : ℚ) / 16, certRowsW_14_63_16_c6),
  ((7 : ℚ), certRowsW_14_7_1_c0),
  ((7 : ℚ), certRowsW_14_7_1_c1),
  ((7 : ℚ), certRowsW_14_7_1_c2),
  ((7 : ℚ), certRowsW_14_7_1_c3),
  ((7 : ℚ), certRowsW_14_7_1_c4),
  ((7 : ℚ), certRowsW_14_7_1_c5),
  ((7 : ℚ), certRowsW_14_7_1_c6),
  ((7 : ℚ), certRowsW_14_7_1_c7),
  ((7 : ℚ), certRowsW_14_7_1_c8),
  ((7 : ℚ), certRowsW_14_7_1_c9),
  ((7 : ℚ), certRowsW_14_7_1_c10),
  ((7 : ℚ), certRowsW_14_7_1_c11)
]

theorem certTableW_14_pass :
    ∀ p ∈ certTableW_14, ∀ e ∈ p.2, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 p.1 := by
  intro p hp e he
  unfold certTableW_14 at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_31_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_2_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_19_8_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_21_8_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_43_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_11_4_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_11_4_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_11_4_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_11_4_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_11_4_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_11_4_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_11_4_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_11_4_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_45_16_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_47_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_51_16_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_61_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_61_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_61_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_61_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_61_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_61_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_61_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_61_16_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_63_16_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_63_16_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_63_16_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_63_16_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_63_16_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_63_16_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_63_16_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c0_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c1_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c2_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c3_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c4_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c5_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c6_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c7_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c8_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c9_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c10_pass e he
  rcases List.mem_cons.mp hp with rfl | hp
  · exact certRowsW_14_7_1_c11_pass e he
  cases hp

/-! ## Per-Slice Tables (`n = 14`) -/

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 31/16`, `M = 512`. -/
def tableRppW_14_31_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 444), (14, 3, 1, 444),
   (14, 3, 2, 304), (14, 4, 0, 441), (14, 4, 1, 441), (14, 4, 2, 441), (14, 4, 3, 316),
   (14, 5, 0, 422), (14, 5, 1, 422), (14, 5, 2, 422), (14, 5, 3, 422), (14, 5, 4, 313),
   (14, 6, 0, 389), (14, 6, 1, 389), (14, 6, 2, 389), (14, 6, 3, 389), (14, 6, 4, 389),
   (14, 6, 5, 294), (14, 7, 0, 346), (14, 7, 1, 346), (14, 7, 2, 346), (14, 7, 3, 346),
   (14, 7, 4, 346), (14, 7, 5, 346), (14, 7, 6, 261), (14, 8, 0, 296), (14, 8, 1, 296),
   (14, 8, 2, 296), (14, 8, 3, 296), (14, 8, 4, 296), (14, 8, 5, 296), (14, 8, 6, 296),
   (14, 8, 7, 218), (14, 9, 0, 240), (14, 9, 1, 240), (14, 9, 2, 240), (14, 9, 3, 240),
   (14, 9, 4, 240), (14, 9, 5, 240), (14, 9, 6, 240), (14, 9, 7, 240), (14, 9, 8, 168),
   (14, 10, 0, 180), (14, 10, 1, 180), (14, 10, 2, 180), (14, 10, 3, 180), (14, 10, 4, 180),
   (14, 10, 5, 180), (14, 10, 6, 180), (14, 10, 7, 180), (14, 10, 8, 180), (14, 10, 9, 112),
   (14, 11, 0, 121), (14, 11, 1, 121), (14, 11, 2, 121), (14, 11, 3, 121), (14, 11, 4, 121),
   (14, 11, 5, 121), (14, 11, 6, 121), (14, 11, 7, 121), (14, 11, 8, 121), (14, 11, 9, 98),
   (14, 11, 10, 52), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 40), (14, 12, 6, 40), (14, 12, 7, 40), (14, 12, 8, 36),
   (14, 12, 9, 28), (14, 12, 10, 16)]

theorem tableRppW_14_31_16_pass :
    ∀ e ∈ tableRppW_14_31_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((31 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 2/1`, `M = 512`. -/
def tableRppW_14_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 443), (14, 3, 1, 443),
   (14, 3, 2, 304), (14, 4, 0, 440), (14, 4, 1, 440), (14, 4, 2, 440), (14, 4, 3, 315),
   (14, 5, 0, 421), (14, 5, 1, 421), (14, 5, 2, 421), (14, 5, 3, 421), (14, 5, 4, 312),
   (14, 6, 0, 388), (14, 6, 1, 388), (14, 6, 2, 388), (14, 6, 3, 388), (14, 6, 4, 388),
   (14, 6, 5, 293), (14, 7, 0, 345), (14, 7, 1, 345), (14, 7, 2, 345), (14, 7, 3, 345),
   (14, 7, 4, 345), (14, 7, 5, 345), (14, 7, 6, 260), (14, 8, 0, 294), (14, 8, 1, 294),
   (14, 8, 2, 294), (14, 8, 3, 294), (14, 8, 4, 294), (14, 8, 5, 294), (14, 8, 6, 294),
   (14, 8, 7, 217), (14, 9, 0, 238), (14, 9, 1, 238), (14, 9, 2, 238), (14, 9, 3, 238),
   (14, 9, 4, 238), (14, 9, 5, 238), (14, 9, 6, 238), (14, 9, 7, 238), (14, 9, 8, 166),
   (14, 10, 0, 179), (14, 10, 1, 179), (14, 10, 2, 179), (14, 10, 3, 179), (14, 10, 4, 179),
   (14, 10, 5, 179), (14, 10, 6, 179), (14, 10, 7, 179), (14, 10, 8, 179), (14, 10, 9, 110),
   (14, 11, 0, 120), (14, 11, 1, 120), (14, 11, 2, 120), (14, 11, 3, 120), (14, 11, 4, 120),
   (14, 11, 5, 120), (14, 11, 6, 120), (14, 11, 7, 120), (14, 11, 8, 120), (14, 11, 9, 97),
   (14, 11, 10, 51), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 40), (14, 12, 6, 40), (14, 12, 7, 40), (14, 12, 8, 35),
   (14, 12, 9, 28), (14, 12, 10, 16)]

theorem tableRppW_14_2_1_pass :
    ∀ e ∈ tableRppW_14_2_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((2 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 19/8`, `M = 512`. -/
def tableRppW_14_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 438), (14, 3, 1, 438),
   (14, 3, 2, 304), (14, 4, 0, 434), (14, 4, 1, 434), (14, 4, 2, 434), (14, 4, 3, 310),
   (14, 5, 0, 414), (14, 5, 1, 414), (14, 5, 2, 414), (14, 5, 3, 414), (14, 5, 4, 306),
   (14, 6, 0, 381), (14, 6, 1, 381), (14, 6, 2, 381), (14, 6, 3, 381), (14, 6, 4, 381),
   (14, 6, 5, 286), (14, 7, 0, 339), (14, 7, 1, 339), (14, 7, 2, 339), (14, 7, 3, 339),
   (14, 7, 4, 339), (14, 7, 5, 339), (14, 7, 6, 253), (14, 8, 0, 288), (14, 8, 1, 288),
   (14, 8, 2, 288), (14, 8, 3, 288), (14, 8, 4, 288), (14, 8, 5, 288), (14, 8, 6, 288),
   (14, 8, 7, 211), (14, 9, 0, 233), (14, 9, 1, 233), (14, 9, 2, 233), (14, 9, 3, 233),
   (14, 9, 4, 233), (14, 9, 5, 233), (14, 9, 6, 233), (14, 9, 7, 233), (14, 9, 8, 160),
   (14, 10, 0, 175), (14, 10, 1, 175), (14, 10, 2, 175), (14, 10, 3, 175), (14, 10, 4, 175),
   (14, 10, 5, 175), (14, 10, 6, 175), (14, 10, 7, 175), (14, 10, 8, 175), (14, 10, 9, 105),
   (14, 11, 0, 116), (14, 11, 1, 116), (14, 11, 2, 116), (14, 11, 3, 116), (14, 11, 4, 116),
   (14, 11, 5, 116), (14, 11, 6, 116), (14, 11, 7, 116), (14, 11, 8, 116), (14, 11, 9, 93),
   (14, 11, 10, 47), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 40), (14, 12, 6, 40), (14, 12, 7, 37), (14, 12, 8, 32),
   (14, 12, 9, 24), (14, 12, 10, 12)]

theorem tableRppW_14_19_8_pass :
    ∀ e ∈ tableRppW_14_19_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 21/8`, `M = 512`. -/
def tableRppW_14_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 437), (14, 3, 1, 437),
   (14, 3, 2, 304), (14, 4, 0, 430), (14, 4, 1, 430), (14, 4, 2, 430), (14, 4, 3, 309),
   (14, 5, 0, 410), (14, 5, 1, 410), (14, 5, 2, 410), (14, 5, 3, 410), (14, 5, 4, 302),
   (14, 6, 0, 377), (14, 6, 1, 377), (14, 6, 2, 377), (14, 6, 3, 377), (14, 6, 4, 377),
   (14, 6, 5, 282), (14, 7, 0, 335), (14, 7, 1, 335), (14, 7, 2, 335), (14, 7, 3, 335),
   (14, 7, 4, 335), (14, 7, 5, 335), (14, 7, 6, 249), (14, 8, 0, 285), (14, 8, 1, 285),
   (14, 8, 2, 285), (14, 8, 3, 285), (14, 8, 4, 285), (14, 8, 5, 285), (14, 8, 6, 285),
   (14, 8, 7, 207), (14, 9, 0, 230), (14, 9, 1, 230), (14, 9, 2, 230), (14, 9, 3, 230),
   (14, 9, 4, 230), (14, 9, 5, 230), (14, 9, 6, 230), (14, 9, 7, 230), (14, 9, 8, 157),
   (14, 10, 0, 172), (14, 10, 1, 172), (14, 10, 2, 172), (14, 10, 3, 172), (14, 10, 4, 172),
   (14, 10, 5, 172), (14, 10, 6, 172), (14, 10, 7, 172), (14, 10, 8, 172), (14, 10, 9, 102),
   (14, 11, 0, 114), (14, 11, 1, 114), (14, 11, 2, 114), (14, 11, 3, 114), (14, 11, 4, 114),
   (14, 11, 5, 114), (14, 11, 6, 114), (14, 11, 7, 114), (14, 11, 8, 114), (14, 11, 9, 90),
   (14, 11, 10, 44), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 40), (14, 12, 6, 38), (14, 12, 7, 35), (14, 12, 8, 30),
   (14, 12, 9, 22), (14, 12, 10, 10)]

theorem tableRppW_14_21_8_pass :
    ∀ e ∈ tableRppW_14_21_8, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 43/16`, `M = 512`. -/
def tableRppW_14_43_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 437), (14, 3, 1, 437),
   (14, 3, 2, 304), (14, 4, 0, 429), (14, 4, 1, 429), (14, 4, 2, 429), (14, 4, 3, 309),
   (14, 5, 0, 409), (14, 5, 1, 409), (14, 5, 2, 409), (14, 5, 3, 409), (14, 5, 4, 301),
   (14, 6, 0, 376), (14, 6, 1, 376), (14, 6, 2, 376), (14, 6, 3, 376), (14, 6, 4, 376),
   (14, 6, 5, 281), (14, 7, 0, 334), (14, 7, 1, 334), (14, 7, 2, 334), (14, 7, 3, 334),
   (14, 7, 4, 334), (14, 7, 5, 334), (14, 7, 6, 248), (14, 8, 0, 284), (14, 8, 1, 284),
   (14, 8, 2, 284), (14, 8, 3, 284), (14, 8, 4, 284), (14, 8, 5, 284), (14, 8, 6, 284),
   (14, 8, 7, 206), (14, 9, 0, 229), (14, 9, 1, 229), (14, 9, 2, 229), (14, 9, 3, 229),
   (14, 9, 4, 229), (14, 9, 5, 229), (14, 9, 6, 229), (14, 9, 7, 229), (14, 9, 8, 156),
   (14, 10, 0, 171), (14, 10, 1, 171), (14, 10, 2, 171), (14, 10, 3, 171), (14, 10, 4, 171),
   (14, 10, 5, 171), (14, 10, 6, 171), (14, 10, 7, 171), (14, 10, 8, 171), (14, 10, 9, 101),
   (14, 11, 0, 113), (14, 11, 1, 113), (14, 11, 2, 113), (14, 11, 3, 113), (14, 11, 4, 113),
   (14, 11, 5, 113), (14, 11, 6, 113), (14, 11, 7, 113), (14, 11, 8, 113), (14, 11, 9, 90),
   (14, 11, 10, 43), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 40), (14, 12, 6, 38), (14, 12, 7, 34), (14, 12, 8, 29),
   (14, 12, 9, 22), (14, 12, 10, 9)]

theorem tableRppW_14_43_16_pass :
    ∀ e ∈ tableRppW_14_43_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((43 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 11/4`, `M = 512`. -/
def tableRppW_14_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 437), (14, 3, 1, 437),
   (14, 3, 2, 304), (14, 4, 0, 428), (14, 4, 1, 428), (14, 4, 2, 428), (14, 4, 3, 309),
   (14, 5, 0, 408), (14, 5, 1, 408), (14, 5, 2, 408), (14, 5, 3, 408), (14, 5, 4, 300),
   (14, 6, 0, 375), (14, 6, 1, 375), (14, 6, 2, 375), (14, 6, 3, 375), (14, 6, 4, 375),
   (14, 6, 5, 280), (14, 7, 0, 333), (14, 7, 1, 333), (14, 7, 2, 333), (14, 7, 3, 333),
   (14, 7, 4, 333), (14, 7, 5, 333), (14, 7, 6, 247), (14, 8, 0, 283), (14, 8, 1, 283),
   (14, 8, 2, 283), (14, 8, 3, 283), (14, 8, 4, 283), (14, 8, 5, 283), (14, 8, 6, 283),
   (14, 8, 7, 205), (14, 9, 0, 228), (14, 9, 1, 228), (14, 9, 2, 228), (14, 9, 3, 228),
   (14, 9, 4, 228), (14, 9, 5, 228), (14, 9, 6, 228), (14, 9, 7, 228), (14, 9, 8, 155),
   (14, 10, 0, 170), (14, 10, 1, 170), (14, 10, 2, 170), (14, 10, 3, 170), (14, 10, 4, 170),
   (14, 10, 5, 170), (14, 10, 6, 170), (14, 10, 7, 170), (14, 10, 8, 170), (14, 10, 9, 100),
   (14, 11, 0, 113), (14, 11, 1, 113), (14, 11, 2, 113), (14, 11, 3, 113), (14, 11, 4, 113),
   (14, 11, 5, 113), (14, 11, 6, 113), (14, 11, 7, 113), (14, 11, 8, 113), (14, 11, 9, 89),
   (14, 11, 10, 42), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 40), (14, 12, 6, 38), (14, 12, 7, 34), (14, 12, 8, 29),
   (14, 12, 9, 21), (14, 12, 10, 9)]

theorem tableRppW_14_11_4_pass :
    ∀ e ∈ tableRppW_14_11_4, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 45/16`, `M = 512`. -/
def tableRppW_14_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 437), (14, 3, 1, 437),
   (14, 3, 2, 304), (14, 4, 0, 427), (14, 4, 1, 427), (14, 4, 2, 427), (14, 4, 3, 309),
   (14, 5, 0, 407), (14, 5, 1, 407), (14, 5, 2, 407), (14, 5, 3, 407), (14, 5, 4, 299),
   (14, 6, 0, 375), (14, 6, 1, 375), (14, 6, 2, 375), (14, 6, 3, 375), (14, 6, 4, 375),
   (14, 6, 5, 279), (14, 7, 0, 332), (14, 7, 1, 332), (14, 7, 2, 332), (14, 7, 3, 332),
   (14, 7, 4, 332), (14, 7, 5, 332), (14, 7, 6, 247), (14, 8, 0, 282), (14, 8, 1, 282),
   (14, 8, 2, 282), (14, 8, 3, 282), (14, 8, 4, 282), (14, 8, 5, 282), (14, 8, 6, 282),
   (14, 8, 7, 204), (14, 9, 0, 228), (14, 9, 1, 228), (14, 9, 2, 228), (14, 9, 3, 228),
   (14, 9, 4, 228), (14, 9, 5, 228), (14, 9, 6, 228), (14, 9, 7, 228), (14, 9, 8, 154),
   (14, 10, 0, 170), (14, 10, 1, 170), (14, 10, 2, 170), (14, 10, 3, 170), (14, 10, 4, 170),
   (14, 10, 5, 170), (14, 10, 6, 170), (14, 10, 7, 170), (14, 10, 8, 170), (14, 10, 9, 100),
   (14, 11, 0, 112), (14, 11, 1, 112), (14, 11, 2, 112), (14, 11, 3, 112), (14, 11, 4, 112),
   (14, 11, 5, 112), (14, 11, 6, 112), (14, 11, 7, 112), (14, 11, 8, 112), (14, 11, 9, 89),
   (14, 11, 10, 42), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 40), (14, 12, 6, 37), (14, 12, 7, 34), (14, 12, 8, 28),
   (14, 12, 9, 21), (14, 12, 10, 9)]

theorem tableRppW_14_45_16_pass :
    ∀ e ∈ tableRppW_14_45_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 47/16`, `M = 512`. -/
def tableRppW_14_47_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 436), (14, 3, 1, 436),
   (14, 3, 2, 304), (14, 4, 0, 425), (14, 4, 1, 425), (14, 4, 2, 425), (14, 4, 3, 308),
   (14, 5, 0, 405), (14, 5, 1, 405), (14, 5, 2, 405), (14, 5, 3, 405), (14, 5, 4, 297),
   (14, 6, 0, 373), (14, 6, 1, 373), (14, 6, 2, 373), (14, 6, 3, 373), (14, 6, 4, 373),
   (14, 6, 5, 277), (14, 7, 0, 331), (14, 7, 1, 331), (14, 7, 2, 331), (14, 7, 3, 331),
   (14, 7, 4, 331), (14, 7, 5, 331), (14, 7, 6, 245), (14, 8, 0, 281), (14, 8, 1, 281),
   (14, 8, 2, 281), (14, 8, 3, 281), (14, 8, 4, 281), (14, 8, 5, 281), (14, 8, 6, 281),
   (14, 8, 7, 203), (14, 9, 0, 226), (14, 9, 1, 226), (14, 9, 2, 226), (14, 9, 3, 226),
   (14, 9, 4, 226), (14, 9, 5, 226), (14, 9, 6, 226), (14, 9, 7, 226), (14, 9, 8, 153),
   (14, 10, 0, 169), (14, 10, 1, 169), (14, 10, 2, 169), (14, 10, 3, 169), (14, 10, 4, 169),
   (14, 10, 5, 169), (14, 10, 6, 169), (14, 10, 7, 169), (14, 10, 8, 169), (14, 10, 9, 98),
   (14, 11, 0, 111), (14, 11, 1, 111), (14, 11, 2, 111), (14, 11, 3, 111), (14, 11, 4, 111),
   (14, 11, 5, 111), (14, 11, 6, 111), (14, 11, 7, 111), (14, 11, 8, 111), (14, 11, 9, 88),
   (14, 11, 10, 41), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 39), (14, 12, 6, 36), (14, 12, 7, 33), (14, 12, 8, 28),
   (14, 12, 9, 20), (14, 12, 10, 8)]

theorem tableRppW_14_47_16_pass :
    ∀ e ∈ tableRppW_14_47_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((47 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 51/16`, `M = 512`. -/
def tableRppW_14_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 436), (14, 3, 1, 436),
   (14, 3, 2, 304), (14, 4, 0, 423), (14, 4, 1, 423), (14, 4, 2, 423), (14, 4, 3, 308),
   (14, 5, 0, 402), (14, 5, 1, 402), (14, 5, 2, 402), (14, 5, 3, 402), (14, 5, 4, 295),
   (14, 6, 0, 370), (14, 6, 1, 370), (14, 6, 2, 370), (14, 6, 3, 370), (14, 6, 4, 370),
   (14, 6, 5, 274), (14, 7, 0, 327), (14, 7, 1, 327), (14, 7, 2, 327), (14, 7, 3, 327),
   (14, 7, 4, 327), (14, 7, 5, 327), (14, 7, 6, 242), (14, 8, 0, 278), (14, 8, 1, 278),
   (14, 8, 2, 278), (14, 8, 3, 278), (14, 8, 4, 278), (14, 8, 5, 278), (14, 8, 6, 278),
   (14, 8, 7, 199), (14, 9, 0, 224), (14, 9, 1, 224), (14, 9, 2, 224), (14, 9, 3, 224),
   (14, 9, 4, 224), (14, 9, 5, 224), (14, 9, 6, 224), (14, 9, 7, 224), (14, 9, 8, 150),
   (14, 10, 0, 167), (14, 10, 1, 167), (14, 10, 2, 167), (14, 10, 3, 167), (14, 10, 4, 167),
   (14, 10, 5, 167), (14, 10, 6, 167), (14, 10, 7, 167), (14, 10, 8, 167), (14, 10, 9, 96),
   (14, 11, 0, 110), (14, 11, 1, 110), (14, 11, 2, 110), (14, 11, 3, 110), (14, 11, 4, 110),
   (14, 11, 5, 110), (14, 11, 6, 110), (14, 11, 7, 110), (14, 11, 8, 110), (14, 11, 9, 86),
   (14, 11, 10, 39), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 40),
   (14, 12, 4, 40), (14, 12, 5, 38), (14, 12, 6, 35), (14, 12, 7, 31), (14, 12, 8, 26),
   (14, 12, 9, 19), (14, 12, 10, 6)]

theorem tableRppW_14_51_16_pass :
    ∀ e ∈ tableRppW_14_51_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 61/16`, `M = 512`. -/
def tableRppW_14_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 436), (14, 3, 1, 436),
   (14, 3, 2, 304), (14, 4, 0, 422), (14, 4, 1, 422), (14, 4, 2, 422), (14, 4, 3, 308),
   (14, 5, 0, 396), (14, 5, 1, 396), (14, 5, 2, 396), (14, 5, 3, 396), (14, 5, 4, 294),
   (14, 6, 0, 363), (14, 6, 1, 363), (14, 6, 2, 363), (14, 6, 3, 363), (14, 6, 4, 363),
   (14, 6, 5, 268), (14, 7, 0, 321), (14, 7, 1, 321), (14, 7, 2, 321), (14, 7, 3, 321),
   (14, 7, 4, 321), (14, 7, 5, 321), (14, 7, 6, 235), (14, 8, 0, 272), (14, 8, 1, 272),
   (14, 8, 2, 272), (14, 8, 3, 272), (14, 8, 4, 272), (14, 8, 5, 272), (14, 8, 6, 272),
   (14, 8, 7, 193), (14, 9, 0, 218), (14, 9, 1, 218), (14, 9, 2, 218), (14, 9, 3, 218),
   (14, 9, 4, 218), (14, 9, 5, 218), (14, 9, 6, 218), (14, 9, 7, 218), (14, 9, 8, 144),
   (14, 10, 0, 162), (14, 10, 1, 162), (14, 10, 2, 162), (14, 10, 3, 162), (14, 10, 4, 162),
   (14, 10, 5, 162), (14, 10, 6, 162), (14, 10, 7, 162), (14, 10, 8, 162), (14, 10, 9, 90),
   (14, 11, 0, 106), (14, 11, 1, 106), (14, 11, 2, 106), (14, 11, 3, 106), (14, 11, 4, 106),
   (14, 11, 5, 106), (14, 11, 6, 106), (14, 11, 7, 106), (14, 11, 8, 106), (14, 11, 9, 82),
   (14, 11, 10, 34), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 39),
   (14, 12, 4, 38), (14, 12, 5, 35), (14, 12, 6, 32), (14, 12, 7, 29), (14, 12, 8, 23),
   (14, 12, 9, 16), (14, 12, 10, 3)]

theorem tableRppW_14_61_16_pass :
    ∀ e ∈ tableRppW_14_61_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 63/16`, `M = 512`. -/
def tableRppW_14_63_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 436), (14, 3, 1, 436),
   (14, 3, 2, 304), (14, 4, 0, 422), (14, 4, 1, 422), (14, 4, 2, 422), (14, 4, 3, 308),
   (14, 5, 0, 395), (14, 5, 1, 395), (14, 5, 2, 395), (14, 5, 3, 395), (14, 5, 4, 294),
   (14, 6, 0, 361), (14, 6, 1, 361), (14, 6, 2, 361), (14, 6, 3, 361), (14, 6, 4, 361),
   (14, 6, 5, 267), (14, 7, 0, 320), (14, 7, 1, 320), (14, 7, 2, 320), (14, 7, 3, 320),
   (14, 7, 4, 320), (14, 7, 5, 320), (14, 7, 6, 233), (14, 8, 0, 271), (14, 8, 1, 271),
   (14, 8, 2, 271), (14, 8, 3, 271), (14, 8, 4, 271), (14, 8, 5, 271), (14, 8, 6, 271),
   (14, 8, 7, 192), (14, 9, 0, 217), (14, 9, 1, 217), (14, 9, 2, 217), (14, 9, 3, 217),
   (14, 9, 4, 217), (14, 9, 5, 217), (14, 9, 6, 217), (14, 9, 7, 217), (14, 9, 8, 143),
   (14, 10, 0, 161), (14, 10, 1, 161), (14, 10, 2, 161), (14, 10, 3, 161), (14, 10, 4, 161),
   (14, 10, 5, 161), (14, 10, 6, 161), (14, 10, 7, 161), (14, 10, 8, 161), (14, 10, 9, 89),
   (14, 11, 0, 106), (14, 11, 1, 106), (14, 11, 2, 106), (14, 11, 3, 106), (14, 11, 4, 106),
   (14, 11, 5, 106), (14, 11, 6, 106), (14, 11, 7, 106), (14, 11, 8, 106), (14, 11, 9, 81),
   (14, 11, 10, 33), (14, 12, 0, 38), (14, 12, 1, 40), (14, 12, 2, 40), (14, 12, 3, 39),
   (14, 12, 4, 37), (14, 12, 5, 35), (14, 12, 6, 32), (14, 12, 7, 28), (14, 12, 8, 23),
   (14, 12, 9, 15), (14, 12, 10, 3)]

theorem tableRppW_14_63_16_pass :
    ∀ e ∈ tableRppW_14_63_16, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((63 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 128 2` shifts `(n, j, s, 128σ_max)` for `n = 14`, `W_hi = 7/1`, `M = 512`. -/
def tableRppW_14_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 177), (14, 2, 0, 432), (14, 2, 1, 268), (14, 3, 0, 436), (14, 3, 1, 436),
   (14, 3, 2, 304), (14, 4, 0, 422), (14, 4, 1, 422), (14, 4, 2, 422), (14, 4, 3, 308),
   (14, 5, 0, 395), (14, 5, 1, 395), (14, 5, 2, 395), (14, 5, 3, 395), (14, 5, 4, 294),
   (14, 6, 0, 357), (14, 6, 1, 357), (14, 6, 2, 357), (14, 6, 3, 357), (14, 6, 4, 357),
   (14, 6, 5, 267), (14, 7, 0, 312), (14, 7, 1, 312), (14, 7, 2, 312), (14, 7, 3, 312),
   (14, 7, 4, 312), (14, 7, 5, 312), (14, 7, 6, 229), (14, 8, 0, 261), (14, 8, 1, 261),
   (14, 8, 2, 261), (14, 8, 3, 261), (14, 8, 4, 261), (14, 8, 5, 261), (14, 8, 6, 261),
   (14, 8, 7, 184), (14, 9, 0, 207), (14, 9, 1, 207), (14, 9, 2, 207), (14, 9, 3, 207),
   (14, 9, 4, 207), (14, 9, 5, 207), (14, 9, 6, 207), (14, 9, 7, 207), (14, 9, 8, 133),
   (14, 10, 0, 151), (14, 10, 1, 151), (14, 10, 2, 151), (14, 10, 3, 151), (14, 10, 4, 151),
   (14, 10, 5, 151), (14, 10, 6, 151), (14, 10, 7, 151), (14, 10, 8, 151), (14, 10, 9, 79),
   (14, 11, 0, 97), (14, 11, 1, 97), (14, 11, 2, 97), (14, 11, 3, 97), (14, 11, 4, 97),
   (14, 11, 5, 97), (14, 11, 6, 97), (14, 11, 7, 97), (14, 11, 8, 97), (14, 11, 9, 73),
   (14, 11, 10, 23), (14, 12, 0, 38), (14, 12, 1, 37), (14, 12, 2, 36), (14, 12, 3, 34),
   (14, 12, 4, 32), (14, 12, 5, 30), (14, 12, 6, 27), (14, 12, 7, 23), (14, 12, 8, 17),
   (14, 12, 9, 9)]

theorem tableRppW_14_7_1_pass :
    ∀ e ∈ tableRppW_14_7_1, RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 ((7 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 6..14`, `M = 512`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (6, (3 : ℚ), tableRppW_6_3_1),
  (7, (7 : ℚ) / 2, tableRppW_7_7_2),
  (8, (4 : ℚ), tableRppW_8_4_1),
  (9, (19 : ℚ) / 16, tableRppW_9_19_16),
  (9, (59 : ℚ) / 16, tableRppW_9_59_16),
  (9, (9 : ℚ) / 2, tableRppW_9_9_2),
  (10, (7 : ℚ) / 8, tableRppW_10_7_8),
  (10, (5 : ℚ) / 4, tableRppW_10_5_4),
  (10, (5 : ℚ) / 2, tableRppW_10_5_2),
  (10, (5 : ℚ), tableRppW_10_5_1),
  (11, (1 : ℚ), tableRppW_11_1_1),
  (11, (17 : ℚ) / 16, tableRppW_11_17_16),
  (11, (9 : ℚ) / 8, tableRppW_11_9_8),
  (11, (5 : ℚ) / 4, tableRppW_11_5_4),
  (11, (23 : ℚ) / 16, tableRppW_11_23_16),
  (11, (15 : ℚ) / 8, tableRppW_11_15_8),
  (11, (23 : ℚ) / 8, tableRppW_11_23_8),
  (11, (13 : ℚ) / 4, tableRppW_11_13_4),
  (11, (11 : ℚ) / 2, tableRppW_11_11_2),
  (12, (13 : ℚ) / 8, tableRppW_12_13_8),
  (12, (31 : ℚ) / 16, tableRppW_12_31_16),
  (12, (35 : ℚ) / 16, tableRppW_12_35_16),
  (12, (37 : ℚ) / 16, tableRppW_12_37_16),
  (12, (39 : ℚ) / 16, tableRppW_12_39_16),
  (12, (21 : ℚ) / 8, tableRppW_12_21_8),
  (12, (43 : ℚ) / 16, tableRppW_12_43_16),
  (12, (11 : ℚ) / 4, tableRppW_12_11_4),
  (12, (45 : ℚ) / 16, tableRppW_12_45_16),
  (12, (47 : ℚ) / 16, tableRppW_12_47_16),
  (12, (27 : ℚ) / 8, tableRppW_12_27_8),
  (12, (6 : ℚ), tableRppW_12_6_1),
  (13, (21 : ℚ) / 16, tableRppW_13_21_16),
  (13, (11 : ℚ) / 8, tableRppW_13_11_8),
  (13, (23 : ℚ) / 16, tableRppW_13_23_16),
  (13, (3 : ℚ) / 2, tableRppW_13_3_2),
  (13, (25 : ℚ) / 16, tableRppW_13_25_16),
  (13, (13 : ℚ) / 8, tableRppW_13_13_8),
  (13, (27 : ℚ) / 16, tableRppW_13_27_16),
  (13, (7 : ℚ) / 4, tableRppW_13_7_4),
  (13, (29 : ℚ) / 16, tableRppW_13_29_16),
  (13, (15 : ℚ) / 8, tableRppW_13_15_8),
  (13, (31 : ℚ) / 16, tableRppW_13_31_16),
  (13, (33 : ℚ) / 16, tableRppW_13_33_16),
  (13, (9 : ℚ) / 4, tableRppW_13_9_4),
  (13, (39 : ℚ) / 16, tableRppW_13_39_16),
  (13, (43 : ℚ) / 16, tableRppW_13_43_16),
  (13, (45 : ℚ) / 16, tableRppW_13_45_16),
  (13, (49 : ℚ) / 16, tableRppW_13_49_16),
  (13, (15 : ℚ) / 4, tableRppW_13_15_4),
  (13, (65 : ℚ) / 16, tableRppW_13_65_16),
  (13, (13 : ℚ) / 2, tableRppW_13_13_2),
  (14, (31 : ℚ) / 16, tableRppW_14_31_16),
  (14, (2 : ℚ), tableRppW_14_2_1),
  (14, (19 : ℚ) / 8, tableRppW_14_19_8),
  (14, (21 : ℚ) / 8, tableRppW_14_21_8),
  (14, (43 : ℚ) / 16, tableRppW_14_43_16),
  (14, (11 : ℚ) / 4, tableRppW_14_11_4),
  (14, (45 : ℚ) / 16, tableRppW_14_45_16),
  (14, (47 : ℚ) / 16, tableRppW_14_47_16),
  (14, (51 : ℚ) / 16, tableRppW_14_51_16),
  (14, (61 : ℚ) / 16, tableRppW_14_61_16),
  (14, (63 : ℚ) / 16, tableRppW_14_63_16),
  (14, (7 : ℚ), tableRppW_14_7_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 128 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 128 2 e.1 e.2.1 e.2.2.1 e.2.2.2 512 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_6_3_1_pass e he
  · exact tableRppW_7_7_2_pass e he
  · exact tableRppW_8_4_1_pass e he
  · exact tableRppW_9_19_16_pass e he
  · exact tableRppW_9_59_16_pass e he
  · exact tableRppW_9_9_2_pass e he
  · exact tableRppW_10_7_8_pass e he
  · exact tableRppW_10_5_4_pass e he
  · exact tableRppW_10_5_2_pass e he
  · exact tableRppW_10_5_1_pass e he
  · exact tableRppW_11_1_1_pass e he
  · exact tableRppW_11_17_16_pass e he
  · exact tableRppW_11_9_8_pass e he
  · exact tableRppW_11_5_4_pass e he
  · exact tableRppW_11_23_16_pass e he
  · exact tableRppW_11_15_8_pass e he
  · exact tableRppW_11_23_8_pass e he
  · exact tableRppW_11_13_4_pass e he
  · exact tableRppW_11_11_2_pass e he
  · exact tableRppW_12_13_8_pass e he
  · exact tableRppW_12_31_16_pass e he
  · exact tableRppW_12_35_16_pass e he
  · exact tableRppW_12_37_16_pass e he
  · exact tableRppW_12_39_16_pass e he
  · exact tableRppW_12_21_8_pass e he
  · exact tableRppW_12_43_16_pass e he
  · exact tableRppW_12_11_4_pass e he
  · exact tableRppW_12_45_16_pass e he
  · exact tableRppW_12_47_16_pass e he
  · exact tableRppW_12_27_8_pass e he
  · exact tableRppW_12_6_1_pass e he
  · exact tableRppW_13_21_16_pass e he
  · exact tableRppW_13_11_8_pass e he
  · exact tableRppW_13_23_16_pass e he
  · exact tableRppW_13_3_2_pass e he
  · exact tableRppW_13_25_16_pass e he
  · exact tableRppW_13_13_8_pass e he
  · exact tableRppW_13_27_16_pass e he
  · exact tableRppW_13_7_4_pass e he
  · exact tableRppW_13_29_16_pass e he
  · exact tableRppW_13_15_8_pass e he
  · exact tableRppW_13_31_16_pass e he
  · exact tableRppW_13_33_16_pass e he
  · exact tableRppW_13_9_4_pass e he
  · exact tableRppW_13_39_16_pass e he
  · exact tableRppW_13_43_16_pass e he
  · exact tableRppW_13_45_16_pass e he
  · exact tableRppW_13_49_16_pass e he
  · exact tableRppW_13_15_4_pass e he
  · exact tableRppW_13_65_16_pass e he
  · exact tableRppW_13_13_2_pass e he
  · exact tableRppW_14_31_16_pass e he
  · exact tableRppW_14_2_1_pass e he
  · exact tableRppW_14_19_8_pass e he
  · exact tableRppW_14_21_8_pass e he
  · exact tableRppW_14_43_16_pass e he
  · exact tableRppW_14_11_4_pass e he
  · exact tableRppW_14_45_16_pass e he
  · exact tableRppW_14_47_16_pass e he
  · exact tableRppW_14_51_16_pass e he
  · exact tableRppW_14_61_16_pass e he
  · exact tableRppW_14_63_16_pass e he
  · exact tableRppW_14_7_1_pass e he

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

end LonelyRunner.BudgetTablesWLow1
