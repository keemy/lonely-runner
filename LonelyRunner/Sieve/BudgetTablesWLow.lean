module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 6..16`, `ρmin = 2`, `M = 64`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKW 2 n j s a 64 W_hi` shifts across `n = 6..16` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastW`,
`rppAllOKW_mono_W_hi`, and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesWLow

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 6`) -/

def certRowsW_6_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 3, 1, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_6_5_8_c0_pass :
    ∀ e ∈ certRowsW_6_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_6_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_6_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 3, 2, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_6_3_4_c0_pass :
    ∀ e ∈ certRowsW_6_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_6_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_6_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 4, 1, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_6_7_8_c0_pass :
    ∀ e ∈ certRowsW_6_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_6_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_6_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 4, 2, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_6_9_8_c0_pass :
    ∀ e ∈ certRowsW_6_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_6_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_6_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 3, 0, 8), (6, 4, 3, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_6_11_8_c0_pass :
    ∀ e ∈ certRowsW_6_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_6_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_6_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_6_3_1_c0_pass :
    ∀ e ∈ certRowsW_6_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_6_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_6_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2), (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_6_3_1_c1_pass :
    ∀ e ∈ certRowsW_6_3_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_6_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certTableW_6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_6_5_8_c0),
  ((3 : ℚ) / 4, certRowsW_6_3_4_c0),
  ((7 : ℚ) / 8, certRowsW_6_7_8_c0),
  ((9 : ℚ) / 8, certRowsW_6_9_8_c0),
  ((11 : ℚ) / 8, certRowsW_6_11_8_c0),
  ((3 : ℚ), certRowsW_6_3_1_c0),
  ((3 : ℚ), certRowsW_6_3_1_c1)
]

theorem certTableW_6_pass :
    ∀ p ∈ certTableW_6, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_6_5_8_c0_pass e he
  · exact certRowsW_6_3_4_c0_pass e he
  · exact certRowsW_6_7_8_c0_pass e he
  · exact certRowsW_6_9_8_c0_pass e he
  · exact certRowsW_6_11_8_c0_pass e he
  · exact certRowsW_6_3_1_c0_pass e he
  · exact certRowsW_6_3_1_c1_pass e he

/-! ## Per-Slice Tables (`n = 6`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_6_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 8), (6, 3, 1, 7), (6, 3, 2, 3),
   (6, 4, 0, 2), (6, 4, 1, 3), (6, 4, 2, 2), (6, 4, 3, 0)]

theorem tableRppW_6_5_8_pass :
    ∀ e ∈ tableRppW_6_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_6_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 8), (6, 3, 1, 6), (6, 3, 2, 3),
   (6, 4, 0, 2), (6, 4, 1, 3), (6, 4, 2, 2), (6, 4, 3, 0)]

theorem tableRppW_6_3_4_pass :
    ∀ e ∈ tableRppW_6_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_6_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 8), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 3), (6, 4, 2, 2), (6, 4, 3, 0)]

theorem tableRppW_6_7_8_pass :
    ∀ e ∈ tableRppW_6_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_6_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 8), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 2), (6, 4, 3, 0)]

theorem tableRppW_6_1_1_pass :
    ∀ e ∈ tableRppW_6_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_6_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 8), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 2), (6, 4, 3, 0)]

theorem tableRppW_6_9_8_pass :
    ∀ e ∈ tableRppW_6_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_6_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 8), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1), (6, 4, 3, 0)]

theorem tableRppW_6_5_4_pass :
    ∀ e ∈ tableRppW_6_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_6_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 8), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1), (6, 4, 3, 0)]

theorem tableRppW_6_11_8_pass :
    ∀ e ∈ tableRppW_6_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_6_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_3_2_pass :
    ∀ e ∈ tableRppW_6_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_6_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_13_8_pass :
    ∀ e ∈ tableRppW_6_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_6_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_7_4_pass :
    ∀ e ∈ tableRppW_6_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_6_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_15_8_pass :
    ∀ e ∈ tableRppW_6_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_6_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_2_1_pass :
    ∀ e ∈ tableRppW_6_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_6_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_17_8_pass :
    ∀ e ∈ tableRppW_6_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_6_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_9_4_pass :
    ∀ e ∈ tableRppW_6_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_6_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_19_8_pass :
    ∀ e ∈ tableRppW_6_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_6_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_5_2_pass :
    ∀ e ∈ tableRppW_6_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_6_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_21_8_pass :
    ∀ e ∈ tableRppW_6_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_6_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_11_4_pass :
    ∀ e ∈ tableRppW_6_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_6_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_23_8_pass :
    ∀ e ∈ tableRppW_6_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 6`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_6_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6), (6, 3, 2, 2),
   (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

theorem tableRppW_6_3_1_pass :
    ∀ e ∈ tableRppW_6_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_6_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 7`) -/

def certRowsW_7_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 4, 2, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_3_4_c0_pass :
    ∀ e ∈ certRowsW_7_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_7_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 5, 2, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_7_8_c0_pass :
    ∀ e ∈ certRowsW_7_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_7_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 2, 0, 13), (7, 3, 0, 11), (7, 3, 1, 11), (7, 3, 2, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_1_1_c0_pass :
    ∀ e ∈ certRowsW_7_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_7_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 4, 3, 3), (7, 5, 3, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_1_1_c1_pass :
    ∀ e ∈ certRowsW_7_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_7_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 4, 0, 8), (7, 4, 1, 8), (7, 5, 1, 3), (7, 5, 4, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_11_8_c0_pass :
    ∀ e ∈ certRowsW_7_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_7_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 4, 2, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_7_4_c0_pass :
    ∀ e ∈ certRowsW_7_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_7_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 5, 2, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_5_2_c0_pass :
    ∀ e ∈ certRowsW_7_5_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_7_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_7_2_c0_pass :
    ∀ e ∈ certRowsW_7_7_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_7_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4), (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5),
   (7, 4, 3, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_7_2_c1_pass :
    ∀ e ∈ certRowsW_7_7_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_7_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 5, 0, 2), (7, 5, 1, 2), (7, 5, 2, 1), (7, 5, 3, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_7_7_2_c2_pass :
    ∀ e ∈ certRowsW_7_7_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_7_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certTableW_7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((3 : ℚ) / 4, certRowsW_7_3_4_c0),
  ((7 : ℚ) / 8, certRowsW_7_7_8_c0),
  ((1 : ℚ), certRowsW_7_1_1_c0),
  ((1 : ℚ), certRowsW_7_1_1_c1),
  ((11 : ℚ) / 8, certRowsW_7_11_8_c0),
  ((7 : ℚ) / 4, certRowsW_7_7_4_c0),
  ((5 : ℚ) / 2, certRowsW_7_5_2_c0),
  ((7 : ℚ) / 2, certRowsW_7_7_2_c0),
  ((7 : ℚ) / 2, certRowsW_7_7_2_c1),
  ((7 : ℚ) / 2, certRowsW_7_7_2_c2)
]

theorem certTableW_7_pass :
    ∀ p ∈ certTableW_7, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_7_3_4_c0_pass e he
  · exact certRowsW_7_7_8_c0_pass e he
  · exact certRowsW_7_1_1_c0_pass e he
  · exact certRowsW_7_1_1_c1_pass e he
  · exact certRowsW_7_11_8_c0_pass e he
  · exact certRowsW_7_7_4_c0_pass e he
  · exact certRowsW_7_5_2_c0_pass e he
  · exact certRowsW_7_7_2_c0_pass e he
  · exact certRowsW_7_7_2_c1_pass e he
  · exact certRowsW_7_7_2_c2_pass e he

/-! ## Per-Slice Tables (`n = 7`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_7_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 13), (7, 2, 1, 6), (7, 3, 0, 11), (7, 3, 1, 11), (7, 3, 2, 5),
   (7, 4, 0, 8), (7, 4, 1, 8), (7, 4, 2, 7), (7, 4, 3, 3), (7, 5, 0, 2), (7, 5, 1, 3),
   (7, 5, 2, 3), (7, 5, 3, 2), (7, 5, 4, 0)]

theorem tableRppW_7_5_8_pass :
    ∀ e ∈ tableRppW_7_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_7_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 13), (7, 2, 1, 6), (7, 3, 0, 11), (7, 3, 1, 11), (7, 3, 2, 5),
   (7, 4, 0, 8), (7, 4, 1, 8), (7, 4, 2, 7), (7, 4, 3, 3), (7, 5, 0, 2), (7, 5, 1, 3),
   (7, 5, 2, 3), (7, 5, 3, 2), (7, 5, 4, 0)]

theorem tableRppW_7_3_4_pass :
    ∀ e ∈ tableRppW_7_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_7_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 13), (7, 2, 1, 6), (7, 3, 0, 11), (7, 3, 1, 11), (7, 3, 2, 5),
   (7, 4, 0, 8), (7, 4, 1, 8), (7, 4, 2, 6), (7, 4, 3, 3), (7, 5, 0, 2), (7, 5, 1, 3),
   (7, 5, 2, 3), (7, 5, 3, 2), (7, 5, 4, 0)]

theorem tableRppW_7_7_8_pass :
    ∀ e ∈ tableRppW_7_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_7_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 13), (7, 2, 1, 6), (7, 3, 0, 11), (7, 3, 1, 11), (7, 3, 2, 5),
   (7, 4, 0, 8), (7, 4, 1, 8), (7, 4, 2, 6), (7, 4, 3, 3), (7, 5, 0, 2), (7, 5, 1, 3),
   (7, 5, 2, 2), (7, 5, 3, 2), (7, 5, 4, 0)]

theorem tableRppW_7_1_1_pass :
    ∀ e ∈ tableRppW_7_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_7_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 8), (7, 4, 1, 8), (7, 4, 2, 6), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 3),
   (7, 5, 2, 2), (7, 5, 3, 1), (7, 5, 4, 0)]

theorem tableRppW_7_9_8_pass :
    ∀ e ∈ tableRppW_7_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_7_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 8), (7, 4, 1, 8), (7, 4, 2, 6), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 3),
   (7, 5, 2, 2), (7, 5, 3, 1), (7, 5, 4, 0)]

theorem tableRppW_7_5_4_pass :
    ∀ e ∈ tableRppW_7_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_7_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 8), (7, 4, 1, 8), (7, 4, 2, 6), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 3),
   (7, 5, 2, 2), (7, 5, 3, 1), (7, 5, 4, 0)]

theorem tableRppW_7_11_8_pass :
    ∀ e ∈ tableRppW_7_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_7_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 6), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_3_2_pass :
    ∀ e ∈ tableRppW_7_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_7_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 6), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_13_8_pass :
    ∀ e ∈ tableRppW_7_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_7_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 6), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_7_4_pass :
    ∀ e ∈ tableRppW_7_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_7_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_15_8_pass :
    ∀ e ∈ tableRppW_7_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_7_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_2_1_pass :
    ∀ e ∈ tableRppW_7_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_7_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_17_8_pass :
    ∀ e ∈ tableRppW_7_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_7_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_9_4_pass :
    ∀ e ∈ tableRppW_7_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_7_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_19_8_pass :
    ∀ e ∈ tableRppW_7_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_7_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 2), (7, 5, 3, 1)]

theorem tableRppW_7_5_2_pass :
    ∀ e ∈ tableRppW_7_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_7_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 1), (7, 5, 3, 1)]

theorem tableRppW_7_21_8_pass :
    ∀ e ∈ tableRppW_7_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_7_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 1), (7, 5, 3, 1)]

theorem tableRppW_7_11_4_pass :
    ∀ e ∈ tableRppW_7_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_7_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 1), (7, 5, 3, 1)]

theorem tableRppW_7_23_8_pass :
    ∀ e ∈ tableRppW_7_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_7_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 1), (7, 5, 3, 1)]

theorem tableRppW_7_3_1_pass :
    ∀ e ∈ tableRppW_7_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_7_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 1), (7, 5, 3, 1)]

theorem tableRppW_7_13_4_pass :
    ∀ e ∈ tableRppW_7_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 7`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_7_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 6), (7, 3, 0, 10), (7, 3, 1, 10), (7, 3, 2, 4),
   (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 2), (7, 5, 0, 2), (7, 5, 1, 2),
   (7, 5, 2, 1), (7, 5, 3, 1)]

theorem tableRppW_7_7_2_pass :
    ∀ e ∈ tableRppW_7_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_7_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 8`) -/

def certRowsW_8_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 4, 0, 12), (8, 4, 1, 12), (8, 4, 2, 12), (8, 5, 1, 9), (8, 5, 2, 9), (8, 5, 4, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_5_8_c0_pass :
    ∀ e ∈ certRowsW_8_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_8_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 6, 5, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_5_8_c1_pass :
    ∀ e ∈ certRowsW_8_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_8_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 3, 0, 14), (8, 3, 1, 14), (8, 4, 3, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_7_8_c0_pass :
    ∀ e ∈ certRowsW_8_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_8_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 5, 3, 7), (8, 6, 3, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_7_8_c1_pass :
    ∀ e ∈ certRowsW_8_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_8_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 6, 4, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_1_1_c0_pass :
    ∀ e ∈ certRowsW_8_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_8_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 2, 0, 15), (8, 3, 2, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_9_8_c0_pass :
    ∀ e ∈ certRowsW_8_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_8_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 4, 0, 11), (8, 4, 1, 11), (8, 4, 2, 11), (8, 5, 4, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_5_4_c0_pass :
    ∀ e ∈ certRowsW_8_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_8_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 6, 2, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_5_4_c1_pass :
    ∀ e ∈ certRowsW_8_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_8_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 5, 0, 8), (8, 5, 1, 8), (8, 5, 2, 8), (8, 6, 5, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_11_8_c0_pass :
    ∀ e ∈ certRowsW_8_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_8_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 3, 0, 13), (8, 3, 1, 13), (8, 4, 3, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_7_4_c0_pass :
    ∀ e ∈ certRowsW_8_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_8_7_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 5, 3, 6), (8, 6, 1, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_7_4_c1_pass :
    ∀ e ∈ certRowsW_8_7_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_7_4_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_8_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 6, 3, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_2_1_c0_pass :
    ∀ e ∈ certRowsW_8_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_8_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 6, 4, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_19_8_c0_pass :
    ∀ e ∈ certRowsW_8_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_8_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 5, 4, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_11_4_c0_pass :
    ∀ e ∈ certRowsW_8_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_8_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_4_1_c0_pass :
    ∀ e ∈ certRowsW_8_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_8_4_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6), (8, 4, 0, 9), (8, 4, 1, 9), (8, 4, 2, 9),
   (8, 4, 3, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_4_1_c1_pass :
    ∀ e ∈ certRowsW_8_4_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c1 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_8_4_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 5, 0, 7), (8, 5, 1, 7), (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 1), (8, 6, 0, 2),
   (8, 6, 1, 2), (8, 6, 2, 2), (8, 6, 3, 1), (8, 6, 4, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_8_4_1_c2_pass :
    ∀ e ∈ certRowsW_8_4_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_8_4_1_c2 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certTableW_8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_8_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_8_5_8_c1),
  ((7 : ℚ) / 8, certRowsW_8_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_8_7_8_c1),
  ((1 : ℚ), certRowsW_8_1_1_c0),
  ((9 : ℚ) / 8, certRowsW_8_9_8_c0),
  ((5 : ℚ) / 4, certRowsW_8_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_8_5_4_c1),
  ((11 : ℚ) / 8, certRowsW_8_11_8_c0),
  ((7 : ℚ) / 4, certRowsW_8_7_4_c0),
  ((7 : ℚ) / 4, certRowsW_8_7_4_c1),
  ((2 : ℚ), certRowsW_8_2_1_c0),
  ((19 : ℚ) / 8, certRowsW_8_19_8_c0),
  ((11 : ℚ) / 4, certRowsW_8_11_4_c0),
  ((4 : ℚ), certRowsW_8_4_1_c0),
  ((4 : ℚ), certRowsW_8_4_1_c1),
  ((4 : ℚ), certRowsW_8_4_1_c2)
]

theorem certTableW_8_pass :
    ∀ p ∈ certTableW_8, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_8_5_8_c0_pass e he
  · exact certRowsW_8_5_8_c1_pass e he
  · exact certRowsW_8_7_8_c0_pass e he
  · exact certRowsW_8_7_8_c1_pass e he
  · exact certRowsW_8_1_1_c0_pass e he
  · exact certRowsW_8_9_8_c0_pass e he
  · exact certRowsW_8_5_4_c0_pass e he
  · exact certRowsW_8_5_4_c1_pass e he
  · exact certRowsW_8_11_8_c0_pass e he
  · exact certRowsW_8_7_4_c0_pass e he
  · exact certRowsW_8_7_4_c1_pass e he
  · exact certRowsW_8_2_1_c0_pass e he
  · exact certRowsW_8_19_8_c0_pass e he
  · exact certRowsW_8_11_4_c0_pass e he
  · exact certRowsW_8_4_1_c0_pass e he
  · exact certRowsW_8_4_1_c1_pass e he
  · exact certRowsW_8_4_1_c2_pass e he

/-! ## Per-Slice Tables (`n = 8`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_8_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 15), (8, 2, 1, 7), (8, 3, 0, 14), (8, 3, 1, 14), (8, 3, 2, 7),
   (8, 4, 0, 12), (8, 4, 1, 12), (8, 4, 2, 12), (8, 4, 3, 6), (8, 5, 0, 8), (8, 5, 1, 9),
   (8, 5, 2, 9), (8, 5, 3, 7), (8, 5, 4, 4), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 3),
   (8, 6, 3, 3), (8, 6, 4, 2), (8, 6, 5, 1)]

theorem tableRppW_8_5_8_pass :
    ∀ e ∈ tableRppW_8_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_8_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 15), (8, 2, 1, 7), (8, 3, 0, 14), (8, 3, 1, 14), (8, 3, 2, 7),
   (8, 4, 0, 11), (8, 4, 1, 11), (8, 4, 2, 11), (8, 4, 3, 6), (8, 5, 0, 8), (8, 5, 1, 8),
   (8, 5, 2, 8), (8, 5, 3, 7), (8, 5, 4, 3), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 3),
   (8, 6, 3, 3), (8, 6, 4, 2), (8, 6, 5, 0)]

theorem tableRppW_8_3_4_pass :
    ∀ e ∈ tableRppW_8_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_8_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 15), (8, 2, 1, 7), (8, 3, 0, 14), (8, 3, 1, 14), (8, 3, 2, 7),
   (8, 4, 0, 11), (8, 4, 1, 11), (8, 4, 2, 11), (8, 4, 3, 6), (8, 5, 0, 8), (8, 5, 1, 8),
   (8, 5, 2, 8), (8, 5, 3, 7), (8, 5, 4, 3), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 3),
   (8, 6, 3, 3), (8, 6, 4, 2), (8, 6, 5, 0)]

theorem tableRppW_8_7_8_pass :
    ∀ e ∈ tableRppW_8_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_8_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 15), (8, 2, 1, 7), (8, 3, 0, 13), (8, 3, 1, 13), (8, 3, 2, 7),
   (8, 4, 0, 11), (8, 4, 1, 11), (8, 4, 2, 11), (8, 4, 3, 5), (8, 5, 0, 8), (8, 5, 1, 8),
   (8, 5, 2, 8), (8, 5, 3, 6), (8, 5, 4, 3), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 3),
   (8, 6, 3, 2), (8, 6, 4, 2), (8, 6, 5, 0)]

theorem tableRppW_8_1_1_pass :
    ∀ e ∈ tableRppW_8_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_8_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 15), (8, 2, 1, 7), (8, 3, 0, 13), (8, 3, 1, 13), (8, 3, 2, 7),
   (8, 4, 0, 11), (8, 4, 1, 11), (8, 4, 2, 11), (8, 4, 3, 5), (8, 5, 0, 8), (8, 5, 1, 8),
   (8, 5, 2, 8), (8, 5, 3, 6), (8, 5, 4, 3), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 3),
   (8, 6, 3, 2), (8, 6, 4, 1), (8, 6, 5, 0)]

theorem tableRppW_8_9_8_pass :
    ∀ e ∈ tableRppW_8_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_8_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 13), (8, 3, 1, 13), (8, 3, 2, 6),
   (8, 4, 0, 11), (8, 4, 1, 11), (8, 4, 2, 11), (8, 4, 3, 5), (8, 5, 0, 8), (8, 5, 1, 8),
   (8, 5, 2, 8), (8, 5, 3, 6), (8, 5, 4, 3), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 3),
   (8, 6, 3, 2), (8, 6, 4, 1), (8, 6, 5, 0)]

theorem tableRppW_8_5_4_pass :
    ∀ e ∈ tableRppW_8_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_8_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 13), (8, 3, 1, 13), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 5), (8, 5, 0, 8), (8, 5, 1, 8),
   (8, 5, 2, 8), (8, 5, 3, 6), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 2),
   (8, 6, 3, 2), (8, 6, 4, 1), (8, 6, 5, 0)]

theorem tableRppW_8_11_8_pass :
    ∀ e ∈ tableRppW_8_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_8_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 13), (8, 3, 1, 13), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 5), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 6), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 2),
   (8, 6, 3, 2), (8, 6, 4, 1)]

theorem tableRppW_8_3_2_pass :
    ∀ e ∈ tableRppW_8_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_8_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 13), (8, 3, 1, 13), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 5), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 6), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 2),
   (8, 6, 3, 2), (8, 6, 4, 1)]

theorem tableRppW_8_13_8_pass :
    ∀ e ∈ tableRppW_8_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_8_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 13), (8, 3, 1, 13), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 5), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 6), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 3), (8, 6, 2, 2),
   (8, 6, 3, 2), (8, 6, 4, 1)]

theorem tableRppW_8_7_4_pass :
    ∀ e ∈ tableRppW_8_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_8_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 2), (8, 6, 4, 1)]

theorem tableRppW_8_15_8_pass :
    ∀ e ∈ tableRppW_8_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_8_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 2), (8, 6, 4, 1)]

theorem tableRppW_8_2_1_pass :
    ∀ e ∈ tableRppW_8_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_8_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 1)]

theorem tableRppW_8_17_8_pass :
    ∀ e ∈ tableRppW_8_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_8_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 1)]

theorem tableRppW_8_9_4_pass :
    ∀ e ∈ tableRppW_8_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_8_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 1)]

theorem tableRppW_8_19_8_pass :
    ∀ e ∈ tableRppW_8_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_8_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_5_2_pass :
    ∀ e ∈ tableRppW_8_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_8_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_21_8_pass :
    ∀ e ∈ tableRppW_8_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_8_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 10), (8, 4, 1, 10), (8, 4, 2, 10), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 2), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_11_4_pass :
    ∀ e ∈ tableRppW_8_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_8_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 9), (8, 4, 1, 9), (8, 4, 2, 9), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 1), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_23_8_pass :
    ∀ e ∈ tableRppW_8_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_8_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 9), (8, 4, 1, 9), (8, 4, 2, 9), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 1), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_3_1_pass :
    ∀ e ∈ tableRppW_8_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_8_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 9), (8, 4, 1, 9), (8, 4, 2, 9), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 1), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_13_4_pass :
    ∀ e ∈ tableRppW_8_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_8_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 9), (8, 4, 1, 9), (8, 4, 2, 9), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 1), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_7_2_pass :
    ∀ e ∈ tableRppW_8_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_8_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 9), (8, 4, 1, 9), (8, 4, 2, 9), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 1), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_15_4_pass :
    ∀ e ∈ tableRppW_8_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 8`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_8_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12), (8, 3, 2, 6),
   (8, 4, 0, 9), (8, 4, 1, 9), (8, 4, 2, 9), (8, 4, 3, 4), (8, 5, 0, 7), (8, 5, 1, 7),
   (8, 5, 2, 7), (8, 5, 3, 5), (8, 5, 4, 1), (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2),
   (8, 6, 3, 1), (8, 6, 4, 0)]

theorem tableRppW_8_4_1_pass :
    ∀ e ∈ tableRppW_8_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_8_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 9`) -/

def certRowsW_9_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 2, 0, 18), (9, 3, 0, 17), (9, 3, 1, 17), (9, 3, 2, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_5_8_c0_pass :
    ∀ e ∈ certRowsW_9_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_9_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 4, 0, 15), (9, 4, 1, 15), (9, 4, 2, 15), (9, 4, 3, 9), (9, 5, 4, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_5_8_c1_pass :
    ∀ e ∈ certRowsW_9_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_9_5_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 6, 0, 9), (9, 6, 1, 9), (9, 6, 2, 9), (9, 6, 3, 9), (9, 7, 6, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_5_8_c2_pass :
    ∀ e ∈ certRowsW_9_5_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_5_8_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_9_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 5, 0, 12), (9, 5, 1, 12), (9, 5, 2, 12), (9, 5, 3, 12), (9, 6, 5, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_3_4_c0_pass :
    ∀ e ∈ certRowsW_9_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_9_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 4, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_3_4_c1_pass :
    ∀ e ∈ certRowsW_9_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_9_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 6, 4, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_7_8_c0_pass :
    ∀ e ∈ certRowsW_9_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_9_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_1_1_c0_pass :
    ∀ e ∈ certRowsW_9_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_9_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 4, 0, 14), (9, 4, 1, 14), (9, 4, 2, 14), (9, 5, 4, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_5_4_c0_pass :
    ∀ e ∈ certRowsW_9_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_9_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 3, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_5_4_c1_pass :
    ∀ e ∈ certRowsW_9_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_9_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 2, 0, 17), (9, 3, 0, 16), (9, 3, 1, 16), (9, 3, 2, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_11_8_c0_pass :
    ∀ e ∈ certRowsW_9_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_9_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 4, 3, 8), (9, 6, 0, 8), (9, 6, 1, 8), (9, 6, 2, 8), (9, 6, 3, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_11_8_c1_pass :
    ∀ e ∈ certRowsW_9_11_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_9_11_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 6, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_11_8_c2_pass :
    ∀ e ∈ certRowsW_9_11_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_11_8_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_9_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 5, 0, 11), (9, 5, 1, 11), (9, 5, 2, 11), (9, 5, 3, 11), (9, 6, 5, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_3_2_c0_pass :
    ∀ e ∈ certRowsW_9_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_9_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 2, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_13_8_c0_pass :
    ∀ e ∈ certRowsW_9_13_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_9_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 6, 4, 6), (9, 7, 4, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_15_8_c0_pass :
    ∀ e ∈ certRowsW_9_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_9_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 1, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_2_1_c0_pass :
    ∀ e ∈ certRowsW_9_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_9_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 5, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_9_4_c0_pass :
    ∀ e ∈ certRowsW_9_9_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_9_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 5, 4, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_19_8_c0_pass :
    ∀ e ∈ certRowsW_9_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_9_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 5, 0, 10), (9, 5, 1, 10), (9, 5, 2, 10), (9, 5, 3, 10), (9, 6, 0, 7), (9, 6, 1, 7),
   (9, 6, 2, 7), (9, 6, 3, 7), (9, 6, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_3_1_c0_pass :
    ∀ e ∈ certRowsW_9_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_9_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 3, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_3_1_c1_pass :
    ∀ e ∈ certRowsW_9_3_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_9_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_9_2_c0_pass :
    ∀ e ∈ certRowsW_9_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8), (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12),
   (9, 4, 3, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_9_2_c1_pass :
    ∀ e ∈ certRowsW_9_9_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 5, 0, 9), (9, 5, 1, 9), (9, 5, 2, 9), (9, 5, 3, 9), (9, 5, 4, 4), (9, 6, 0, 6),
   (9, 6, 1, 6), (9, 6, 2, 6), (9, 6, 3, 6), (9, 6, 4, 5), (9, 6, 5, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_9_2_c2_pass :
    ∀ e ∈ certRowsW_9_9_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_9_9_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2), (9, 7, 3, 1), (9, 7, 4, 1), (9, 7, 5, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_9_9_2_c3_pass :
    ∀ e ∈ certRowsW_9_9_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_9_9_2_c3 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certTableW_9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_9_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_9_5_8_c1),
  ((5 : ℚ) / 8, certRowsW_9_5_8_c2),
  ((3 : ℚ) / 4, certRowsW_9_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_9_3_4_c1),
  ((7 : ℚ) / 8, certRowsW_9_7_8_c0),
  ((1 : ℚ), certRowsW_9_1_1_c0),
  ((5 : ℚ) / 4, certRowsW_9_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_9_5_4_c1),
  ((11 : ℚ) / 8, certRowsW_9_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_9_11_8_c1),
  ((11 : ℚ) / 8, certRowsW_9_11_8_c2),
  ((3 : ℚ) / 2, certRowsW_9_3_2_c0),
  ((13 : ℚ) / 8, certRowsW_9_13_8_c0),
  ((15 : ℚ) / 8, certRowsW_9_15_8_c0),
  ((2 : ℚ), certRowsW_9_2_1_c0),
  ((9 : ℚ) / 4, certRowsW_9_9_4_c0),
  ((19 : ℚ) / 8, certRowsW_9_19_8_c0),
  ((3 : ℚ), certRowsW_9_3_1_c0),
  ((3 : ℚ), certRowsW_9_3_1_c1),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c1),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c2),
  ((9 : ℚ) / 2, certRowsW_9_9_2_c3)
]

theorem certTableW_9_pass :
    ∀ p ∈ certTableW_9, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_9_5_8_c0_pass e he
  · exact certRowsW_9_5_8_c1_pass e he
  · exact certRowsW_9_5_8_c2_pass e he
  · exact certRowsW_9_3_4_c0_pass e he
  · exact certRowsW_9_3_4_c1_pass e he
  · exact certRowsW_9_7_8_c0_pass e he
  · exact certRowsW_9_1_1_c0_pass e he
  · exact certRowsW_9_5_4_c0_pass e he
  · exact certRowsW_9_5_4_c1_pass e he
  · exact certRowsW_9_11_8_c0_pass e he
  · exact certRowsW_9_11_8_c1_pass e he
  · exact certRowsW_9_11_8_c2_pass e he
  · exact certRowsW_9_3_2_c0_pass e he
  · exact certRowsW_9_13_8_c0_pass e he
  · exact certRowsW_9_15_8_c0_pass e he
  · exact certRowsW_9_2_1_c0_pass e he
  · exact certRowsW_9_9_4_c0_pass e he
  · exact certRowsW_9_19_8_c0_pass e he
  · exact certRowsW_9_3_1_c0_pass e he
  · exact certRowsW_9_3_1_c1_pass e he
  · exact certRowsW_9_9_2_c0_pass e he
  · exact certRowsW_9_9_2_c1_pass e he
  · exact certRowsW_9_9_2_c2_pass e he
  · exact certRowsW_9_9_2_c3_pass e he

/-! ## Per-Slice Tables (`n = 9`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_9_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 18), (9, 2, 1, 9), (9, 3, 0, 17), (9, 3, 1, 17), (9, 3, 2, 10),
   (9, 4, 0, 15), (9, 4, 1, 15), (9, 4, 2, 15), (9, 4, 3, 9), (9, 5, 0, 12), (9, 5, 1, 12),
   (9, 5, 2, 12), (9, 5, 3, 12), (9, 5, 4, 7), (9, 6, 0, 9), (9, 6, 1, 9), (9, 6, 2, 9),
   (9, 6, 3, 9), (9, 6, 4, 7), (9, 6, 5, 4), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 3), (9, 7, 4, 3), (9, 7, 5, 2), (9, 7, 6, 1)]

theorem tableRppW_9_5_8_pass :
    ∀ e ∈ tableRppW_9_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_9_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 17), (9, 2, 1, 9), (9, 3, 0, 16), (9, 3, 1, 16), (9, 3, 2, 9),
   (9, 4, 0, 14), (9, 4, 1, 14), (9, 4, 2, 14), (9, 4, 3, 8), (9, 5, 0, 12), (9, 5, 1, 12),
   (9, 5, 2, 12), (9, 5, 3, 12), (9, 5, 4, 6), (9, 6, 0, 8), (9, 6, 1, 8), (9, 6, 2, 8),
   (9, 6, 3, 8), (9, 6, 4, 7), (9, 6, 5, 4), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 3), (9, 7, 4, 3), (9, 7, 5, 2), (9, 7, 6, 0)]

theorem tableRppW_9_3_4_pass :
    ∀ e ∈ tableRppW_9_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_9_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 17), (9, 2, 1, 9), (9, 3, 0, 16), (9, 3, 1, 16), (9, 3, 2, 9),
   (9, 4, 0, 14), (9, 4, 1, 14), (9, 4, 2, 14), (9, 4, 3, 8), (9, 5, 0, 11), (9, 5, 1, 11),
   (9, 5, 2, 11), (9, 5, 3, 11), (9, 5, 4, 6), (9, 6, 0, 8), (9, 6, 1, 8), (9, 6, 2, 8),
   (9, 6, 3, 8), (9, 6, 4, 7), (9, 6, 5, 3), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 3), (9, 7, 4, 2), (9, 7, 5, 2), (9, 7, 6, 0)]

theorem tableRppW_9_7_8_pass :
    ∀ e ∈ tableRppW_9_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_9_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 17), (9, 2, 1, 9), (9, 3, 0, 16), (9, 3, 1, 16), (9, 3, 2, 9),
   (9, 4, 0, 14), (9, 4, 1, 14), (9, 4, 2, 14), (9, 4, 3, 8), (9, 5, 0, 11), (9, 5, 1, 11),
   (9, 5, 2, 11), (9, 5, 3, 11), (9, 5, 4, 6), (9, 6, 0, 8), (9, 6, 1, 8), (9, 6, 2, 8),
   (9, 6, 3, 8), (9, 6, 4, 6), (9, 6, 5, 3), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 3), (9, 7, 4, 2), (9, 7, 5, 2), (9, 7, 6, 0)]

theorem tableRppW_9_1_1_pass :
    ∀ e ∈ tableRppW_9_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_9_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 17), (9, 2, 1, 9), (9, 3, 0, 16), (9, 3, 1, 16), (9, 3, 2, 9),
   (9, 4, 0, 14), (9, 4, 1, 14), (9, 4, 2, 14), (9, 4, 3, 8), (9, 5, 0, 11), (9, 5, 1, 11),
   (9, 5, 2, 11), (9, 5, 3, 11), (9, 5, 4, 6), (9, 6, 0, 8), (9, 6, 1, 8), (9, 6, 2, 8),
   (9, 6, 3, 8), (9, 6, 4, 6), (9, 6, 5, 3), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 3), (9, 7, 4, 2), (9, 7, 5, 1), (9, 7, 6, 0)]

theorem tableRppW_9_9_8_pass :
    ∀ e ∈ tableRppW_9_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_9_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 17), (9, 2, 1, 9), (9, 3, 0, 16), (9, 3, 1, 16), (9, 3, 2, 9),
   (9, 4, 0, 14), (9, 4, 1, 14), (9, 4, 2, 14), (9, 4, 3, 8), (9, 5, 0, 11), (9, 5, 1, 11),
   (9, 5, 2, 11), (9, 5, 3, 11), (9, 5, 4, 6), (9, 6, 0, 8), (9, 6, 1, 8), (9, 6, 2, 8),
   (9, 6, 3, 8), (9, 6, 4, 6), (9, 6, 5, 3), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 3), (9, 7, 4, 2), (9, 7, 5, 1), (9, 7, 6, 0)]

theorem tableRppW_9_5_4_pass :
    ∀ e ∈ tableRppW_9_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_9_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 17), (9, 2, 1, 9), (9, 3, 0, 16), (9, 3, 1, 16), (9, 3, 2, 9),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 8), (9, 5, 0, 11), (9, 5, 1, 11),
   (9, 5, 2, 11), (9, 5, 3, 11), (9, 5, 4, 5), (9, 6, 0, 8), (9, 6, 1, 8), (9, 6, 2, 8),
   (9, 6, 3, 8), (9, 6, 4, 6), (9, 6, 5, 3), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 2), (9, 7, 4, 2), (9, 7, 5, 1), (9, 7, 6, 0)]

theorem tableRppW_9_11_8_pass :
    ∀ e ∈ tableRppW_9_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_9_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 7), (9, 5, 0, 11), (9, 5, 1, 11),
   (9, 5, 2, 11), (9, 5, 3, 11), (9, 5, 4, 5), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 6), (9, 6, 5, 3), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 2), (9, 7, 4, 2), (9, 7, 5, 1)]

theorem tableRppW_9_3_2_pass :
    ∀ e ∈ tableRppW_9_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_9_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 5), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 6), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 3),
   (9, 7, 3, 2), (9, 7, 4, 2), (9, 7, 5, 1)]

theorem tableRppW_9_13_8_pass :
    ∀ e ∈ tableRppW_9_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_9_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 5), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 6), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 2), (9, 7, 5, 1)]

theorem tableRppW_9_7_4_pass :
    ∀ e ∈ tableRppW_9_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_9_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 5), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 6), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 2), (9, 7, 5, 1)]

theorem tableRppW_9_15_8_pass :
    ∀ e ∈ tableRppW_9_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_9_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 5), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 3), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 1)]

theorem tableRppW_9_2_1_pass :
    ∀ e ∈ tableRppW_9_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_9_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 5), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 1)]

theorem tableRppW_9_17_8_pass :
    ∀ e ∈ tableRppW_9_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_9_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 5), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 1)]

theorem tableRppW_9_9_4_pass :
    ∀ e ∈ tableRppW_9_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_9_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 13), (9, 4, 1, 13), (9, 4, 2, 13), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 5), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_19_8_pass :
    ∀ e ∈ tableRppW_9_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_9_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 4), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_5_2_pass :
    ∀ e ∈ tableRppW_9_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_9_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 4), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_21_8_pass :
    ∀ e ∈ tableRppW_9_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_9_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 4), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_11_4_pass :
    ∀ e ∈ tableRppW_9_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_9_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 4), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_23_8_pass :
    ∀ e ∈ tableRppW_9_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_9_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 10), (9, 5, 1, 10),
   (9, 5, 2, 10), (9, 5, 3, 10), (9, 5, 4, 4), (9, 6, 0, 7), (9, 6, 1, 7), (9, 6, 2, 7),
   (9, 6, 3, 7), (9, 6, 4, 5), (9, 6, 5, 2), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 2), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_3_1_pass :
    ∀ e ∈ tableRppW_9_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_9_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 9), (9, 5, 1, 9),
   (9, 5, 2, 9), (9, 5, 3, 9), (9, 5, 4, 4), (9, 6, 0, 6), (9, 6, 1, 6), (9, 6, 2, 6),
   (9, 6, 3, 6), (9, 6, 4, 5), (9, 6, 5, 1), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 1), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_13_4_pass :
    ∀ e ∈ tableRppW_9_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_9_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 9), (9, 5, 1, 9),
   (9, 5, 2, 9), (9, 5, 3, 9), (9, 5, 4, 4), (9, 6, 0, 6), (9, 6, 1, 6), (9, 6, 2, 6),
   (9, 6, 3, 6), (9, 6, 4, 5), (9, 6, 5, 1), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 1), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_7_2_pass :
    ∀ e ∈ tableRppW_9_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_9_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 9), (9, 5, 1, 9),
   (9, 5, 2, 9), (9, 5, 3, 9), (9, 5, 4, 4), (9, 6, 0, 6), (9, 6, 1, 6), (9, 6, 2, 6),
   (9, 6, 3, 6), (9, 6, 4, 5), (9, 6, 5, 1), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 1), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_15_4_pass :
    ∀ e ∈ tableRppW_9_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_9_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 9), (9, 5, 1, 9),
   (9, 5, 2, 9), (9, 5, 3, 9), (9, 5, 4, 4), (9, 6, 0, 6), (9, 6, 1, 6), (9, 6, 2, 6),
   (9, 6, 3, 6), (9, 6, 4, 5), (9, 6, 5, 1), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 1), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_4_1_pass :
    ∀ e ∈ tableRppW_9_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 9`, `W_hi = 9/2`, `M = 64`. -/
def tableRppW_9_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 9), (9, 3, 0, 15), (9, 3, 1, 15), (9, 3, 2, 8),
   (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 7), (9, 5, 0, 9), (9, 5, 1, 9),
   (9, 5, 2, 9), (9, 5, 3, 9), (9, 5, 4, 4), (9, 6, 0, 6), (9, 6, 1, 6), (9, 6, 2, 6),
   (9, 6, 3, 6), (9, 6, 4, 5), (9, 6, 5, 1), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2),
   (9, 7, 3, 1), (9, 7, 4, 1), (9, 7, 5, 0)]

theorem tableRppW_9_9_2_pass :
    ∀ e ∈ tableRppW_9_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_9_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 10`) -/

def certRowsW_10_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 2, 0, 20), (10, 3, 2, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_5_8_c0_pass :
    ∀ e ∈ certRowsW_10_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_10_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 4, 0, 18), (10, 4, 1, 18), (10, 4, 2, 18), (10, 5, 4, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_5_8_c1_pass :
    ∀ e ∈ certRowsW_10_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_10_5_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 9), (10, 7, 1, 9), (10, 7, 2, 9), (10, 7, 3, 9), (10, 7, 4, 9), (10, 8, 7, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_5_8_c2_pass :
    ∀ e ∈ certRowsW_10_5_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_8_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 5, 0, 15), (10, 5, 1, 15), (10, 5, 2, 15), (10, 5, 3, 15), (10, 6, 0, 12), (10, 6, 1, 12),
   (10, 6, 2, 12), (10, 6, 3, 12), (10, 6, 4, 12), (10, 6, 5, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_7_8_c0_pass :
    ∀ e ∈ certRowsW_10_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 5, 7), (10, 7, 6, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_7_8_c1_pass :
    ∀ e ∈ certRowsW_10_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_10_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 3, 0, 19), (10, 3, 1, 19), (10, 4, 3, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_1_1_c0_pass :
    ∀ e ∈ certRowsW_10_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_10_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 8, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_1_1_c1_pass :
    ∀ e ∈ certRowsW_10_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_10_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 4, 0, 17), (10, 4, 1, 17), (10, 4, 2, 17), (10, 5, 4, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_5_4_c0_pass :
    ∀ e ∈ certRowsW_10_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_10_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 8), (10, 7, 1, 8), (10, 7, 2, 8), (10, 7, 3, 8), (10, 7, 4, 8), (10, 8, 7, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_11_8_c0_pass :
    ∀ e ∈ certRowsW_10_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_10_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 2, 0, 19), (10, 3, 2, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_3_2_c0_pass :
    ∀ e ∈ certRowsW_10_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_10_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 5, 0, 14), (10, 5, 1, 14), (10, 5, 2, 14), (10, 5, 3, 14), (10, 6, 0, 11), (10, 6, 1, 11),
   (10, 6, 2, 11), (10, 6, 3, 11), (10, 6, 4, 11), (10, 6, 5, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_13_8_c0_pass :
    ∀ e ∈ certRowsW_10_13_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_10_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 6, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_13_8_c1_pass :
    ∀ e ∈ certRowsW_10_13_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_10_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 8, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_7_4_c0_pass :
    ∀ e ∈ certRowsW_10_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_10_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 3, 0, 18), (10, 3, 1, 18), (10, 4, 3, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_15_8_c0_pass :
    ∀ e ∈ certRowsW_10_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_10_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 5, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_15_8_c1_pass :
    ∀ e ∈ certRowsW_10_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_10_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 8, 6, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_17_8_c0_pass :
    ∀ e ∈ certRowsW_10_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_10_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 5, 4, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_9_4_c0_pass :
    ∀ e ∈ certRowsW_10_9_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_10_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 8, 4, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_11_4_c0_pass :
    ∀ e ∈ certRowsW_10_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_10_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 5, 0, 13), (10, 5, 1, 13), (10, 5, 2, 13), (10, 5, 3, 13), (10, 6, 5, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_3_1_c0_pass :
    ∀ e ∈ certRowsW_10_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_10_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7), (10, 7, 3, 7), (10, 7, 4, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_3_1_c1_pass :
    ∀ e ∈ certRowsW_10_3_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_10_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10), (10, 6, 3, 10), (10, 6, 4, 10), (10, 7, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_13_4_c0_pass :
    ∀ e ∈ certRowsW_10_13_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_10_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_5_1_c0_pass :
    ∀ e ∈ certRowsW_10_5_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10), (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15),
   (10, 4, 3, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_5_1_c1_pass :
    ∀ e ∈ certRowsW_10_5_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 5, 0, 12), (10, 5, 1, 12), (10, 5, 2, 12), (10, 5, 3, 12), (10, 5, 4, 7), (10, 6, 0, 9),
   (10, 6, 1, 9), (10, 6, 2, 9), (10, 6, 3, 9), (10, 6, 4, 9), (10, 6, 5, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_5_1_c2_pass :
    ∀ e ∈ certRowsW_10_5_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_10_5_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 6), (10, 7, 1, 6), (10, 7, 2, 6), (10, 7, 3, 6), (10, 7, 4, 6), (10, 7, 5, 5),
   (10, 7, 6, 1), (10, 8, 0, 2), (10, 8, 1, 2), (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1),
   (10, 8, 5, 1), (10, 8, 6, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_10_5_1_c3_pass :
    ∀ e ∈ certRowsW_10_5_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_10_5_1_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certTableW_10 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_10_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_10_5_8_c1),
  ((5 : ℚ) / 8, certRowsW_10_5_8_c2),
  ((7 : ℚ) / 8, certRowsW_10_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_10_7_8_c1),
  ((1 : ℚ), certRowsW_10_1_1_c0),
  ((1 : ℚ), certRowsW_10_1_1_c1),
  ((5 : ℚ) / 4, certRowsW_10_5_4_c0),
  ((11 : ℚ) / 8, certRowsW_10_11_8_c0),
  ((3 : ℚ) / 2, certRowsW_10_3_2_c0),
  ((13 : ℚ) / 8, certRowsW_10_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_10_13_8_c1),
  ((7 : ℚ) / 4, certRowsW_10_7_4_c0),
  ((15 : ℚ) / 8, certRowsW_10_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_10_15_8_c1),
  ((17 : ℚ) / 8, certRowsW_10_17_8_c0),
  ((9 : ℚ) / 4, certRowsW_10_9_4_c0),
  ((11 : ℚ) / 4, certRowsW_10_11_4_c0),
  ((3 : ℚ), certRowsW_10_3_1_c0),
  ((3 : ℚ), certRowsW_10_3_1_c1),
  ((13 : ℚ) / 4, certRowsW_10_13_4_c0),
  ((5 : ℚ), certRowsW_10_5_1_c0),
  ((5 : ℚ), certRowsW_10_5_1_c1),
  ((5 : ℚ), certRowsW_10_5_1_c2),
  ((5 : ℚ), certRowsW_10_5_1_c3)
]

theorem certTableW_10_pass :
    ∀ p ∈ certTableW_10, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_10_5_8_c0_pass e he
  · exact certRowsW_10_5_8_c1_pass e he
  · exact certRowsW_10_5_8_c2_pass e he
  · exact certRowsW_10_7_8_c0_pass e he
  · exact certRowsW_10_7_8_c1_pass e he
  · exact certRowsW_10_1_1_c0_pass e he
  · exact certRowsW_10_1_1_c1_pass e he
  · exact certRowsW_10_5_4_c0_pass e he
  · exact certRowsW_10_11_8_c0_pass e he
  · exact certRowsW_10_3_2_c0_pass e he
  · exact certRowsW_10_13_8_c0_pass e he
  · exact certRowsW_10_13_8_c1_pass e he
  · exact certRowsW_10_7_4_c0_pass e he
  · exact certRowsW_10_15_8_c0_pass e he
  · exact certRowsW_10_15_8_c1_pass e he
  · exact certRowsW_10_17_8_c0_pass e he
  · exact certRowsW_10_9_4_c0_pass e he
  · exact certRowsW_10_11_4_c0_pass e he
  · exact certRowsW_10_3_1_c0_pass e he
  · exact certRowsW_10_3_1_c1_pass e he
  · exact certRowsW_10_13_4_c0_pass e he
  · exact certRowsW_10_5_1_c0_pass e he
  · exact certRowsW_10_5_1_c1_pass e he
  · exact certRowsW_10_5_1_c2_pass e he
  · exact certRowsW_10_5_1_c3_pass e he

/-! ## Per-Slice Tables (`n = 10`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_10_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 20), (10, 2, 1, 10), (10, 3, 0, 19), (10, 3, 1, 19), (10, 3, 2, 12),
   (10, 4, 0, 18), (10, 4, 1, 18), (10, 4, 2, 18), (10, 4, 3, 11), (10, 5, 0, 15), (10, 5, 1, 15),
   (10, 5, 2, 15), (10, 5, 3, 15), (10, 5, 4, 10), (10, 6, 0, 12), (10, 6, 1, 12), (10, 6, 2, 12),
   (10, 6, 3, 12), (10, 6, 4, 12), (10, 6, 5, 7), (10, 7, 0, 9), (10, 7, 1, 9), (10, 7, 2, 9),
   (10, 7, 3, 9), (10, 7, 4, 9), (10, 7, 5, 7), (10, 7, 6, 4), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 2), (10, 8, 7, 1)]

theorem tableRppW_10_5_8_pass :
    ∀ e ∈ tableRppW_10_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_10_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 19), (10, 2, 1, 10), (10, 3, 0, 19), (10, 3, 1, 19), (10, 3, 2, 11),
   (10, 4, 0, 17), (10, 4, 1, 17), (10, 4, 2, 17), (10, 4, 3, 11), (10, 5, 0, 15), (10, 5, 1, 15),
   (10, 5, 2, 15), (10, 5, 3, 15), (10, 5, 4, 9), (10, 6, 0, 12), (10, 6, 1, 12), (10, 6, 2, 12),
   (10, 6, 3, 12), (10, 6, 4, 12), (10, 6, 5, 7), (10, 7, 0, 8), (10, 7, 1, 8), (10, 7, 2, 8),
   (10, 7, 3, 8), (10, 7, 4, 8), (10, 7, 5, 7), (10, 7, 6, 4), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 2), (10, 8, 7, 0)]

theorem tableRppW_10_3_4_pass :
    ∀ e ∈ tableRppW_10_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_10_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 19), (10, 2, 1, 10), (10, 3, 0, 19), (10, 3, 1, 19), (10, 3, 2, 11),
   (10, 4, 0, 17), (10, 4, 1, 17), (10, 4, 2, 17), (10, 4, 3, 11), (10, 5, 0, 15), (10, 5, 1, 15),
   (10, 5, 2, 15), (10, 5, 3, 15), (10, 5, 4, 9), (10, 6, 0, 12), (10, 6, 1, 12), (10, 6, 2, 12),
   (10, 6, 3, 12), (10, 6, 4, 12), (10, 6, 5, 7), (10, 7, 0, 8), (10, 7, 1, 8), (10, 7, 2, 8),
   (10, 7, 3, 8), (10, 7, 4, 8), (10, 7, 5, 7), (10, 7, 6, 4), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 2), (10, 8, 7, 0)]

theorem tableRppW_10_7_8_pass :
    ∀ e ∈ tableRppW_10_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_10_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 19), (10, 2, 1, 10), (10, 3, 0, 19), (10, 3, 1, 19), (10, 3, 2, 11),
   (10, 4, 0, 17), (10, 4, 1, 17), (10, 4, 2, 17), (10, 4, 3, 11), (10, 5, 0, 14), (10, 5, 1, 14),
   (10, 5, 2, 14), (10, 5, 3, 14), (10, 5, 4, 9), (10, 6, 0, 11), (10, 6, 1, 11), (10, 6, 2, 11),
   (10, 6, 3, 11), (10, 6, 4, 11), (10, 6, 5, 6), (10, 7, 0, 8), (10, 7, 1, 8), (10, 7, 2, 8),
   (10, 7, 3, 8), (10, 7, 4, 8), (10, 7, 5, 6), (10, 7, 6, 3), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 2), (10, 8, 7, 0)]

theorem tableRppW_10_1_1_pass :
    ∀ e ∈ tableRppW_10_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_10_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 19), (10, 2, 1, 10), (10, 3, 0, 18), (10, 3, 1, 18), (10, 3, 2, 11),
   (10, 4, 0, 17), (10, 4, 1, 17), (10, 4, 2, 17), (10, 4, 3, 10), (10, 5, 0, 14), (10, 5, 1, 14),
   (10, 5, 2, 14), (10, 5, 3, 14), (10, 5, 4, 9), (10, 6, 0, 11), (10, 6, 1, 11), (10, 6, 2, 11),
   (10, 6, 3, 11), (10, 6, 4, 11), (10, 6, 5, 6), (10, 7, 0, 8), (10, 7, 1, 8), (10, 7, 2, 8),
   (10, 7, 3, 8), (10, 7, 4, 8), (10, 7, 5, 6), (10, 7, 6, 3), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 1), (10, 8, 7, 0)]

theorem tableRppW_10_9_8_pass :
    ∀ e ∈ tableRppW_10_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_10_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 19), (10, 2, 1, 10), (10, 3, 0, 18), (10, 3, 1, 18), (10, 3, 2, 11),
   (10, 4, 0, 17), (10, 4, 1, 17), (10, 4, 2, 17), (10, 4, 3, 10), (10, 5, 0, 14), (10, 5, 1, 14),
   (10, 5, 2, 14), (10, 5, 3, 14), (10, 5, 4, 9), (10, 6, 0, 11), (10, 6, 1, 11), (10, 6, 2, 11),
   (10, 6, 3, 11), (10, 6, 4, 11), (10, 6, 5, 6), (10, 7, 0, 8), (10, 7, 1, 8), (10, 7, 2, 8),
   (10, 7, 3, 8), (10, 7, 4, 8), (10, 7, 5, 6), (10, 7, 6, 3), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 1), (10, 8, 7, 0)]

theorem tableRppW_10_5_4_pass :
    ∀ e ∈ tableRppW_10_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_10_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 19), (10, 2, 1, 10), (10, 3, 0, 18), (10, 3, 1, 18), (10, 3, 2, 11),
   (10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 4, 3, 10), (10, 5, 0, 14), (10, 5, 1, 14),
   (10, 5, 2, 14), (10, 5, 3, 14), (10, 5, 4, 8), (10, 6, 0, 11), (10, 6, 1, 11), (10, 6, 2, 11),
   (10, 6, 3, 11), (10, 6, 4, 11), (10, 6, 5, 6), (10, 7, 0, 8), (10, 7, 1, 8), (10, 7, 2, 8),
   (10, 7, 3, 8), (10, 7, 4, 8), (10, 7, 5, 6), (10, 7, 6, 3), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 1), (10, 8, 7, 0)]

theorem tableRppW_10_11_8_pass :
    ∀ e ∈ tableRppW_10_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_10_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 19), (10, 2, 1, 10), (10, 3, 0, 18), (10, 3, 1, 18), (10, 3, 2, 11),
   (10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 4, 3, 10), (10, 5, 0, 14), (10, 5, 1, 14),
   (10, 5, 2, 14), (10, 5, 3, 14), (10, 5, 4, 8), (10, 6, 0, 11), (10, 6, 1, 11), (10, 6, 2, 11),
   (10, 6, 3, 11), (10, 6, 4, 11), (10, 6, 5, 6), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 6), (10, 7, 6, 3), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 1)]

theorem tableRppW_10_3_2_pass :
    ∀ e ∈ tableRppW_10_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_10_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 18), (10, 3, 1, 18), (10, 3, 2, 10),
   (10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 4, 3, 10), (10, 5, 0, 14), (10, 5, 1, 14),
   (10, 5, 2, 14), (10, 5, 3, 14), (10, 5, 4, 8), (10, 6, 0, 11), (10, 6, 1, 11), (10, 6, 2, 11),
   (10, 6, 3, 11), (10, 6, 4, 11), (10, 6, 5, 6), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 6), (10, 7, 6, 3), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 1)]

theorem tableRppW_10_13_8_pass :
    ∀ e ∈ tableRppW_10_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_10_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 18), (10, 3, 1, 18), (10, 3, 2, 10),
   (10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 4, 3, 10), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 8), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 6), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 2), (10, 8, 6, 1)]

theorem tableRppW_10_7_4_pass :
    ∀ e ∈ tableRppW_10_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_10_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 18), (10, 3, 1, 18), (10, 3, 2, 10),
   (10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 4, 3, 10), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 8), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 6), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 1), (10, 8, 6, 1)]

theorem tableRppW_10_15_8_pass :
    ∀ e ∈ tableRppW_10_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_10_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 8), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 1), (10, 8, 6, 1)]

theorem tableRppW_10_2_1_pass :
    ∀ e ∈ tableRppW_10_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_10_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 8), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 1), (10, 8, 6, 1)]

theorem tableRppW_10_17_8_pass :
    ∀ e ∈ tableRppW_10_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_10_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 16), (10, 4, 1, 16), (10, 4, 2, 16), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 8), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_9_4_pass :
    ∀ e ∈ tableRppW_10_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_10_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 7), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_19_8_pass :
    ∀ e ∈ tableRppW_10_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_10_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 7), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_5_2_pass :
    ∀ e ∈ tableRppW_10_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_10_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 7), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_21_8_pass :
    ∀ e ∈ tableRppW_10_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_10_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 7), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 2), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_11_4_pass :
    ∀ e ∈ tableRppW_10_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_10_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 7), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_23_8_pass :
    ∀ e ∈ tableRppW_10_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_10_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 13), (10, 5, 1, 13),
   (10, 5, 2, 13), (10, 5, 3, 13), (10, 5, 4, 7), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 5), (10, 7, 0, 7), (10, 7, 1, 7), (10, 7, 2, 7),
   (10, 7, 3, 7), (10, 7, 4, 7), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_3_1_pass :
    ∀ e ∈ tableRppW_10_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_10_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 12), (10, 5, 1, 12),
   (10, 5, 2, 12), (10, 5, 3, 12), (10, 5, 4, 7), (10, 6, 0, 10), (10, 6, 1, 10), (10, 6, 2, 10),
   (10, 6, 3, 10), (10, 6, 4, 10), (10, 6, 5, 4), (10, 7, 0, 6), (10, 7, 1, 6), (10, 7, 2, 6),
   (10, 7, 3, 6), (10, 7, 4, 6), (10, 7, 5, 5), (10, 7, 6, 2), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_13_4_pass :
    ∀ e ∈ tableRppW_10_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_10_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 12), (10, 5, 1, 12),
   (10, 5, 2, 12), (10, 5, 3, 12), (10, 5, 4, 7), (10, 6, 0, 9), (10, 6, 1, 9), (10, 6, 2, 9),
   (10, 6, 3, 9), (10, 6, 4, 9), (10, 6, 5, 4), (10, 7, 0, 6), (10, 7, 1, 6), (10, 7, 2, 6),
   (10, 7, 3, 6), (10, 7, 4, 6), (10, 7, 5, 5), (10, 7, 6, 1), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_7_2_pass :
    ∀ e ∈ tableRppW_10_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_10_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 12), (10, 5, 1, 12),
   (10, 5, 2, 12), (10, 5, 3, 12), (10, 5, 4, 7), (10, 6, 0, 9), (10, 6, 1, 9), (10, 6, 2, 9),
   (10, 6, 3, 9), (10, 6, 4, 9), (10, 6, 5, 4), (10, 7, 0, 6), (10, 7, 1, 6), (10, 7, 2, 6),
   (10, 7, 3, 6), (10, 7, 4, 6), (10, 7, 5, 5), (10, 7, 6, 1), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_15_4_pass :
    ∀ e ∈ tableRppW_10_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_10_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 12), (10, 5, 1, 12),
   (10, 5, 2, 12), (10, 5, 3, 12), (10, 5, 4, 7), (10, 6, 0, 9), (10, 6, 1, 9), (10, 6, 2, 9),
   (10, 6, 3, 9), (10, 6, 4, 9), (10, 6, 5, 4), (10, 7, 0, 6), (10, 7, 1, 6), (10, 7, 2, 6),
   (10, 7, 3, 6), (10, 7, 4, 6), (10, 7, 5, 5), (10, 7, 6, 1), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_4_1_pass :
    ∀ e ∈ tableRppW_10_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 9/2`, `M = 64`. -/
def tableRppW_10_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 12), (10, 5, 1, 12),
   (10, 5, 2, 12), (10, 5, 3, 12), (10, 5, 4, 7), (10, 6, 0, 9), (10, 6, 1, 9), (10, 6, 2, 9),
   (10, 6, 3, 9), (10, 6, 4, 9), (10, 6, 5, 4), (10, 7, 0, 6), (10, 7, 1, 6), (10, 7, 2, 6),
   (10, 7, 3, 6), (10, 7, 4, 6), (10, 7, 5, 5), (10, 7, 6, 1), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_9_2_pass :
    ∀ e ∈ tableRppW_10_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 10`, `W_hi = 5/1`, `M = 64`. -/
def tableRppW_10_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17), (10, 3, 2, 10),
   (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9), (10, 5, 0, 12), (10, 5, 1, 12),
   (10, 5, 2, 12), (10, 5, 3, 12), (10, 5, 4, 7), (10, 6, 0, 9), (10, 6, 1, 9), (10, 6, 2, 9),
   (10, 6, 3, 9), (10, 6, 4, 9), (10, 6, 5, 4), (10, 7, 0, 6), (10, 7, 1, 6), (10, 7, 2, 6),
   (10, 7, 3, 6), (10, 7, 4, 6), (10, 7, 5, 5), (10, 7, 6, 1), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

theorem tableRppW_10_5_1_pass :
    ∀ e ∈ tableRppW_10_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_10_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 11`) -/

def certRowsW_11_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2, 0, 22), (11, 3, 2, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_5_8_c0_pass :
    ∀ e ∈ certRowsW_11_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_11_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 21), (11, 4, 1, 21), (11, 4, 2, 21), (11, 5, 4, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_5_8_c1_pass :
    ∀ e ∈ certRowsW_11_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_11_5_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 16), (11, 6, 1, 16), (11, 6, 2, 16), (11, 6, 3, 16), (11, 6, 4, 16), (11, 7, 6, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_5_8_c2_pass :
    ∀ e ∈ certRowsW_11_5_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_8_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_11_5_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 9), (11, 8, 1, 9), (11, 8, 2, 9), (11, 8, 3, 9), (11, 8, 4, 9), (11, 8, 5, 9),
   (11, 9, 8, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_5_8_c3_pass :
    ∀ e ∈ certRowsW_11_5_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_5_8_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_11_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 22), (11, 3, 1, 22), (11, 4, 3, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_3_4_c0_pass :
    ∀ e ∈ certRowsW_11_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_11_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_7_8_c0_pass :
    ∀ e ∈ certRowsW_11_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_11_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 18), (11, 5, 1, 18), (11, 5, 2, 18), (11, 5, 3, 18), (11, 6, 5, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_1_1_c0_pass :
    ∀ e ∈ certRowsW_11_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 12), (11, 7, 1, 12), (11, 7, 2, 12), (11, 7, 3, 12), (11, 7, 4, 12), (11, 7, 5, 12),
   (11, 8, 6, 7), (11, 8, 7, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_1_1_c1_pass :
    ∀ e ∈ certRowsW_11_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_11_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 20), (11, 4, 1, 20), (11, 4, 2, 20), (11, 5, 4, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_9_8_c0_pass :
    ∀ e ∈ certRowsW_11_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_9_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 15), (11, 6, 1, 15), (11, 6, 2, 15), (11, 6, 3, 15), (11, 6, 4, 15), (11, 7, 6, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_9_8_c1_pass :
    ∀ e ∈ certRowsW_11_9_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_8_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_11_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 21), (11, 3, 1, 21), (11, 4, 3, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_11_8_c0_pass :
    ∀ e ∈ certRowsW_11_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_11_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 8), (11, 8, 1, 8), (11, 8, 2, 8), (11, 8, 3, 8), (11, 8, 4, 8), (11, 8, 5, 8),
   (11, 9, 8, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_11_8_c1_pass :
    ∀ e ∈ certRowsW_11_11_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_11_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_7_4_c0_pass :
    ∀ e ∈ certRowsW_11_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_11_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 17), (11, 5, 1, 17), (11, 5, 2, 17), (11, 5, 3, 17), (11, 6, 5, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_15_8_c0_pass :
    ∀ e ∈ certRowsW_11_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 11), (11, 7, 1, 11), (11, 7, 2, 11), (11, 7, 3, 11), (11, 7, 4, 11), (11, 7, 5, 11),
   (11, 8, 6, 6), (11, 8, 7, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_15_8_c1_pass :
    ∀ e ∈ certRowsW_11_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_11_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 4, 0, 19), (11, 4, 1, 19), (11, 4, 2, 19), (11, 5, 4, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_2_1_c0_pass :
    ∀ e ∈ certRowsW_11_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_11_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 14), (11, 6, 1, 14), (11, 6, 2, 14), (11, 6, 3, 14), (11, 6, 4, 14), (11, 7, 6, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_2_1_c1_pass :
    ∀ e ∈ certRowsW_11_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_11_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 7, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_2_1_c2_pass :
    ∀ e ∈ certRowsW_11_2_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_11_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_21_8_c0_pass :
    ∀ e ∈ certRowsW_11_21_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_11_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 7), (11, 8, 1, 7), (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_23_8_c0_pass :
    ∀ e ∈ certRowsW_11_23_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_11_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 16), (11, 5, 1, 16), (11, 5, 2, 16), (11, 5, 3, 16), (11, 6, 5, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_3_1_c0_pass :
    ∀ e ∈ certRowsW_11_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_11_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10), (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10),
   (11, 8, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_7_2_c0_pass :
    ∀ e ∈ certRowsW_11_7_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_11_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13), (11, 6, 3, 13), (11, 6, 4, 13), (11, 7, 6, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_15_4_c0_pass :
    ∀ e ∈ certRowsW_11_15_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_11_15_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 4, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_15_4_c1_pass :
    ∀ e ∈ certRowsW_11_15_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_15_4_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_11_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 6, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_4_1_c0_pass :
    ∀ e ∈ certRowsW_11_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_11_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 6, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_9_2_c0_pass :
    ∀ e ∈ certRowsW_11_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_11_2_c0_pass :
    ∀ e ∈ certRowsW_11_11_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13), (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18),
   (11, 4, 3, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_11_2_c1_pass :
    ∀ e ∈ certRowsW_11_11_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 5, 0, 15), (11, 5, 1, 15), (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10), (11, 6, 0, 12),
   (11, 6, 1, 12), (11, 6, 2, 12), (11, 6, 3, 12), (11, 6, 4, 12), (11, 6, 5, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_11_2_c2_pass :
    ∀ e ∈ certRowsW_11_11_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 7, 0, 9), (11, 7, 1, 9), (11, 7, 2, 9), (11, 7, 3, 9), (11, 7, 4, 9), (11, 7, 5, 9),
   (11, 7, 6, 4), (11, 8, 0, 6), (11, 8, 1, 6), (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6),
   (11, 8, 5, 6), (11, 8, 6, 4), (11, 8, 7, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_11_2_c3_pass :
    ∀ e ∈ certRowsW_11_11_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_11_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 1), (11, 9, 5, 1),
   (11, 9, 6, 0), (11, 9, 7, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_11_11_2_c4_pass :
    ∀ e ∈ certRowsW_11_11_2_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_11_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certTableW_11 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_11_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_11_5_8_c1),
  ((5 : ℚ) / 8, certRowsW_11_5_8_c2),
  ((5 : ℚ) / 8, certRowsW_11_5_8_c3),
  ((3 : ℚ) / 4, certRowsW_11_3_4_c0),
  ((7 : ℚ) / 8, certRowsW_11_7_8_c0),
  ((1 : ℚ), certRowsW_11_1_1_c0),
  ((1 : ℚ), certRowsW_11_1_1_c1),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c0),
  ((9 : ℚ) / 8, certRowsW_11_9_8_c1),
  ((11 : ℚ) / 8, certRowsW_11_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_11_11_8_c1),
  ((7 : ℚ) / 4, certRowsW_11_7_4_c0),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_11_15_8_c1),
  ((2 : ℚ), certRowsW_11_2_1_c0),
  ((2 : ℚ), certRowsW_11_2_1_c1),
  ((2 : ℚ), certRowsW_11_2_1_c2),
  ((21 : ℚ) / 8, certRowsW_11_21_8_c0),
  ((23 : ℚ) / 8, certRowsW_11_23_8_c0),
  ((3 : ℚ), certRowsW_11_3_1_c0),
  ((7 : ℚ) / 2, certRowsW_11_7_2_c0),
  ((15 : ℚ) / 4, certRowsW_11_15_4_c0),
  ((15 : ℚ) / 4, certRowsW_11_15_4_c1),
  ((4 : ℚ), certRowsW_11_4_1_c0),
  ((9 : ℚ) / 2, certRowsW_11_9_2_c0),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c1),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c2),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c3),
  ((11 : ℚ) / 2, certRowsW_11_11_2_c4)
]

theorem certTableW_11_pass :
    ∀ p ∈ certTableW_11, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_11_5_8_c0_pass e he
  · exact certRowsW_11_5_8_c1_pass e he
  · exact certRowsW_11_5_8_c2_pass e he
  · exact certRowsW_11_5_8_c3_pass e he
  · exact certRowsW_11_3_4_c0_pass e he
  · exact certRowsW_11_7_8_c0_pass e he
  · exact certRowsW_11_1_1_c0_pass e he
  · exact certRowsW_11_1_1_c1_pass e he
  · exact certRowsW_11_9_8_c0_pass e he
  · exact certRowsW_11_9_8_c1_pass e he
  · exact certRowsW_11_11_8_c0_pass e he
  · exact certRowsW_11_11_8_c1_pass e he
  · exact certRowsW_11_7_4_c0_pass e he
  · exact certRowsW_11_15_8_c0_pass e he
  · exact certRowsW_11_15_8_c1_pass e he
  · exact certRowsW_11_2_1_c0_pass e he
  · exact certRowsW_11_2_1_c1_pass e he
  · exact certRowsW_11_2_1_c2_pass e he
  · exact certRowsW_11_21_8_c0_pass e he
  · exact certRowsW_11_23_8_c0_pass e he
  · exact certRowsW_11_3_1_c0_pass e he
  · exact certRowsW_11_7_2_c0_pass e he
  · exact certRowsW_11_15_4_c0_pass e he
  · exact certRowsW_11_15_4_c1_pass e he
  · exact certRowsW_11_4_1_c0_pass e he
  · exact certRowsW_11_9_2_c0_pass e he
  · exact certRowsW_11_11_2_c0_pass e he
  · exact certRowsW_11_11_2_c1_pass e he
  · exact certRowsW_11_11_2_c2_pass e he
  · exact certRowsW_11_11_2_c3_pass e he
  · exact certRowsW_11_11_2_c4_pass e he

/-! ## Per-Slice Tables (`n = 11`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_11_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 22), (11, 2, 1, 12), (11, 3, 0, 22), (11, 3, 1, 22), (11, 3, 2, 14),
   (11, 4, 0, 21), (11, 4, 1, 21), (11, 4, 2, 21), (11, 4, 3, 14), (11, 5, 0, 18), (11, 5, 1, 18),
   (11, 5, 2, 18), (11, 5, 3, 18), (11, 5, 4, 13), (11, 6, 0, 16), (11, 6, 1, 16), (11, 6, 2, 16),
   (11, 6, 3, 16), (11, 6, 4, 16), (11, 6, 5, 10), (11, 7, 0, 12), (11, 7, 1, 12), (11, 7, 2, 12),
   (11, 7, 3, 12), (11, 7, 4, 12), (11, 7, 5, 12), (11, 7, 6, 8), (11, 8, 0, 9), (11, 8, 1, 9),
   (11, 8, 2, 9), (11, 8, 3, 9), (11, 8, 4, 9), (11, 8, 5, 9), (11, 8, 6, 7), (11, 8, 7, 4),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 2), (11, 9, 8, 1)]

theorem tableRppW_11_5_8_pass :
    ∀ e ∈ tableRppW_11_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_11_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 22), (11, 3, 1, 22), (11, 3, 2, 13),
   (11, 4, 0, 20), (11, 4, 1, 20), (11, 4, 2, 20), (11, 4, 3, 14), (11, 5, 0, 18), (11, 5, 1, 18),
   (11, 5, 2, 18), (11, 5, 3, 18), (11, 5, 4, 12), (11, 6, 0, 15), (11, 6, 1, 15), (11, 6, 2, 15),
   (11, 6, 3, 15), (11, 6, 4, 15), (11, 6, 5, 10), (11, 7, 0, 12), (11, 7, 1, 12), (11, 7, 2, 12),
   (11, 7, 3, 12), (11, 7, 4, 12), (11, 7, 5, 12), (11, 7, 6, 7), (11, 8, 0, 8), (11, 8, 1, 8),
   (11, 8, 2, 8), (11, 8, 3, 8), (11, 8, 4, 8), (11, 8, 5, 8), (11, 8, 6, 7), (11, 8, 7, 4),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 2), (11, 9, 8, 0)]

theorem tableRppW_11_3_4_pass :
    ∀ e ∈ tableRppW_11_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_11_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 21), (11, 3, 1, 21), (11, 3, 2, 13),
   (11, 4, 0, 20), (11, 4, 1, 20), (11, 4, 2, 20), (11, 4, 3, 13), (11, 5, 0, 18), (11, 5, 1, 18),
   (11, 5, 2, 18), (11, 5, 3, 18), (11, 5, 4, 12), (11, 6, 0, 15), (11, 6, 1, 15), (11, 6, 2, 15),
   (11, 6, 3, 15), (11, 6, 4, 15), (11, 6, 5, 10), (11, 7, 0, 12), (11, 7, 1, 12), (11, 7, 2, 12),
   (11, 7, 3, 12), (11, 7, 4, 12), (11, 7, 5, 12), (11, 7, 6, 7), (11, 8, 0, 8), (11, 8, 1, 8),
   (11, 8, 2, 8), (11, 8, 3, 8), (11, 8, 4, 8), (11, 8, 5, 8), (11, 8, 6, 7), (11, 8, 7, 4),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 2), (11, 9, 8, 0)]

theorem tableRppW_11_7_8_pass :
    ∀ e ∈ tableRppW_11_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_11_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 21), (11, 3, 1, 21), (11, 3, 2, 13),
   (11, 4, 0, 20), (11, 4, 1, 20), (11, 4, 2, 20), (11, 4, 3, 13), (11, 5, 0, 18), (11, 5, 1, 18),
   (11, 5, 2, 18), (11, 5, 3, 18), (11, 5, 4, 12), (11, 6, 0, 15), (11, 6, 1, 15), (11, 6, 2, 15),
   (11, 6, 3, 15), (11, 6, 4, 15), (11, 6, 5, 10), (11, 7, 0, 12), (11, 7, 1, 12), (11, 7, 2, 12),
   (11, 7, 3, 12), (11, 7, 4, 12), (11, 7, 5, 12), (11, 7, 6, 7), (11, 8, 0, 8), (11, 8, 1, 8),
   (11, 8, 2, 8), (11, 8, 3, 8), (11, 8, 4, 8), (11, 8, 5, 8), (11, 8, 6, 7), (11, 8, 7, 4),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 1), (11, 9, 8, 0)]

theorem tableRppW_11_1_1_pass :
    ∀ e ∈ tableRppW_11_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_11_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 21), (11, 3, 1, 21), (11, 3, 2, 13),
   (11, 4, 0, 20), (11, 4, 1, 20), (11, 4, 2, 20), (11, 4, 3, 13), (11, 5, 0, 17), (11, 5, 1, 17),
   (11, 5, 2, 17), (11, 5, 3, 17), (11, 5, 4, 12), (11, 6, 0, 15), (11, 6, 1, 15), (11, 6, 2, 15),
   (11, 6, 3, 15), (11, 6, 4, 15), (11, 6, 5, 9), (11, 7, 0, 11), (11, 7, 1, 11), (11, 7, 2, 11),
   (11, 7, 3, 11), (11, 7, 4, 11), (11, 7, 5, 11), (11, 7, 6, 7), (11, 8, 0, 8), (11, 8, 1, 8),
   (11, 8, 2, 8), (11, 8, 3, 8), (11, 8, 4, 8), (11, 8, 5, 8), (11, 8, 6, 6), (11, 8, 7, 3),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 1), (11, 9, 8, 0)]

theorem tableRppW_11_9_8_pass :
    ∀ e ∈ tableRppW_11_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_11_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 21), (11, 3, 1, 21), (11, 3, 2, 13),
   (11, 4, 0, 19), (11, 4, 1, 19), (11, 4, 2, 19), (11, 4, 3, 13), (11, 5, 0, 17), (11, 5, 1, 17),
   (11, 5, 2, 17), (11, 5, 3, 17), (11, 5, 4, 11), (11, 6, 0, 14), (11, 6, 1, 14), (11, 6, 2, 14),
   (11, 6, 3, 14), (11, 6, 4, 14), (11, 6, 5, 9), (11, 7, 0, 11), (11, 7, 1, 11), (11, 7, 2, 11),
   (11, 7, 3, 11), (11, 7, 4, 11), (11, 7, 5, 11), (11, 7, 6, 6), (11, 8, 0, 8), (11, 8, 1, 8),
   (11, 8, 2, 8), (11, 8, 3, 8), (11, 8, 4, 8), (11, 8, 5, 8), (11, 8, 6, 6), (11, 8, 7, 3),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 1), (11, 9, 8, 0)]

theorem tableRppW_11_5_4_pass :
    ∀ e ∈ tableRppW_11_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_11_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 21), (11, 3, 1, 21), (11, 3, 2, 13),
   (11, 4, 0, 19), (11, 4, 1, 19), (11, 4, 2, 19), (11, 4, 3, 13), (11, 5, 0, 17), (11, 5, 1, 17),
   (11, 5, 2, 17), (11, 5, 3, 17), (11, 5, 4, 11), (11, 6, 0, 14), (11, 6, 1, 14), (11, 6, 2, 14),
   (11, 6, 3, 14), (11, 6, 4, 14), (11, 6, 5, 9), (11, 7, 0, 11), (11, 7, 1, 11), (11, 7, 2, 11),
   (11, 7, 3, 11), (11, 7, 4, 11), (11, 7, 5, 11), (11, 7, 6, 6), (11, 8, 0, 8), (11, 8, 1, 8),
   (11, 8, 2, 8), (11, 8, 3, 8), (11, 8, 4, 8), (11, 8, 5, 8), (11, 8, 6, 6), (11, 8, 7, 3),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 1), (11, 9, 8, 0)]

theorem tableRppW_11_11_8_pass :
    ∀ e ∈ tableRppW_11_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_11_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 19), (11, 4, 1, 19), (11, 4, 2, 19), (11, 4, 3, 12), (11, 5, 0, 17), (11, 5, 1, 17),
   (11, 5, 2, 17), (11, 5, 3, 17), (11, 5, 4, 11), (11, 6, 0, 14), (11, 6, 1, 14), (11, 6, 2, 14),
   (11, 6, 3, 14), (11, 6, 4, 14), (11, 6, 5, 9), (11, 7, 0, 11), (11, 7, 1, 11), (11, 7, 2, 11),
   (11, 7, 3, 11), (11, 7, 4, 11), (11, 7, 5, 11), (11, 7, 6, 6), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 6), (11, 8, 7, 3),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 1)]

theorem tableRppW_11_3_2_pass :
    ∀ e ∈ tableRppW_11_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_11_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 19), (11, 4, 1, 19), (11, 4, 2, 19), (11, 4, 3, 12), (11, 5, 0, 17), (11, 5, 1, 17),
   (11, 5, 2, 17), (11, 5, 3, 17), (11, 5, 4, 11), (11, 6, 0, 14), (11, 6, 1, 14), (11, 6, 2, 14),
   (11, 6, 3, 14), (11, 6, 4, 14), (11, 6, 5, 9), (11, 7, 0, 11), (11, 7, 1, 11), (11, 7, 2, 11),
   (11, 7, 3, 11), (11, 7, 4, 11), (11, 7, 5, 11), (11, 7, 6, 6), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 6), (11, 8, 7, 3),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 1)]

theorem tableRppW_11_13_8_pass :
    ∀ e ∈ tableRppW_11_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_11_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 19), (11, 4, 1, 19), (11, 4, 2, 19), (11, 4, 3, 12), (11, 5, 0, 17), (11, 5, 1, 17),
   (11, 5, 2, 17), (11, 5, 3, 17), (11, 5, 4, 11), (11, 6, 0, 14), (11, 6, 1, 14), (11, 6, 2, 14),
   (11, 6, 3, 14), (11, 6, 4, 14), (11, 6, 5, 9), (11, 7, 0, 11), (11, 7, 1, 11), (11, 7, 2, 11),
   (11, 7, 3, 11), (11, 7, 4, 11), (11, 7, 5, 11), (11, 7, 6, 6), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 6), (11, 8, 7, 3),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 2), (11, 9, 7, 1)]

theorem tableRppW_11_7_4_pass :
    ∀ e ∈ tableRppW_11_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_11_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 19), (11, 4, 1, 19), (11, 4, 2, 19), (11, 4, 3, 12), (11, 5, 0, 17), (11, 5, 1, 17),
   (11, 5, 2, 17), (11, 5, 3, 17), (11, 5, 4, 11), (11, 6, 0, 14), (11, 6, 1, 14), (11, 6, 2, 14),
   (11, 6, 3, 14), (11, 6, 4, 14), (11, 6, 5, 9), (11, 7, 0, 11), (11, 7, 1, 11), (11, 7, 2, 11),
   (11, 7, 3, 11), (11, 7, 4, 11), (11, 7, 5, 11), (11, 7, 6, 6), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 6), (11, 8, 7, 3),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 1), (11, 9, 7, 1)]

theorem tableRppW_11_15_8_pass :
    ∀ e ∈ tableRppW_11_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_11_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 19), (11, 4, 1, 19), (11, 4, 2, 19), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 11), (11, 6, 0, 14), (11, 6, 1, 14), (11, 6, 2, 14),
   (11, 6, 3, 14), (11, 6, 4, 14), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 6), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 1), (11, 9, 7, 1)]

theorem tableRppW_11_2_1_pass :
    ∀ e ∈ tableRppW_11_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_11_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_17_8_pass :
    ∀ e ∈ tableRppW_11_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_11_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_9_4_pass :
    ∀ e ∈ tableRppW_11_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_11_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_19_8_pass :
    ∀ e ∈ tableRppW_11_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_11_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_5_2_pass :
    ∀ e ∈ tableRppW_11_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_11_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 2),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_21_8_pass :
    ∀ e ∈ tableRppW_11_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_11_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 1),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_11_4_pass :
    ∀ e ∈ tableRppW_11_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_11_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 7), (11, 8, 1, 7),
   (11, 8, 2, 7), (11, 8, 3, 7), (11, 8, 4, 7), (11, 8, 5, 7), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 1),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_23_8_pass :
    ∀ e ∈ tableRppW_11_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_11_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 16), (11, 5, 1, 16),
   (11, 5, 2, 16), (11, 5, 3, 16), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 8), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 1),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_3_1_pass :
    ∀ e ∈ tableRppW_11_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_11_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 15), (11, 5, 1, 15),
   (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 7), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 1),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_13_4_pass :
    ∀ e ∈ tableRppW_11_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_11_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 15), (11, 5, 1, 15),
   (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 7), (11, 7, 0, 10), (11, 7, 1, 10), (11, 7, 2, 10),
   (11, 7, 3, 10), (11, 7, 4, 10), (11, 7, 5, 10), (11, 7, 6, 5), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 5), (11, 8, 7, 2),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 1),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_7_2_pass :
    ∀ e ∈ tableRppW_11_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_11_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 15), (11, 5, 1, 15),
   (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10), (11, 6, 0, 13), (11, 6, 1, 13), (11, 6, 2, 13),
   (11, 6, 3, 13), (11, 6, 4, 13), (11, 6, 5, 7), (11, 7, 0, 9), (11, 7, 1, 9), (11, 7, 2, 9),
   (11, 7, 3, 9), (11, 7, 4, 9), (11, 7, 5, 9), (11, 7, 6, 5), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 5), (11, 8, 7, 1),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 2), (11, 9, 5, 1),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_15_4_pass :
    ∀ e ∈ tableRppW_11_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_11_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 15), (11, 5, 1, 15),
   (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10), (11, 6, 0, 12), (11, 6, 1, 12), (11, 6, 2, 12),
   (11, 6, 3, 12), (11, 6, 4, 12), (11, 6, 5, 7), (11, 7, 0, 9), (11, 7, 1, 9), (11, 7, 2, 9),
   (11, 7, 3, 9), (11, 7, 4, 9), (11, 7, 5, 9), (11, 7, 6, 4), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 5), (11, 8, 7, 1),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 1), (11, 9, 5, 1),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_4_1_pass :
    ∀ e ∈ tableRppW_11_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 9/2`, `M = 64`. -/
def tableRppW_11_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 15), (11, 5, 1, 15),
   (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10), (11, 6, 0, 12), (11, 6, 1, 12), (11, 6, 2, 12),
   (11, 6, 3, 12), (11, 6, 4, 12), (11, 6, 5, 7), (11, 7, 0, 9), (11, 7, 1, 9), (11, 7, 2, 9),
   (11, 7, 3, 9), (11, 7, 4, 9), (11, 7, 5, 9), (11, 7, 6, 4), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 4), (11, 8, 7, 1),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 1), (11, 9, 5, 1),
   (11, 9, 6, 1), (11, 9, 7, 0)]

theorem tableRppW_11_9_2_pass :
    ∀ e ∈ tableRppW_11_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 5/1`, `M = 64`. -/
def tableRppW_11_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 15), (11, 5, 1, 15),
   (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10), (11, 6, 0, 12), (11, 6, 1, 12), (11, 6, 2, 12),
   (11, 6, 3, 12), (11, 6, 4, 12), (11, 6, 5, 7), (11, 7, 0, 9), (11, 7, 1, 9), (11, 7, 2, 9),
   (11, 7, 3, 9), (11, 7, 4, 9), (11, 7, 5, 9), (11, 7, 6, 4), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 4), (11, 8, 7, 1),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 1), (11, 9, 5, 1),
   (11, 9, 6, 0), (11, 9, 7, 0)]

theorem tableRppW_11_5_1_pass :
    ∀ e ∈ tableRppW_11_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 11`, `W_hi = 11/2`, `M = 64`. -/
def tableRppW_11_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 21), (11, 2, 1, 12), (11, 3, 0, 20), (11, 3, 1, 20), (11, 3, 2, 13),
   (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 12), (11, 5, 0, 15), (11, 5, 1, 15),
   (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10), (11, 6, 0, 12), (11, 6, 1, 12), (11, 6, 2, 12),
   (11, 6, 3, 12), (11, 6, 4, 12), (11, 6, 5, 7), (11, 7, 0, 9), (11, 7, 1, 9), (11, 7, 2, 9),
   (11, 7, 3, 9), (11, 7, 4, 9), (11, 7, 5, 9), (11, 7, 6, 4), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 4), (11, 8, 7, 1),
   (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 1), (11, 9, 5, 1),
   (11, 9, 6, 0), (11, 9, 7, 0)]

theorem tableRppW_11_11_2_pass :
    ∀ e ∈ tableRppW_11_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_11_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 12`) -/

def certRowsW_12_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 2, 0, 24), (12, 3, 2, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_5_8_c0_pass :
    ∀ e ∈ certRowsW_12_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_12_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 22), (12, 5, 1, 22), (12, 5, 2, 22), (12, 5, 3, 22), (12, 6, 5, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_5_8_c1_pass :
    ∀ e ∈ certRowsW_12_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_12_5_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 9), (12, 9, 1, 9), (12, 9, 2, 9), (12, 9, 3, 9), (12, 9, 4, 9), (12, 9, 5, 9),
   (12, 9, 6, 9), (12, 10, 9, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_5_8_c2_pass :
    ∀ e ∈ certRowsW_12_5_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_5_8_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_12_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 19), (12, 6, 1, 19), (12, 6, 2, 19), (12, 6, 3, 19), (12, 6, 4, 19), (12, 7, 0, 16),
   (12, 7, 1, 16), (12, 7, 2, 16), (12, 7, 3, 16), (12, 7, 4, 16), (12, 7, 5, 16), (12, 7, 6, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_3_4_c0_pass :
    ∀ e ∈ certRowsW_12_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_12_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 7, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_3_4_c1_pass :
    ∀ e ∈ certRowsW_12_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_12_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 8, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_7_8_c0_pass :
    ∀ e ∈ certRowsW_12_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_12_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 24), (12, 3, 1, 24), (12, 4, 0, 23), (12, 4, 1, 23), (12, 4, 2, 23), (12, 4, 3, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_1_1_c0_pass :
    ∀ e ∈ certRowsW_12_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_12_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 4, 15), (12, 8, 0, 12), (12, 8, 1, 12), (12, 8, 2, 12), (12, 8, 3, 12), (12, 8, 4, 12),
   (12, 8, 5, 12), (12, 8, 6, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_1_1_c1_pass :
    ∀ e ∈ certRowsW_12_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_12_1_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 7, 7), (12, 9, 8, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_1_1_c2_pass :
    ∀ e ∈ certRowsW_12_1_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_1_1_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_12_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 21), (12, 5, 1, 21), (12, 5, 2, 21), (12, 5, 3, 21), (12, 6, 5, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_9_8_c0_pass :
    ∀ e ∈ certRowsW_12_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_12_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 15), (12, 7, 1, 15), (12, 7, 2, 15), (12, 7, 3, 15), (12, 7, 4, 15), (12, 7, 5, 15),
   (12, 8, 7, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_11_8_c0_pass :
    ∀ e ∈ certRowsW_12_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_12_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 8), (12, 9, 1, 8), (12, 9, 2, 8), (12, 9, 3, 8), (12, 9, 4, 8), (12, 9, 5, 8),
   (12, 9, 6, 8), (12, 10, 9, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_11_8_c1_pass :
    ∀ e ∈ certRowsW_12_11_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_12_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 18), (12, 6, 1, 18), (12, 6, 2, 18), (12, 6, 3, 18), (12, 6, 4, 18), (12, 7, 6, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_3_2_c0_pass :
    ∀ e ∈ certRowsW_12_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_12_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_13_8_c0_pass :
    ∀ e ∈ certRowsW_12_13_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_12_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 23), (12, 3, 1, 23), (12, 4, 3, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_7_4_c0_pass :
    ∀ e ∈ certRowsW_12_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_12_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 22), (12, 4, 1, 22), (12, 4, 2, 22), (12, 5, 4, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_15_8_c0_pass :
    ∀ e ∈ certRowsW_12_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_12_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 7, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_15_8_c1_pass :
    ∀ e ∈ certRowsW_12_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_12_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 20), (12, 5, 1, 20), (12, 5, 2, 20), (12, 5, 3, 20), (12, 6, 5, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_2_1_c0_pass :
    ∀ e ∈ certRowsW_12_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_12_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 11), (12, 8, 1, 11), (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11),
   (12, 8, 6, 11), (12, 9, 8, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_2_1_c1_pass :
    ∀ e ∈ certRowsW_12_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_12_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 8, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_2_1_c2_pass :
    ∀ e ∈ certRowsW_12_2_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_12_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14), (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14),
   (12, 8, 7, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_19_8_c0_pass :
    ∀ e ∈ certRowsW_12_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_12_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17), (12, 6, 3, 17), (12, 6, 4, 17), (12, 7, 6, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_5_2_c0_pass :
    ∀ e ∈ certRowsW_12_5_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_12_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_5_2_c1_pass :
    ∀ e ∈ certRowsW_12_5_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_12_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_23_8_c0_pass :
    ∀ e ∈ certRowsW_12_23_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_12_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 5, 0, 19), (12, 5, 1, 19), (12, 5, 2, 19),
   (12, 5, 3, 19), (12, 5, 4, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_13_4_c0_pass :
    ∀ e ∈ certRowsW_12_13_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_12_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 5, 11), (12, 10, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_13_4_c1_pass :
    ∀ e ∈ certRowsW_12_13_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_12_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 0, 10), (12, 8, 1, 10), (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10),
   (12, 8, 6, 10), (12, 9, 8, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_15_4_c0_pass :
    ∀ e ∈ certRowsW_12_15_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_12_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16), (12, 6, 3, 16), (12, 6, 4, 16), (12, 7, 0, 13),
   (12, 7, 1, 13), (12, 7, 2, 13), (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_4_1_c0_pass :
    ∀ e ∈ certRowsW_12_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_12_4_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 8, 7, 5), (12, 9, 7, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_4_1_c1_pass :
    ∀ e ∈ certRowsW_12_4_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_4_1_c1 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_12_4_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 7, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_4_1_c2_pass :
    ∀ e ∈ certRowsW_12_4_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_4_1_c2 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_12_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 4, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_9_2_c0_pass :
    ∀ e ∈ certRowsW_12_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_12_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 10, 8, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_5_1_c0_pass :
    ∀ e ∈ certRowsW_12_5_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_6_1_c0_pass :
    ∀ e ∈ certRowsW_12_6_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15), (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20),
   (12, 4, 3, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_6_1_c1_pass :
    ∀ e ∈ certRowsW_12_6_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 5, 0, 18), (12, 5, 1, 18), (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12), (12, 6, 0, 15),
   (12, 6, 1, 15), (12, 6, 2, 15), (12, 6, 3, 15), (12, 6, 4, 15), (12, 6, 5, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_6_1_c2_pass :
    ∀ e ∈ certRowsW_12_6_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 7, 0, 12), (12, 7, 1, 12), (12, 7, 2, 12), (12, 7, 3, 12), (12, 7, 4, 12), (12, 7, 5, 12),
   (12, 7, 6, 7), (12, 8, 0, 9), (12, 8, 1, 9), (12, 8, 2, 9), (12, 8, 3, 9), (12, 8, 4, 9),
   (12, 8, 5, 9), (12, 8, 6, 9), (12, 8, 7, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_6_1_c3_pass :
    ∀ e ∈ certRowsW_12_6_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c3 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_12_6_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 4), (12, 9, 8, 1), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 1), (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_12_6_1_c4_pass :
    ∀ e ∈ certRowsW_12_6_1_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_12_6_1_c4 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certTableW_12 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_12_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_12_5_8_c1),
  ((5 : ℚ) / 8, certRowsW_12_5_8_c2),
  ((3 : ℚ) / 4, certRowsW_12_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_12_3_4_c1),
  ((7 : ℚ) / 8, certRowsW_12_7_8_c0),
  ((1 : ℚ), certRowsW_12_1_1_c0),
  ((1 : ℚ), certRowsW_12_1_1_c1),
  ((1 : ℚ), certRowsW_12_1_1_c2),
  ((9 : ℚ) / 8, certRowsW_12_9_8_c0),
  ((11 : ℚ) / 8, certRowsW_12_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_12_11_8_c1),
  ((3 : ℚ) / 2, certRowsW_12_3_2_c0),
  ((13 : ℚ) / 8, certRowsW_12_13_8_c0),
  ((7 : ℚ) / 4, certRowsW_12_7_4_c0),
  ((15 : ℚ) / 8, certRowsW_12_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_12_15_8_c1),
  ((2 : ℚ), certRowsW_12_2_1_c0),
  ((2 : ℚ), certRowsW_12_2_1_c1),
  ((2 : ℚ), certRowsW_12_2_1_c2),
  ((19 : ℚ) / 8, certRowsW_12_19_8_c0),
  ((5 : ℚ) / 2, certRowsW_12_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_12_5_2_c1),
  ((23 : ℚ) / 8, certRowsW_12_23_8_c0),
  ((13 : ℚ) / 4, certRowsW_12_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_12_13_4_c1),
  ((15 : ℚ) / 4, certRowsW_12_15_4_c0),
  ((4 : ℚ), certRowsW_12_4_1_c0),
  ((4 : ℚ), certRowsW_12_4_1_c1),
  ((4 : ℚ), certRowsW_12_4_1_c2),
  ((9 : ℚ) / 2, certRowsW_12_9_2_c0),
  ((5 : ℚ), certRowsW_12_5_1_c0),
  ((6 : ℚ), certRowsW_12_6_1_c0),
  ((6 : ℚ), certRowsW_12_6_1_c1),
  ((6 : ℚ), certRowsW_12_6_1_c2),
  ((6 : ℚ), certRowsW_12_6_1_c3),
  ((6 : ℚ), certRowsW_12_6_1_c4)
]

theorem certTableW_12_pass :
    ∀ p ∈ certTableW_12, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_12_5_8_c0_pass e he
  · exact certRowsW_12_5_8_c1_pass e he
  · exact certRowsW_12_5_8_c2_pass e he
  · exact certRowsW_12_3_4_c0_pass e he
  · exact certRowsW_12_3_4_c1_pass e he
  · exact certRowsW_12_7_8_c0_pass e he
  · exact certRowsW_12_1_1_c0_pass e he
  · exact certRowsW_12_1_1_c1_pass e he
  · exact certRowsW_12_1_1_c2_pass e he
  · exact certRowsW_12_9_8_c0_pass e he
  · exact certRowsW_12_11_8_c0_pass e he
  · exact certRowsW_12_11_8_c1_pass e he
  · exact certRowsW_12_3_2_c0_pass e he
  · exact certRowsW_12_13_8_c0_pass e he
  · exact certRowsW_12_7_4_c0_pass e he
  · exact certRowsW_12_15_8_c0_pass e he
  · exact certRowsW_12_15_8_c1_pass e he
  · exact certRowsW_12_2_1_c0_pass e he
  · exact certRowsW_12_2_1_c1_pass e he
  · exact certRowsW_12_2_1_c2_pass e he
  · exact certRowsW_12_19_8_c0_pass e he
  · exact certRowsW_12_5_2_c0_pass e he
  · exact certRowsW_12_5_2_c1_pass e he
  · exact certRowsW_12_23_8_c0_pass e he
  · exact certRowsW_12_13_4_c0_pass e he
  · exact certRowsW_12_13_4_c1_pass e he
  · exact certRowsW_12_15_4_c0_pass e he
  · exact certRowsW_12_4_1_c0_pass e he
  · exact certRowsW_12_4_1_c1_pass e he
  · exact certRowsW_12_4_1_c2_pass e he
  · exact certRowsW_12_9_2_c0_pass e he
  · exact certRowsW_12_5_1_c0_pass e he
  · exact certRowsW_12_6_1_c0_pass e he
  · exact certRowsW_12_6_1_c1_pass e he
  · exact certRowsW_12_6_1_c2_pass e he
  · exact certRowsW_12_6_1_c3_pass e he
  · exact certRowsW_12_6_1_c4_pass e he

/-! ## Per-Slice Tables (`n = 12`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_12_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 24), (12, 2, 1, 13), (12, 3, 0, 24), (12, 3, 1, 24), (12, 3, 2, 16),
   (12, 4, 0, 23), (12, 4, 1, 23), (12, 4, 2, 23), (12, 4, 3, 16), (12, 5, 0, 22), (12, 5, 1, 22),
   (12, 5, 2, 22), (12, 5, 3, 22), (12, 5, 4, 15), (12, 6, 0, 19), (12, 6, 1, 19), (12, 6, 2, 19),
   (12, 6, 3, 19), (12, 6, 4, 19), (12, 6, 5, 14), (12, 7, 0, 16), (12, 7, 1, 16), (12, 7, 2, 16),
   (12, 7, 3, 16), (12, 7, 4, 16), (12, 7, 5, 16), (12, 7, 6, 11), (12, 8, 0, 12), (12, 8, 1, 12),
   (12, 8, 2, 12), (12, 8, 3, 12), (12, 8, 4, 12), (12, 8, 5, 12), (12, 8, 6, 12), (12, 8, 7, 8),
   (12, 9, 0, 9), (12, 9, 1, 9), (12, 9, 2, 9), (12, 9, 3, 9), (12, 9, 4, 9), (12, 9, 5, 9),
   (12, 9, 6, 9), (12, 9, 7, 7), (12, 9, 8, 4), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 2),
   (12, 10, 9, 1)]

theorem tableRppW_12_5_8_pass :
    ∀ e ∈ tableRppW_12_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_12_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 24), (12, 3, 1, 24), (12, 3, 2, 15),
   (12, 4, 0, 23), (12, 4, 1, 23), (12, 4, 2, 23), (12, 4, 3, 16), (12, 5, 0, 21), (12, 5, 1, 21),
   (12, 5, 2, 21), (12, 5, 3, 21), (12, 5, 4, 15), (12, 6, 0, 19), (12, 6, 1, 19), (12, 6, 2, 19),
   (12, 6, 3, 19), (12, 6, 4, 19), (12, 6, 5, 13), (12, 7, 0, 16), (12, 7, 1, 16), (12, 7, 2, 16),
   (12, 7, 3, 16), (12, 7, 4, 16), (12, 7, 5, 16), (12, 7, 6, 11), (12, 8, 0, 12), (12, 8, 1, 12),
   (12, 8, 2, 12), (12, 8, 3, 12), (12, 8, 4, 12), (12, 8, 5, 12), (12, 8, 6, 12), (12, 8, 7, 8),
   (12, 9, 0, 8), (12, 9, 1, 8), (12, 9, 2, 8), (12, 9, 3, 8), (12, 9, 4, 8), (12, 9, 5, 8),
   (12, 9, 6, 8), (12, 9, 7, 7), (12, 9, 8, 4), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 2),
   (12, 10, 9, 0)]

theorem tableRppW_12_3_4_pass :
    ∀ e ∈ tableRppW_12_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_12_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 24), (12, 3, 1, 24), (12, 3, 2, 15),
   (12, 4, 0, 23), (12, 4, 1, 23), (12, 4, 2, 23), (12, 4, 3, 16), (12, 5, 0, 21), (12, 5, 1, 21),
   (12, 5, 2, 21), (12, 5, 3, 21), (12, 5, 4, 15), (12, 6, 0, 18), (12, 6, 1, 18), (12, 6, 2, 18),
   (12, 6, 3, 18), (12, 6, 4, 18), (12, 6, 5, 13), (12, 7, 0, 15), (12, 7, 1, 15), (12, 7, 2, 15),
   (12, 7, 3, 15), (12, 7, 4, 15), (12, 7, 5, 15), (12, 7, 6, 10), (12, 8, 0, 12), (12, 8, 1, 12),
   (12, 8, 2, 12), (12, 8, 3, 12), (12, 8, 4, 12), (12, 8, 5, 12), (12, 8, 6, 12), (12, 8, 7, 7),
   (12, 9, 0, 8), (12, 9, 1, 8), (12, 9, 2, 8), (12, 9, 3, 8), (12, 9, 4, 8), (12, 9, 5, 8),
   (12, 9, 6, 8), (12, 9, 7, 7), (12, 9, 8, 4), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 2),
   (12, 10, 9, 0)]

theorem tableRppW_12_7_8_pass :
    ∀ e ∈ tableRppW_12_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_12_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 24), (12, 3, 1, 24), (12, 3, 2, 15),
   (12, 4, 0, 23), (12, 4, 1, 23), (12, 4, 2, 23), (12, 4, 3, 16), (12, 5, 0, 21), (12, 5, 1, 21),
   (12, 5, 2, 21), (12, 5, 3, 21), (12, 5, 4, 15), (12, 6, 0, 18), (12, 6, 1, 18), (12, 6, 2, 18),
   (12, 6, 3, 18), (12, 6, 4, 18), (12, 6, 5, 13), (12, 7, 0, 15), (12, 7, 1, 15), (12, 7, 2, 15),
   (12, 7, 3, 15), (12, 7, 4, 15), (12, 7, 5, 15), (12, 7, 6, 10), (12, 8, 0, 12), (12, 8, 1, 12),
   (12, 8, 2, 12), (12, 8, 3, 12), (12, 8, 4, 12), (12, 8, 5, 12), (12, 8, 6, 12), (12, 8, 7, 7),
   (12, 9, 0, 8), (12, 9, 1, 8), (12, 9, 2, 8), (12, 9, 3, 8), (12, 9, 4, 8), (12, 9, 5, 8),
   (12, 9, 6, 8), (12, 9, 7, 7), (12, 9, 8, 4), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 1),
   (12, 10, 9, 0)]

theorem tableRppW_12_1_1_pass :
    ∀ e ∈ tableRppW_12_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_12_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 23), (12, 3, 1, 23), (12, 3, 2, 15),
   (12, 4, 0, 22), (12, 4, 1, 22), (12, 4, 2, 22), (12, 4, 3, 15), (12, 5, 0, 21), (12, 5, 1, 21),
   (12, 5, 2, 21), (12, 5, 3, 21), (12, 5, 4, 14), (12, 6, 0, 18), (12, 6, 1, 18), (12, 6, 2, 18),
   (12, 6, 3, 18), (12, 6, 4, 18), (12, 6, 5, 13), (12, 7, 0, 15), (12, 7, 1, 15), (12, 7, 2, 15),
   (12, 7, 3, 15), (12, 7, 4, 15), (12, 7, 5, 15), (12, 7, 6, 10), (12, 8, 0, 11), (12, 8, 1, 11),
   (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11), (12, 8, 6, 11), (12, 8, 7, 7),
   (12, 9, 0, 8), (12, 9, 1, 8), (12, 9, 2, 8), (12, 9, 3, 8), (12, 9, 4, 8), (12, 9, 5, 8),
   (12, 9, 6, 8), (12, 9, 7, 6), (12, 9, 8, 3), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 1),
   (12, 10, 9, 0)]

theorem tableRppW_12_9_8_pass :
    ∀ e ∈ tableRppW_12_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_12_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 23), (12, 3, 1, 23), (12, 3, 2, 15),
   (12, 4, 0, 22), (12, 4, 1, 22), (12, 4, 2, 22), (12, 4, 3, 15), (12, 5, 0, 20), (12, 5, 1, 20),
   (12, 5, 2, 20), (12, 5, 3, 20), (12, 5, 4, 14), (12, 6, 0, 18), (12, 6, 1, 18), (12, 6, 2, 18),
   (12, 6, 3, 18), (12, 6, 4, 18), (12, 6, 5, 12), (12, 7, 0, 15), (12, 7, 1, 15), (12, 7, 2, 15),
   (12, 7, 3, 15), (12, 7, 4, 15), (12, 7, 5, 15), (12, 7, 6, 10), (12, 8, 0, 11), (12, 8, 1, 11),
   (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11), (12, 8, 6, 11), (12, 8, 7, 7),
   (12, 9, 0, 8), (12, 9, 1, 8), (12, 9, 2, 8), (12, 9, 3, 8), (12, 9, 4, 8), (12, 9, 5, 8),
   (12, 9, 6, 8), (12, 9, 7, 6), (12, 9, 8, 3), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 1),
   (12, 10, 9, 0)]

theorem tableRppW_12_5_4_pass :
    ∀ e ∈ tableRppW_12_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_12_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 23), (12, 3, 1, 23), (12, 3, 2, 15),
   (12, 4, 0, 22), (12, 4, 1, 22), (12, 4, 2, 22), (12, 4, 3, 15), (12, 5, 0, 20), (12, 5, 1, 20),
   (12, 5, 2, 20), (12, 5, 3, 20), (12, 5, 4, 14), (12, 6, 0, 18), (12, 6, 1, 18), (12, 6, 2, 18),
   (12, 6, 3, 18), (12, 6, 4, 18), (12, 6, 5, 12), (12, 7, 0, 15), (12, 7, 1, 15), (12, 7, 2, 15),
   (12, 7, 3, 15), (12, 7, 4, 15), (12, 7, 5, 15), (12, 7, 6, 10), (12, 8, 0, 11), (12, 8, 1, 11),
   (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11), (12, 8, 6, 11), (12, 8, 7, 7),
   (12, 9, 0, 8), (12, 9, 1, 8), (12, 9, 2, 8), (12, 9, 3, 8), (12, 9, 4, 8), (12, 9, 5, 8),
   (12, 9, 6, 8), (12, 9, 7, 6), (12, 9, 8, 3), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 1),
   (12, 10, 9, 0)]

theorem tableRppW_12_11_8_pass :
    ∀ e ∈ tableRppW_12_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_12_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 23), (12, 3, 1, 23), (12, 3, 2, 15),
   (12, 4, 0, 22), (12, 4, 1, 22), (12, 4, 2, 22), (12, 4, 3, 15), (12, 5, 0, 20), (12, 5, 1, 20),
   (12, 5, 2, 20), (12, 5, 3, 20), (12, 5, 4, 14), (12, 6, 0, 18), (12, 6, 1, 18), (12, 6, 2, 18),
   (12, 6, 3, 18), (12, 6, 4, 18), (12, 6, 5, 12), (12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14),
   (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14), (12, 7, 6, 10), (12, 8, 0, 11), (12, 8, 1, 11),
   (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11), (12, 8, 6, 11), (12, 8, 7, 6),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 6), (12, 9, 8, 3), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 1)]

theorem tableRppW_12_3_2_pass :
    ∀ e ∈ tableRppW_12_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_12_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 23), (12, 3, 1, 23), (12, 3, 2, 15),
   (12, 4, 0, 22), (12, 4, 1, 22), (12, 4, 2, 22), (12, 4, 3, 15), (12, 5, 0, 20), (12, 5, 1, 20),
   (12, 5, 2, 20), (12, 5, 3, 20), (12, 5, 4, 14), (12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17),
   (12, 6, 3, 17), (12, 6, 4, 17), (12, 6, 5, 12), (12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14),
   (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14), (12, 7, 6, 9), (12, 8, 0, 11), (12, 8, 1, 11),
   (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11), (12, 8, 6, 11), (12, 8, 7, 6),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 6), (12, 9, 8, 3), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 2), (12, 10, 8, 1)]

theorem tableRppW_12_13_8_pass :
    ∀ e ∈ tableRppW_12_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_12_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 23), (12, 3, 1, 23), (12, 3, 2, 15),
   (12, 4, 0, 22), (12, 4, 1, 22), (12, 4, 2, 22), (12, 4, 3, 15), (12, 5, 0, 20), (12, 5, 1, 20),
   (12, 5, 2, 20), (12, 5, 3, 20), (12, 5, 4, 14), (12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17),
   (12, 6, 3, 17), (12, 6, 4, 17), (12, 6, 5, 12), (12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14),
   (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14), (12, 7, 6, 9), (12, 8, 0, 11), (12, 8, 1, 11),
   (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11), (12, 8, 6, 11), (12, 8, 7, 6),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 6), (12, 9, 8, 3), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 1), (12, 10, 8, 1)]

theorem tableRppW_12_7_4_pass :
    ∀ e ∈ tableRppW_12_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_12_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 22), (12, 4, 1, 22), (12, 4, 2, 22), (12, 4, 3, 14), (12, 5, 0, 20), (12, 5, 1, 20),
   (12, 5, 2, 20), (12, 5, 3, 20), (12, 5, 4, 14), (12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17),
   (12, 6, 3, 17), (12, 6, 4, 17), (12, 6, 5, 12), (12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14),
   (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14), (12, 7, 6, 9), (12, 8, 0, 11), (12, 8, 1, 11),
   (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11), (12, 8, 6, 11), (12, 8, 7, 6),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 6), (12, 9, 8, 3), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 1), (12, 10, 8, 1)]

theorem tableRppW_12_15_8_pass :
    ∀ e ∈ tableRppW_12_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_12_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 20), (12, 5, 1, 20),
   (12, 5, 2, 20), (12, 5, 3, 20), (12, 5, 4, 13), (12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17),
   (12, 6, 3, 17), (12, 6, 4, 17), (12, 6, 5, 12), (12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14),
   (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14), (12, 7, 6, 9), (12, 8, 0, 11), (12, 8, 1, 11),
   (12, 8, 2, 11), (12, 8, 3, 11), (12, 8, 4, 11), (12, 8, 5, 11), (12, 8, 6, 11), (12, 8, 7, 6),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 5), (12, 9, 8, 3), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 1), (12, 10, 8, 1)]

theorem tableRppW_12_2_1_pass :
    ∀ e ∈ tableRppW_12_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_12_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17),
   (12, 6, 3, 17), (12, 6, 4, 17), (12, 6, 5, 11), (12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14),
   (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14), (12, 7, 6, 9), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 6),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_17_8_pass :
    ∀ e ∈ tableRppW_12_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_12_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17),
   (12, 6, 3, 17), (12, 6, 4, 17), (12, 6, 5, 11), (12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14),
   (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14), (12, 7, 6, 9), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 6),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_9_4_pass :
    ∀ e ∈ tableRppW_12_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_12_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17),
   (12, 6, 3, 17), (12, 6, 4, 17), (12, 6, 5, 11), (12, 7, 0, 14), (12, 7, 1, 14), (12, 7, 2, 14),
   (12, 7, 3, 14), (12, 7, 4, 14), (12, 7, 5, 14), (12, 7, 6, 9), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 6),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_19_8_pass :
    ∀ e ∈ tableRppW_12_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_12_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 17), (12, 6, 1, 17), (12, 6, 2, 17),
   (12, 6, 3, 17), (12, 6, 4, 17), (12, 6, 5, 11), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 9), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 5),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 2), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_5_2_pass :
    ∀ e ∈ tableRppW_12_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_12_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16),
   (12, 6, 3, 16), (12, 6, 4, 16), (12, 6, 5, 11), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 5),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 1), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_21_8_pass :
    ∀ e ∈ tableRppW_12_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_12_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16),
   (12, 6, 3, 16), (12, 6, 4, 16), (12, 6, 5, 11), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 5),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 1), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_11_4_pass :
    ∀ e ∈ tableRppW_12_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_12_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16),
   (12, 6, 3, 16), (12, 6, 4, 16), (12, 6, 5, 11), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 5),
   (12, 9, 0, 7), (12, 9, 1, 7), (12, 9, 2, 7), (12, 9, 3, 7), (12, 9, 4, 7), (12, 9, 5, 7),
   (12, 9, 6, 7), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 1), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_23_8_pass :
    ∀ e ∈ tableRppW_12_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_12_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16),
   (12, 6, 3, 16), (12, 6, 4, 16), (12, 6, 5, 11), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 5),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 1), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_3_1_pass :
    ∀ e ∈ tableRppW_12_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_12_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 21), (12, 4, 1, 21), (12, 4, 2, 21), (12, 4, 3, 14), (12, 5, 0, 19), (12, 5, 1, 19),
   (12, 5, 2, 19), (12, 5, 3, 19), (12, 5, 4, 13), (12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16),
   (12, 6, 3, 16), (12, 6, 4, 16), (12, 6, 5, 11), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 5),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 2), (12, 10, 6, 1), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_13_4_pass :
    ∀ e ∈ tableRppW_12_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_12_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20), (12, 4, 3, 14), (12, 5, 0, 18), (12, 5, 1, 18),
   (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12), (12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16),
   (12, 6, 3, 16), (12, 6, 4, 16), (12, 6, 5, 10), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 5),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_7_2_pass :
    ∀ e ∈ tableRppW_12_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_12_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20), (12, 4, 3, 14), (12, 5, 0, 18), (12, 5, 1, 18),
   (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12), (12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16),
   (12, 6, 3, 16), (12, 6, 4, 16), (12, 6, 5, 10), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8), (12, 8, 0, 10), (12, 8, 1, 10),
   (12, 8, 2, 10), (12, 8, 3, 10), (12, 8, 4, 10), (12, 8, 5, 10), (12, 8, 6, 10), (12, 8, 7, 5),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 5), (12, 9, 8, 2), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_15_4_pass :
    ∀ e ∈ tableRppW_12_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_12_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20), (12, 4, 3, 14), (12, 5, 0, 18), (12, 5, 1, 18),
   (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12), (12, 6, 0, 16), (12, 6, 1, 16), (12, 6, 2, 16),
   (12, 6, 3, 16), (12, 6, 4, 16), (12, 6, 5, 10), (12, 7, 0, 13), (12, 7, 1, 13), (12, 7, 2, 13),
   (12, 7, 3, 13), (12, 7, 4, 13), (12, 7, 5, 13), (12, 7, 6, 8), (12, 8, 0, 9), (12, 8, 1, 9),
   (12, 8, 2, 9), (12, 8, 3, 9), (12, 8, 4, 9), (12, 8, 5, 9), (12, 8, 6, 9), (12, 8, 7, 5),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 5), (12, 9, 8, 1), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 1), (12, 10, 8, 0)]

theorem tableRppW_12_4_1_pass :
    ∀ e ∈ tableRppW_12_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 9/2`, `M = 64`. -/
def tableRppW_12_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20), (12, 4, 3, 14), (12, 5, 0, 18), (12, 5, 1, 18),
   (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12), (12, 6, 0, 15), (12, 6, 1, 15), (12, 6, 2, 15),
   (12, 6, 3, 15), (12, 6, 4, 15), (12, 6, 5, 10), (12, 7, 0, 12), (12, 7, 1, 12), (12, 7, 2, 12),
   (12, 7, 3, 12), (12, 7, 4, 12), (12, 7, 5, 12), (12, 7, 6, 7), (12, 8, 0, 9), (12, 8, 1, 9),
   (12, 8, 2, 9), (12, 8, 3, 9), (12, 8, 4, 9), (12, 8, 5, 9), (12, 8, 6, 9), (12, 8, 7, 4),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 4), (12, 9, 8, 1), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 2), (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 0), (12, 10, 8, 0)]

theorem tableRppW_12_9_2_pass :
    ∀ e ∈ tableRppW_12_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 5/1`, `M = 64`. -/
def tableRppW_12_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20), (12, 4, 3, 14), (12, 5, 0, 18), (12, 5, 1, 18),
   (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12), (12, 6, 0, 15), (12, 6, 1, 15), (12, 6, 2, 15),
   (12, 6, 3, 15), (12, 6, 4, 15), (12, 6, 5, 10), (12, 7, 0, 12), (12, 7, 1, 12), (12, 7, 2, 12),
   (12, 7, 3, 12), (12, 7, 4, 12), (12, 7, 5, 12), (12, 7, 6, 7), (12, 8, 0, 9), (12, 8, 1, 9),
   (12, 8, 2, 9), (12, 8, 3, 9), (12, 8, 4, 9), (12, 8, 5, 9), (12, 8, 6, 9), (12, 8, 7, 4),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 4), (12, 9, 8, 1), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 1), (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 0), (12, 10, 8, 0)]

theorem tableRppW_12_5_1_pass :
    ∀ e ∈ tableRppW_12_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 11/2`, `M = 64`. -/
def tableRppW_12_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20), (12, 4, 3, 14), (12, 5, 0, 18), (12, 5, 1, 18),
   (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12), (12, 6, 0, 15), (12, 6, 1, 15), (12, 6, 2, 15),
   (12, 6, 3, 15), (12, 6, 4, 15), (12, 6, 5, 10), (12, 7, 0, 12), (12, 7, 1, 12), (12, 7, 2, 12),
   (12, 7, 3, 12), (12, 7, 4, 12), (12, 7, 5, 12), (12, 7, 6, 7), (12, 8, 0, 9), (12, 8, 1, 9),
   (12, 8, 2, 9), (12, 8, 3, 9), (12, 8, 4, 9), (12, 8, 5, 9), (12, 8, 6, 9), (12, 8, 7, 4),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 4), (12, 9, 8, 1), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 1), (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 0)]

theorem tableRppW_12_11_2_pass :
    ∀ e ∈ tableRppW_12_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 12`, `W_hi = 6/1`, `M = 64`. -/
def tableRppW_12_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 23), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22), (12, 3, 2, 15),
   (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20), (12, 4, 3, 14), (12, 5, 0, 18), (12, 5, 1, 18),
   (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12), (12, 6, 0, 15), (12, 6, 1, 15), (12, 6, 2, 15),
   (12, 6, 3, 15), (12, 6, 4, 15), (12, 6, 5, 10), (12, 7, 0, 12), (12, 7, 1, 12), (12, 7, 2, 12),
   (12, 7, 3, 12), (12, 7, 4, 12), (12, 7, 5, 12), (12, 7, 6, 7), (12, 8, 0, 9), (12, 8, 1, 9),
   (12, 8, 2, 9), (12, 8, 3, 9), (12, 8, 4, 9), (12, 8, 5, 9), (12, 8, 6, 9), (12, 8, 7, 4),
   (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6), (12, 9, 4, 6), (12, 9, 5, 6),
   (12, 9, 6, 6), (12, 9, 7, 4), (12, 9, 8, 1), (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2),
   (12, 10, 3, 2), (12, 10, 4, 1), (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 0)]

theorem tableRppW_12_6_1_pass :
    ∀ e ∈ tableRppW_12_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_12_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 13`) -/

def certRowsW_13_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 2, 0, 26), (13, 3, 0, 27), (13, 3, 1, 27), (13, 3, 2, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_5_8_c0_pass :
    ∀ e ∈ certRowsW_13_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_13_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 3, 19), (13, 5, 0, 25), (13, 5, 1, 25), (13, 5, 2, 25), (13, 5, 3, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_5_8_c1_pass :
    ∀ e ∈ certRowsW_13_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_13_5_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 5, 17), (13, 7, 0, 20), (13, 7, 1, 20), (13, 7, 2, 20), (13, 7, 3, 20), (13, 7, 4, 20),
   (13, 7, 5, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_5_8_c2_pass :
    ∀ e ∈ certRowsW_13_5_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_5_8_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_13_5_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 7, 12), (13, 9, 0, 13), (13, 9, 1, 13), (13, 9, 2, 13), (13, 9, 3, 13), (13, 9, 4, 13),
   (13, 9, 5, 13), (13, 9, 6, 13), (13, 9, 7, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_5_8_c3_pass :
    ∀ e ∈ certRowsW_13_5_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_5_8_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_13_5_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 9), (13, 10, 1, 9), (13, 10, 2, 9), (13, 10, 3, 9), (13, 10, 4, 9), (13, 10, 5, 9),
   (13, 10, 6, 9), (13, 10, 7, 9), (13, 10, 9, 5), (13, 11, 10, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_5_8_c4_pass :
    ∀ e ∈ certRowsW_13_5_8_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_5_8_c4 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_13_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 26), (13, 4, 1, 26), (13, 4, 2, 26), (13, 5, 4, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_7_8_c0_pass :
    ∀ e ∈ certRowsW_13_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_13_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 16), (13, 8, 1, 16), (13, 8, 2, 16), (13, 8, 3, 16), (13, 8, 4, 16), (13, 8, 5, 16),
   (13, 8, 6, 16), (13, 9, 8, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_7_8_c1_pass :
    ∀ e ∈ certRowsW_13_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_13_7_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 9, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_7_8_c2_pass :
    ∀ e ∈ certRowsW_13_7_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_8_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_13_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 22), (13, 6, 1, 22), (13, 6, 2, 22), (13, 6, 3, 22), (13, 6, 4, 22), (13, 7, 6, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_1_1_c0_pass :
    ∀ e ∈ certRowsW_13_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_13_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 8, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_1_1_c1_pass :
    ∀ e ∈ certRowsW_13_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_13_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 19), (13, 7, 1, 19), (13, 7, 2, 19), (13, 7, 3, 19), (13, 7, 4, 19), (13, 7, 5, 19),
   (13, 8, 7, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_9_8_c0_pass :
    ∀ e ∈ certRowsW_13_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_13_9_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 12), (13, 9, 1, 12), (13, 9, 2, 12), (13, 9, 3, 12), (13, 9, 4, 12), (13, 9, 5, 12),
   (13, 9, 6, 12), (13, 9, 7, 12), (13, 10, 9, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_9_8_c1_pass :
    ∀ e ∈ certRowsW_13_9_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_8_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_13_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 26), (13, 3, 1, 26), (13, 4, 3, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_5_4_c0_pass :
    ∀ e ∈ certRowsW_13_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_13_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 24), (13, 5, 1, 24), (13, 5, 2, 24), (13, 5, 3, 24), (13, 6, 5, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_5_4_c1_pass :
    ∀ e ∈ certRowsW_13_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_13_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 8), (13, 10, 1, 8), (13, 10, 2, 8), (13, 10, 3, 8), (13, 10, 4, 8), (13, 10, 5, 8),
   (13, 10, 6, 8), (13, 10, 7, 8), (13, 11, 10, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_11_8_c0_pass :
    ∀ e ∈ certRowsW_13_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_13_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 2, 0, 25), (13, 3, 2, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_3_2_c0_pass :
    ∀ e ∈ certRowsW_13_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 25), (13, 4, 1, 25), (13, 4, 2, 25), (13, 5, 4, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_8_c0_pass :
    ∀ e ∈ certRowsW_13_13_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 15), (13, 8, 1, 15), (13, 8, 2, 15), (13, 8, 3, 15), (13, 8, 4, 15), (13, 8, 5, 15),
   (13, 8, 6, 15), (13, 9, 8, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_8_c1_pass :
    ∀ e ∈ certRowsW_13_13_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 8, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_8_c2_pass :
    ∀ e ∈ certRowsW_13_13_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_13_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 21), (13, 6, 1, 21), (13, 6, 2, 21), (13, 6, 3, 21), (13, 6, 4, 21), (13, 7, 6, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_7_4_c0_pass :
    ∀ e ∈ certRowsW_13_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 18), (13, 7, 1, 18), (13, 7, 2, 18), (13, 7, 3, 18), (13, 7, 4, 18), (13, 7, 5, 18),
   (13, 8, 7, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_15_8_c0_pass :
    ∀ e ∈ certRowsW_13_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 9, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_15_8_c1_pass :
    ∀ e ∈ certRowsW_13_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_13_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 23), (13, 5, 1, 23), (13, 5, 2, 23), (13, 5, 3, 23), (13, 6, 5, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_2_1_c0_pass :
    ∀ e ∈ certRowsW_13_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_13_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 11), (13, 9, 1, 11), (13, 9, 2, 11), (13, 9, 3, 11), (13, 9, 4, 11), (13, 9, 5, 11),
   (13, 9, 6, 11), (13, 9, 7, 11), (13, 10, 8, 6), (13, 10, 9, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_2_1_c1_pass :
    ∀ e ∈ certRowsW_13_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_13_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 25), (13, 3, 1, 25), (13, 4, 3, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_17_8_c0_pass :
    ∀ e ∈ certRowsW_13_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_13_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_19_8_c0_pass :
    ∀ e ∈ certRowsW_13_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_13_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 5, 4, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_21_8_c0_pass :
    ∀ e ∈ certRowsW_13_21_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_13_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20), (13, 6, 3, 20), (13, 6, 4, 20), (13, 7, 6, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_11_4_c0_pass :
    ∀ e ∈ certRowsW_13_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_13_11_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 14), (13, 8, 1, 14), (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14),
   (13, 8, 6, 14), (13, 9, 8, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_11_4_c1_pass :
    ∀ e ∈ certRowsW_13_11_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_4_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_13_11_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7), (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7),
   (13, 10, 6, 7), (13, 10, 7, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_11_4_c2_pass :
    ∀ e ∈ certRowsW_13_11_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_11_4_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_13_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17), (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17),
   (13, 8, 7, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_3_1_c0_pass :
    ∀ e ∈ certRowsW_13_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_13_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_3_1_c1_pass :
    ∀ e ∈ certRowsW_13_3_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_13_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 22), (13, 5, 1, 22), (13, 5, 2, 22), (13, 5, 3, 22), (13, 6, 5, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_4_c0_pass :
    ∀ e ∈ certRowsW_13_13_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 10, 9, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_15_4_c0_pass :
    ∀ e ∈ certRowsW_13_15_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_15_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 8, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_15_4_c1_pass :
    ∀ e ∈ certRowsW_13_15_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_15_4_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_13_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 8, 5), (13, 11, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_4_1_c0_pass :
    ∀ e ∈ certRowsW_13_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_13_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 8, 0, 13), (13, 8, 1, 13), (13, 8, 2, 13), (13, 8, 3, 13), (13, 8, 4, 13), (13, 8, 5, 13),
   (13, 8, 6, 13), (13, 9, 8, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_9_2_c0_pass :
    ∀ e ∈ certRowsW_13_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_13_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 9, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_9_2_c1_pass :
    ∀ e ∈ certRowsW_13_9_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_2_c0_pass :
    ∀ e ∈ certRowsW_13_13_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 13 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16), (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23),
   (13, 4, 3, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_2_c1_pass :
    ∀ e ∈ certRowsW_13_13_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 13 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 5, 0, 21), (13, 5, 1, 21), (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19),
   (13, 6, 1, 19), (13, 6, 2, 19), (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_2_c2_pass :
    ∀ e ∈ certRowsW_13_13_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 13 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16), (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16),
   (13, 7, 6, 11), (13, 8, 0, 12), (13, 8, 1, 12), (13, 8, 2, 12), (13, 8, 3, 12), (13, 8, 4, 12),
   (13, 8, 5, 12), (13, 8, 6, 12), (13, 8, 7, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_2_c3_pass :
    ∀ e ∈ certRowsW_13_13_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 13 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 9, 0, 9), (13, 9, 1, 9), (13, 9, 2, 9), (13, 9, 3, 9), (13, 9, 4, 9), (13, 9, 5, 9),
   (13, 9, 6, 9), (13, 9, 7, 9), (13, 9, 8, 4), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 4),
   (13, 10, 9, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_2_c4_pass :
    ∀ e ∈ certRowsW_13_13_2_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 13 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certRowsW_13_13_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2), (13, 11, 5, 1),
   (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_13_13_2_c5_pass :
    ∀ e ∈ certRowsW_13_13_2_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 13 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_13_13_2_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((13 : ℚ) / 2) by norm_num] at h

def certTableW_13 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_13_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_13_5_8_c1),
  ((5 : ℚ) / 8, certRowsW_13_5_8_c2),
  ((5 : ℚ) / 8, certRowsW_13_5_8_c3),
  ((5 : ℚ) / 8, certRowsW_13_5_8_c4),
  ((7 : ℚ) / 8, certRowsW_13_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_13_7_8_c1),
  ((7 : ℚ) / 8, certRowsW_13_7_8_c2),
  ((1 : ℚ), certRowsW_13_1_1_c0),
  ((1 : ℚ), certRowsW_13_1_1_c1),
  ((9 : ℚ) / 8, certRowsW_13_9_8_c0),
  ((9 : ℚ) / 8, certRowsW_13_9_8_c1),
  ((5 : ℚ) / 4, certRowsW_13_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_13_5_4_c1),
  ((11 : ℚ) / 8, certRowsW_13_11_8_c0),
  ((3 : ℚ) / 2, certRowsW_13_3_2_c0),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_13_13_8_c2),
  ((7 : ℚ) / 4, certRowsW_13_7_4_c0),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_13_15_8_c1),
  ((2 : ℚ), certRowsW_13_2_1_c0),
  ((2 : ℚ), certRowsW_13_2_1_c1),
  ((17 : ℚ) / 8, certRowsW_13_17_8_c0),
  ((19 : ℚ) / 8, certRowsW_13_19_8_c0),
  ((21 : ℚ) / 8, certRowsW_13_21_8_c0),
  ((11 : ℚ) / 4, certRowsW_13_11_4_c0),
  ((11 : ℚ) / 4, certRowsW_13_11_4_c1),
  ((11 : ℚ) / 4, certRowsW_13_11_4_c2),
  ((3 : ℚ), certRowsW_13_3_1_c0),
  ((3 : ℚ), certRowsW_13_3_1_c1),
  ((13 : ℚ) / 4, certRowsW_13_13_4_c0),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c0),
  ((15 : ℚ) / 4, certRowsW_13_15_4_c1),
  ((4 : ℚ), certRowsW_13_4_1_c0),
  ((9 : ℚ) / 2, certRowsW_13_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_13_9_2_c1),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c0),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c1),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c2),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c3),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c4),
  ((13 : ℚ) / 2, certRowsW_13_13_2_c5)
]

theorem certTableW_13_pass :
    ∀ p ∈ certTableW_13, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_13_5_8_c0_pass e he
  · exact certRowsW_13_5_8_c1_pass e he
  · exact certRowsW_13_5_8_c2_pass e he
  · exact certRowsW_13_5_8_c3_pass e he
  · exact certRowsW_13_5_8_c4_pass e he
  · exact certRowsW_13_7_8_c0_pass e he
  · exact certRowsW_13_7_8_c1_pass e he
  · exact certRowsW_13_7_8_c2_pass e he
  · exact certRowsW_13_1_1_c0_pass e he
  · exact certRowsW_13_1_1_c1_pass e he
  · exact certRowsW_13_9_8_c0_pass e he
  · exact certRowsW_13_9_8_c1_pass e he
  · exact certRowsW_13_5_4_c0_pass e he
  · exact certRowsW_13_5_4_c1_pass e he
  · exact certRowsW_13_11_8_c0_pass e he
  · exact certRowsW_13_3_2_c0_pass e he
  · exact certRowsW_13_13_8_c0_pass e he
  · exact certRowsW_13_13_8_c1_pass e he
  · exact certRowsW_13_13_8_c2_pass e he
  · exact certRowsW_13_7_4_c0_pass e he
  · exact certRowsW_13_15_8_c0_pass e he
  · exact certRowsW_13_15_8_c1_pass e he
  · exact certRowsW_13_2_1_c0_pass e he
  · exact certRowsW_13_2_1_c1_pass e he
  · exact certRowsW_13_17_8_c0_pass e he
  · exact certRowsW_13_19_8_c0_pass e he
  · exact certRowsW_13_21_8_c0_pass e he
  · exact certRowsW_13_11_4_c0_pass e he
  · exact certRowsW_13_11_4_c1_pass e he
  · exact certRowsW_13_11_4_c2_pass e he
  · exact certRowsW_13_3_1_c0_pass e he
  · exact certRowsW_13_3_1_c1_pass e he
  · exact certRowsW_13_13_4_c0_pass e he
  · exact certRowsW_13_15_4_c0_pass e he
  · exact certRowsW_13_15_4_c1_pass e he
  · exact certRowsW_13_4_1_c0_pass e he
  · exact certRowsW_13_9_2_c0_pass e he
  · exact certRowsW_13_9_2_c1_pass e he
  · exact certRowsW_13_13_2_c0_pass e he
  · exact certRowsW_13_13_2_c1_pass e he
  · exact certRowsW_13_13_2_c2_pass e he
  · exact certRowsW_13_13_2_c3_pass e he
  · exact certRowsW_13_13_2_c4_pass e he
  · exact certRowsW_13_13_2_c5_pass e he

/-! ## Per-Slice Tables (`n = 13`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_13_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 26), (13, 2, 1, 15), (13, 3, 0, 27), (13, 3, 1, 27), (13, 3, 2, 18),
   (13, 4, 0, 26), (13, 4, 1, 26), (13, 4, 2, 26), (13, 4, 3, 19), (13, 5, 0, 25), (13, 5, 1, 25),
   (13, 5, 2, 25), (13, 5, 3, 25), (13, 5, 4, 18), (13, 6, 0, 22), (13, 6, 1, 22), (13, 6, 2, 22),
   (13, 6, 3, 22), (13, 6, 4, 22), (13, 6, 5, 17), (13, 7, 0, 20), (13, 7, 1, 20), (13, 7, 2, 20),
   (13, 7, 3, 20), (13, 7, 4, 20), (13, 7, 5, 20), (13, 7, 6, 14), (13, 8, 0, 16), (13, 8, 1, 16),
   (13, 8, 2, 16), (13, 8, 3, 16), (13, 8, 4, 16), (13, 8, 5, 16), (13, 8, 6, 16), (13, 8, 7, 12),
   (13, 9, 0, 13), (13, 9, 1, 13), (13, 9, 2, 13), (13, 9, 3, 13), (13, 9, 4, 13), (13, 9, 5, 13),
   (13, 9, 6, 13), (13, 9, 7, 13), (13, 9, 8, 8), (13, 10, 0, 9), (13, 10, 1, 9), (13, 10, 2, 9),
   (13, 10, 3, 9), (13, 10, 4, 9), (13, 10, 5, 9), (13, 10, 6, 9), (13, 10, 7, 9), (13, 10, 8, 7),
   (13, 10, 9, 5), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 2), (13, 11, 10, 1)]

theorem tableRppW_13_5_8_pass :
    ∀ e ∈ tableRppW_13_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_13_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 25), (13, 2, 1, 15), (13, 3, 0, 26), (13, 3, 1, 26), (13, 3, 2, 17),
   (13, 4, 0, 26), (13, 4, 1, 26), (13, 4, 2, 26), (13, 4, 3, 18), (13, 5, 0, 24), (13, 5, 1, 24),
   (13, 5, 2, 24), (13, 5, 3, 24), (13, 5, 4, 18), (13, 6, 0, 22), (13, 6, 1, 22), (13, 6, 2, 22),
   (13, 6, 3, 22), (13, 6, 4, 22), (13, 6, 5, 16), (13, 7, 0, 19), (13, 7, 1, 19), (13, 7, 2, 19),
   (13, 7, 3, 19), (13, 7, 4, 19), (13, 7, 5, 19), (13, 7, 6, 14), (13, 8, 0, 16), (13, 8, 1, 16),
   (13, 8, 2, 16), (13, 8, 3, 16), (13, 8, 4, 16), (13, 8, 5, 16), (13, 8, 6, 16), (13, 8, 7, 11),
   (13, 9, 0, 12), (13, 9, 1, 12), (13, 9, 2, 12), (13, 9, 3, 12), (13, 9, 4, 12), (13, 9, 5, 12),
   (13, 9, 6, 12), (13, 9, 7, 12), (13, 9, 8, 8), (13, 10, 0, 8), (13, 10, 1, 8), (13, 10, 2, 8),
   (13, 10, 3, 8), (13, 10, 4, 8), (13, 10, 5, 8), (13, 10, 6, 8), (13, 10, 7, 8), (13, 10, 8, 7),
   (13, 10, 9, 4), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 2), (13, 11, 10, 0)]

theorem tableRppW_13_3_4_pass :
    ∀ e ∈ tableRppW_13_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_13_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 25), (13, 2, 1, 15), (13, 3, 0, 26), (13, 3, 1, 26), (13, 3, 2, 17),
   (13, 4, 0, 26), (13, 4, 1, 26), (13, 4, 2, 26), (13, 4, 3, 18), (13, 5, 0, 24), (13, 5, 1, 24),
   (13, 5, 2, 24), (13, 5, 3, 24), (13, 5, 4, 18), (13, 6, 0, 22), (13, 6, 1, 22), (13, 6, 2, 22),
   (13, 6, 3, 22), (13, 6, 4, 22), (13, 6, 5, 16), (13, 7, 0, 19), (13, 7, 1, 19), (13, 7, 2, 19),
   (13, 7, 3, 19), (13, 7, 4, 19), (13, 7, 5, 19), (13, 7, 6, 14), (13, 8, 0, 16), (13, 8, 1, 16),
   (13, 8, 2, 16), (13, 8, 3, 16), (13, 8, 4, 16), (13, 8, 5, 16), (13, 8, 6, 16), (13, 8, 7, 11),
   (13, 9, 0, 12), (13, 9, 1, 12), (13, 9, 2, 12), (13, 9, 3, 12), (13, 9, 4, 12), (13, 9, 5, 12),
   (13, 9, 6, 12), (13, 9, 7, 12), (13, 9, 8, 8), (13, 10, 0, 8), (13, 10, 1, 8), (13, 10, 2, 8),
   (13, 10, 3, 8), (13, 10, 4, 8), (13, 10, 5, 8), (13, 10, 6, 8), (13, 10, 7, 8), (13, 10, 8, 7),
   (13, 10, 9, 4), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 2), (13, 11, 10, 0)]

theorem tableRppW_13_7_8_pass :
    ∀ e ∈ tableRppW_13_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_13_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 25), (13, 2, 1, 15), (13, 3, 0, 26), (13, 3, 1, 26), (13, 3, 2, 17),
   (13, 4, 0, 25), (13, 4, 1, 25), (13, 4, 2, 25), (13, 4, 3, 18), (13, 5, 0, 24), (13, 5, 1, 24),
   (13, 5, 2, 24), (13, 5, 3, 24), (13, 5, 4, 17), (13, 6, 0, 22), (13, 6, 1, 22), (13, 6, 2, 22),
   (13, 6, 3, 22), (13, 6, 4, 22), (13, 6, 5, 16), (13, 7, 0, 19), (13, 7, 1, 19), (13, 7, 2, 19),
   (13, 7, 3, 19), (13, 7, 4, 19), (13, 7, 5, 19), (13, 7, 6, 14), (13, 8, 0, 15), (13, 8, 1, 15),
   (13, 8, 2, 15), (13, 8, 3, 15), (13, 8, 4, 15), (13, 8, 5, 15), (13, 8, 6, 15), (13, 8, 7, 11),
   (13, 9, 0, 12), (13, 9, 1, 12), (13, 9, 2, 12), (13, 9, 3, 12), (13, 9, 4, 12), (13, 9, 5, 12),
   (13, 9, 6, 12), (13, 9, 7, 12), (13, 9, 8, 7), (13, 10, 0, 8), (13, 10, 1, 8), (13, 10, 2, 8),
   (13, 10, 3, 8), (13, 10, 4, 8), (13, 10, 5, 8), (13, 10, 6, 8), (13, 10, 7, 8), (13, 10, 8, 7),
   (13, 10, 9, 4), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 1), (13, 11, 10, 0)]

theorem tableRppW_13_1_1_pass :
    ∀ e ∈ tableRppW_13_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_13_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 25), (13, 2, 1, 15), (13, 3, 0, 26), (13, 3, 1, 26), (13, 3, 2, 17),
   (13, 4, 0, 25), (13, 4, 1, 25), (13, 4, 2, 25), (13, 4, 3, 18), (13, 5, 0, 24), (13, 5, 1, 24),
   (13, 5, 2, 24), (13, 5, 3, 24), (13, 5, 4, 17), (13, 6, 0, 21), (13, 6, 1, 21), (13, 6, 2, 21),
   (13, 6, 3, 21), (13, 6, 4, 21), (13, 6, 5, 16), (13, 7, 0, 19), (13, 7, 1, 19), (13, 7, 2, 19),
   (13, 7, 3, 19), (13, 7, 4, 19), (13, 7, 5, 19), (13, 7, 6, 13), (13, 8, 0, 15), (13, 8, 1, 15),
   (13, 8, 2, 15), (13, 8, 3, 15), (13, 8, 4, 15), (13, 8, 5, 15), (13, 8, 6, 15), (13, 8, 7, 11),
   (13, 9, 0, 12), (13, 9, 1, 12), (13, 9, 2, 12), (13, 9, 3, 12), (13, 9, 4, 12), (13, 9, 5, 12),
   (13, 9, 6, 12), (13, 9, 7, 12), (13, 9, 8, 7), (13, 10, 0, 8), (13, 10, 1, 8), (13, 10, 2, 8),
   (13, 10, 3, 8), (13, 10, 4, 8), (13, 10, 5, 8), (13, 10, 6, 8), (13, 10, 7, 8), (13, 10, 8, 6),
   (13, 10, 9, 4), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 1), (13, 11, 10, 0)]

theorem tableRppW_13_9_8_pass :
    ∀ e ∈ tableRppW_13_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_13_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 25), (13, 2, 1, 15), (13, 3, 0, 26), (13, 3, 1, 26), (13, 3, 2, 17),
   (13, 4, 0, 25), (13, 4, 1, 25), (13, 4, 2, 25), (13, 4, 3, 18), (13, 5, 0, 24), (13, 5, 1, 24),
   (13, 5, 2, 24), (13, 5, 3, 24), (13, 5, 4, 17), (13, 6, 0, 21), (13, 6, 1, 21), (13, 6, 2, 21),
   (13, 6, 3, 21), (13, 6, 4, 21), (13, 6, 5, 16), (13, 7, 0, 18), (13, 7, 1, 18), (13, 7, 2, 18),
   (13, 7, 3, 18), (13, 7, 4, 18), (13, 7, 5, 18), (13, 7, 6, 13), (13, 8, 0, 15), (13, 8, 1, 15),
   (13, 8, 2, 15), (13, 8, 3, 15), (13, 8, 4, 15), (13, 8, 5, 15), (13, 8, 6, 15), (13, 8, 7, 10),
   (13, 9, 0, 11), (13, 9, 1, 11), (13, 9, 2, 11), (13, 9, 3, 11), (13, 9, 4, 11), (13, 9, 5, 11),
   (13, 9, 6, 11), (13, 9, 7, 11), (13, 9, 8, 7), (13, 10, 0, 8), (13, 10, 1, 8), (13, 10, 2, 8),
   (13, 10, 3, 8), (13, 10, 4, 8), (13, 10, 5, 8), (13, 10, 6, 8), (13, 10, 7, 8), (13, 10, 8, 6),
   (13, 10, 9, 3), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 1), (13, 11, 10, 0)]

theorem tableRppW_13_5_4_pass :
    ∀ e ∈ tableRppW_13_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_13_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 25), (13, 2, 1, 15), (13, 3, 0, 25), (13, 3, 1, 25), (13, 3, 2, 17),
   (13, 4, 0, 25), (13, 4, 1, 25), (13, 4, 2, 25), (13, 4, 3, 17), (13, 5, 0, 23), (13, 5, 1, 23),
   (13, 5, 2, 23), (13, 5, 3, 23), (13, 5, 4, 17), (13, 6, 0, 21), (13, 6, 1, 21), (13, 6, 2, 21),
   (13, 6, 3, 21), (13, 6, 4, 21), (13, 6, 5, 15), (13, 7, 0, 18), (13, 7, 1, 18), (13, 7, 2, 18),
   (13, 7, 3, 18), (13, 7, 4, 18), (13, 7, 5, 18), (13, 7, 6, 13), (13, 8, 0, 15), (13, 8, 1, 15),
   (13, 8, 2, 15), (13, 8, 3, 15), (13, 8, 4, 15), (13, 8, 5, 15), (13, 8, 6, 15), (13, 8, 7, 10),
   (13, 9, 0, 11), (13, 9, 1, 11), (13, 9, 2, 11), (13, 9, 3, 11), (13, 9, 4, 11), (13, 9, 5, 11),
   (13, 9, 6, 11), (13, 9, 7, 11), (13, 9, 8, 7), (13, 10, 0, 8), (13, 10, 1, 8), (13, 10, 2, 8),
   (13, 10, 3, 8), (13, 10, 4, 8), (13, 10, 5, 8), (13, 10, 6, 8), (13, 10, 7, 8), (13, 10, 8, 6),
   (13, 10, 9, 3), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 1), (13, 11, 10, 0)]

theorem tableRppW_13_11_8_pass :
    ∀ e ∈ tableRppW_13_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_13_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 25), (13, 2, 1, 15), (13, 3, 0, 25), (13, 3, 1, 25), (13, 3, 2, 17),
   (13, 4, 0, 25), (13, 4, 1, 25), (13, 4, 2, 25), (13, 4, 3, 17), (13, 5, 0, 23), (13, 5, 1, 23),
   (13, 5, 2, 23), (13, 5, 3, 23), (13, 5, 4, 17), (13, 6, 0, 21), (13, 6, 1, 21), (13, 6, 2, 21),
   (13, 6, 3, 21), (13, 6, 4, 21), (13, 6, 5, 15), (13, 7, 0, 18), (13, 7, 1, 18), (13, 7, 2, 18),
   (13, 7, 3, 18), (13, 7, 4, 18), (13, 7, 5, 18), (13, 7, 6, 13), (13, 8, 0, 15), (13, 8, 1, 15),
   (13, 8, 2, 15), (13, 8, 3, 15), (13, 8, 4, 15), (13, 8, 5, 15), (13, 8, 6, 15), (13, 8, 7, 10),
   (13, 9, 0, 11), (13, 9, 1, 11), (13, 9, 2, 11), (13, 9, 3, 11), (13, 9, 4, 11), (13, 9, 5, 11),
   (13, 9, 6, 11), (13, 9, 7, 11), (13, 9, 8, 7), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 6),
   (13, 10, 9, 3), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 1)]

theorem tableRppW_13_3_2_pass :
    ∀ e ∈ tableRppW_13_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_13_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 25), (13, 3, 1, 25), (13, 3, 2, 16),
   (13, 4, 0, 25), (13, 4, 1, 25), (13, 4, 2, 25), (13, 4, 3, 17), (13, 5, 0, 23), (13, 5, 1, 23),
   (13, 5, 2, 23), (13, 5, 3, 23), (13, 5, 4, 17), (13, 6, 0, 21), (13, 6, 1, 21), (13, 6, 2, 21),
   (13, 6, 3, 21), (13, 6, 4, 21), (13, 6, 5, 15), (13, 7, 0, 18), (13, 7, 1, 18), (13, 7, 2, 18),
   (13, 7, 3, 18), (13, 7, 4, 18), (13, 7, 5, 18), (13, 7, 6, 13), (13, 8, 0, 15), (13, 8, 1, 15),
   (13, 8, 2, 15), (13, 8, 3, 15), (13, 8, 4, 15), (13, 8, 5, 15), (13, 8, 6, 15), (13, 8, 7, 10),
   (13, 9, 0, 11), (13, 9, 1, 11), (13, 9, 2, 11), (13, 9, 3, 11), (13, 9, 4, 11), (13, 9, 5, 11),
   (13, 9, 6, 11), (13, 9, 7, 11), (13, 9, 8, 7), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 6),
   (13, 10, 9, 3), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 2), (13, 11, 9, 1)]

theorem tableRppW_13_13_8_pass :
    ∀ e ∈ tableRppW_13_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_13_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 25), (13, 3, 1, 25), (13, 3, 2, 16),
   (13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 4, 3, 17), (13, 5, 0, 23), (13, 5, 1, 23),
   (13, 5, 2, 23), (13, 5, 3, 23), (13, 5, 4, 16), (13, 6, 0, 21), (13, 6, 1, 21), (13, 6, 2, 21),
   (13, 6, 3, 21), (13, 6, 4, 21), (13, 6, 5, 15), (13, 7, 0, 18), (13, 7, 1, 18), (13, 7, 2, 18),
   (13, 7, 3, 18), (13, 7, 4, 18), (13, 7, 5, 18), (13, 7, 6, 13), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 10),
   (13, 9, 0, 11), (13, 9, 1, 11), (13, 9, 2, 11), (13, 9, 3, 11), (13, 9, 4, 11), (13, 9, 5, 11),
   (13, 9, 6, 11), (13, 9, 7, 11), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 6),
   (13, 10, 9, 3), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 1), (13, 11, 9, 1)]

theorem tableRppW_13_7_4_pass :
    ∀ e ∈ tableRppW_13_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_13_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 25), (13, 3, 1, 25), (13, 3, 2, 16),
   (13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 4, 3, 17), (13, 5, 0, 23), (13, 5, 1, 23),
   (13, 5, 2, 23), (13, 5, 3, 23), (13, 5, 4, 16), (13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20),
   (13, 6, 3, 20), (13, 6, 4, 20), (13, 6, 5, 15), (13, 7, 0, 18), (13, 7, 1, 18), (13, 7, 2, 18),
   (13, 7, 3, 18), (13, 7, 4, 18), (13, 7, 5, 18), (13, 7, 6, 12), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 10),
   (13, 9, 0, 11), (13, 9, 1, 11), (13, 9, 2, 11), (13, 9, 3, 11), (13, 9, 4, 11), (13, 9, 5, 11),
   (13, 9, 6, 11), (13, 9, 7, 11), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 6),
   (13, 10, 9, 3), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 1), (13, 11, 9, 1)]

theorem tableRppW_13_15_8_pass :
    ∀ e ∈ tableRppW_13_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_13_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 25), (13, 3, 1, 25), (13, 3, 2, 16),
   (13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 4, 3, 17), (13, 5, 0, 23), (13, 5, 1, 23),
   (13, 5, 2, 23), (13, 5, 3, 23), (13, 5, 4, 16), (13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20),
   (13, 6, 3, 20), (13, 6, 4, 20), (13, 6, 5, 15), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 12), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 9),
   (13, 9, 0, 11), (13, 9, 1, 11), (13, 9, 2, 11), (13, 9, 3, 11), (13, 9, 4, 11), (13, 9, 5, 11),
   (13, 9, 6, 11), (13, 9, 7, 11), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 6),
   (13, 10, 9, 3), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_2_1_pass :
    ∀ e ∈ tableRppW_13_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_13_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 25), (13, 3, 1, 25), (13, 3, 2, 16),
   (13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 4, 3, 17), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 16), (13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20),
   (13, 6, 3, 20), (13, 6, 4, 20), (13, 6, 5, 14), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 12), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 9),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_17_8_pass :
    ∀ e ∈ tableRppW_13_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_13_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 4, 3, 16), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 16), (13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20),
   (13, 6, 3, 20), (13, 6, 4, 20), (13, 6, 5, 14), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 12), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 9),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_9_4_pass :
    ∀ e ∈ tableRppW_13_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_13_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 4, 3, 16), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 16), (13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20),
   (13, 6, 3, 20), (13, 6, 4, 20), (13, 6, 5, 14), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 12), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 9),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 2), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_19_8_pass :
    ∀ e ∈ tableRppW_13_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_13_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 4, 3, 16), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 16), (13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20),
   (13, 6, 3, 20), (13, 6, 4, 20), (13, 6, 5, 14), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 12), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 9),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 1), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_5_2_pass :
    ∀ e ∈ tableRppW_13_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_13_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 24), (13, 4, 1, 24), (13, 4, 2, 24), (13, 4, 3, 16), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 16), (13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20),
   (13, 6, 3, 20), (13, 6, 4, 20), (13, 6, 5, 14), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 12), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 9),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 1), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_21_8_pass :
    ∀ e ∈ tableRppW_13_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_13_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 15), (13, 6, 0, 20), (13, 6, 1, 20), (13, 6, 2, 20),
   (13, 6, 3, 20), (13, 6, 4, 20), (13, 6, 5, 14), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 12), (13, 8, 0, 14), (13, 8, 1, 14),
   (13, 8, 2, 14), (13, 8, 3, 14), (13, 8, 4, 14), (13, 8, 5, 14), (13, 8, 6, 14), (13, 8, 7, 9),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 6), (13, 10, 0, 7), (13, 10, 1, 7), (13, 10, 2, 7),
   (13, 10, 3, 7), (13, 10, 4, 7), (13, 10, 5, 7), (13, 10, 6, 7), (13, 10, 7, 7), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 1), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_11_4_pass :
    ∀ e ∈ tableRppW_13_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_13_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 14), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 11), (13, 8, 0, 13), (13, 8, 1, 13),
   (13, 8, 2, 13), (13, 8, 3, 13), (13, 8, 4, 13), (13, 8, 5, 13), (13, 8, 6, 13), (13, 8, 7, 9),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 5), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 1), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_23_8_pass :
    ∀ e ∈ tableRppW_13_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_13_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 14), (13, 7, 0, 17), (13, 7, 1, 17), (13, 7, 2, 17),
   (13, 7, 3, 17), (13, 7, 4, 17), (13, 7, 5, 17), (13, 7, 6, 11), (13, 8, 0, 13), (13, 8, 1, 13),
   (13, 8, 2, 13), (13, 8, 3, 13), (13, 8, 4, 13), (13, 8, 5, 13), (13, 8, 6, 13), (13, 8, 7, 9),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 5), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 2), (13, 11, 7, 1), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_3_1_pass :
    ∀ e ∈ tableRppW_13_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_13_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 22), (13, 5, 1, 22),
   (13, 5, 2, 22), (13, 5, 3, 22), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 14), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 13), (13, 8, 1, 13),
   (13, 8, 2, 13), (13, 8, 3, 13), (13, 8, 4, 13), (13, 8, 5, 13), (13, 8, 6, 13), (13, 8, 7, 8),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 5), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_13_4_pass :
    ∀ e ∈ tableRppW_13_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_13_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 21), (13, 5, 1, 21),
   (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 13), (13, 8, 1, 13),
   (13, 8, 2, 13), (13, 8, 3, 13), (13, 8, 4, 13), (13, 8, 5, 13), (13, 8, 6, 13), (13, 8, 7, 8),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 5), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_7_2_pass :
    ∀ e ∈ tableRppW_13_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_13_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 21), (13, 5, 1, 21),
   (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 13), (13, 8, 1, 13),
   (13, 8, 2, 13), (13, 8, 3, 13), (13, 8, 4, 13), (13, 8, 5, 13), (13, 8, 6, 13), (13, 8, 7, 8),
   (13, 9, 0, 10), (13, 9, 1, 10), (13, 9, 2, 10), (13, 9, 3, 10), (13, 9, 4, 10), (13, 9, 5, 10),
   (13, 9, 6, 10), (13, 9, 7, 10), (13, 9, 8, 5), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 5),
   (13, 10, 9, 2), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 1), (13, 11, 9, 0)]

theorem tableRppW_13_15_4_pass :
    ∀ e ∈ tableRppW_13_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_13_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 21), (13, 5, 1, 21),
   (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 13), (13, 8, 1, 13),
   (13, 8, 2, 13), (13, 8, 3, 13), (13, 8, 4, 13), (13, 8, 5, 13), (13, 8, 6, 13), (13, 8, 7, 8),
   (13, 9, 0, 9), (13, 9, 1, 9), (13, 9, 2, 9), (13, 9, 3, 9), (13, 9, 4, 9), (13, 9, 5, 9),
   (13, 9, 6, 9), (13, 9, 7, 9), (13, 9, 8, 5), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 5),
   (13, 10, 9, 1), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 2), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0), (13, 11, 9, 0)]

theorem tableRppW_13_4_1_pass :
    ∀ e ∈ tableRppW_13_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 9/2`, `M = 64`. -/
def tableRppW_13_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 21), (13, 5, 1, 21),
   (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 13), (13, 8, 1, 13),
   (13, 8, 2, 13), (13, 8, 3, 13), (13, 8, 4, 13), (13, 8, 5, 13), (13, 8, 6, 13), (13, 8, 7, 8),
   (13, 9, 0, 9), (13, 9, 1, 9), (13, 9, 2, 9), (13, 9, 3, 9), (13, 9, 4, 9), (13, 9, 5, 9),
   (13, 9, 6, 9), (13, 9, 7, 9), (13, 9, 8, 5), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 4),
   (13, 10, 9, 1), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 1), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0), (13, 11, 9, 0)]

theorem tableRppW_13_9_2_pass :
    ∀ e ∈ tableRppW_13_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 5/1`, `M = 64`. -/
def tableRppW_13_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 21), (13, 5, 1, 21),
   (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 12), (13, 8, 1, 12),
   (13, 8, 2, 12), (13, 8, 3, 12), (13, 8, 4, 12), (13, 8, 5, 12), (13, 8, 6, 12), (13, 8, 7, 8),
   (13, 9, 0, 9), (13, 9, 1, 9), (13, 9, 2, 9), (13, 9, 3, 9), (13, 9, 4, 9), (13, 9, 5, 9),
   (13, 9, 6, 9), (13, 9, 7, 9), (13, 9, 8, 4), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 4),
   (13, 10, 9, 1), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 1), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0)]

theorem tableRppW_13_5_1_pass :
    ∀ e ∈ tableRppW_13_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 11/2`, `M = 64`. -/
def tableRppW_13_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 21), (13, 5, 1, 21),
   (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 12), (13, 8, 1, 12),
   (13, 8, 2, 12), (13, 8, 3, 12), (13, 8, 4, 12), (13, 8, 5, 12), (13, 8, 6, 12), (13, 8, 7, 8),
   (13, 9, 0, 9), (13, 9, 1, 9), (13, 9, 2, 9), (13, 9, 3, 9), (13, 9, 4, 9), (13, 9, 5, 9),
   (13, 9, 6, 9), (13, 9, 7, 9), (13, 9, 8, 4), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 4),
   (13, 10, 9, 1), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 1), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0)]

theorem tableRppW_13_11_2_pass :
    ∀ e ∈ tableRppW_13_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 6/1`, `M = 64`. -/
def tableRppW_13_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 21), (13, 5, 1, 21),
   (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 12), (13, 8, 1, 12),
   (13, 8, 2, 12), (13, 8, 3, 12), (13, 8, 4, 12), (13, 8, 5, 12), (13, 8, 6, 12), (13, 8, 7, 8),
   (13, 9, 0, 9), (13, 9, 1, 9), (13, 9, 2, 9), (13, 9, 3, 9), (13, 9, 4, 9), (13, 9, 5, 9),
   (13, 9, 6, 9), (13, 9, 7, 9), (13, 9, 8, 4), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 4),
   (13, 10, 9, 1), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 1), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0)]

theorem tableRppW_13_6_1_pass :
    ∀ e ∈ tableRppW_13_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 13`, `W_hi = 13/2`, `M = 64`. -/
def tableRppW_13_13_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 15), (13, 3, 0, 24), (13, 3, 1, 24), (13, 3, 2, 16),
   (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16), (13, 5, 0, 21), (13, 5, 1, 21),
   (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15), (13, 6, 0, 19), (13, 6, 1, 19), (13, 6, 2, 19),
   (13, 6, 3, 19), (13, 6, 4, 19), (13, 6, 5, 13), (13, 7, 0, 16), (13, 7, 1, 16), (13, 7, 2, 16),
   (13, 7, 3, 16), (13, 7, 4, 16), (13, 7, 5, 16), (13, 7, 6, 11), (13, 8, 0, 12), (13, 8, 1, 12),
   (13, 8, 2, 12), (13, 8, 3, 12), (13, 8, 4, 12), (13, 8, 5, 12), (13, 8, 6, 12), (13, 8, 7, 8),
   (13, 9, 0, 9), (13, 9, 1, 9), (13, 9, 2, 9), (13, 9, 3, 9), (13, 9, 4, 9), (13, 9, 5, 9),
   (13, 9, 6, 9), (13, 9, 7, 9), (13, 9, 8, 4), (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6),
   (13, 10, 3, 6), (13, 10, 4, 6), (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 4),
   (13, 10, 9, 1), (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 2),
   (13, 11, 5, 1), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0)]

theorem tableRppW_13_13_2_pass :
    ∀ e ∈ tableRppW_13_13_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_13_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 14`) -/

def certRowsW_14_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 13), (14, 10, 1, 13), (14, 10, 2, 13), (14, 10, 3, 13), (14, 10, 4, 13),
   (14, 10, 5, 13), (14, 10, 6, 13), (14, 10, 7, 13), (14, 10, 8, 13), (14, 11, 0, 9),
   (14, 11, 1, 9), (14, 11, 2, 9), (14, 11, 3, 9), (14, 11, 4, 9), (14, 11, 5, 9), (14, 11, 6, 9),
   (14, 11, 7, 9), (14, 11, 8, 9), (14, 11, 10, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_5_8_c0_pass :
    ∀ e ∈ certRowsW_14_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_14_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 11, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_5_8_c1_pass :
    ∀ e ∈ certRowsW_14_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_14_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 29), (14, 4, 1, 29), (14, 4, 2, 29), (14, 5, 0, 28), (14, 5, 1, 28), (14, 5, 2, 28),
   (14, 5, 3, 28), (14, 5, 4, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_4_c0_pass :
    ∀ e ∈ certRowsW_14_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_14_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 6, 0, 26), (14, 6, 1, 26), (14, 6, 2, 26), (14, 6, 3, 26), (14, 6, 4, 26), (14, 6, 5, 20),
   (14, 7, 6, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_4_c1_pass :
    ∀ e ∈ certRowsW_14_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_14_3_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 20), (14, 8, 1, 20), (14, 8, 2, 20), (14, 8, 3, 20), (14, 8, 4, 20), (14, 8, 5, 20),
   (14, 8, 6, 20), (14, 9, 8, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_4_c2_pass :
    ∀ e ∈ certRowsW_14_3_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_4_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_14_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 0, 29), (14, 3, 1, 29), (14, 4, 3, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_8_c0_pass :
    ∀ e ∈ certRowsW_14_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_14_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 23), (14, 7, 1, 23), (14, 7, 2, 23), (14, 7, 3, 23), (14, 7, 4, 23), (14, 7, 5, 23),
   (14, 8, 7, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_8_c1_pass :
    ∀ e ∈ certRowsW_14_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_14_7_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 10, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_8_c2_pass :
    ∀ e ∈ certRowsW_14_7_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_8_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_14_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 16), (14, 9, 1, 16), (14, 9, 2, 16), (14, 9, 3, 16), (14, 9, 4, 16), (14, 9, 5, 16),
   (14, 9, 6, 16), (14, 9, 7, 16), (14, 10, 9, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_1_1_c0_pass :
    ∀ e ∈ certRowsW_14_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_14_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 9, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_1_1_c1_pass :
    ∀ e ∈ certRowsW_14_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_14_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 2, 0, 27), (14, 3, 2, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_5_4_c0_pass :
    ∀ e ∈ certRowsW_14_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_14_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 27), (14, 5, 1, 27), (14, 5, 2, 27), (14, 5, 3, 27), (14, 6, 0, 25), (14, 6, 1, 25),
   (14, 6, 2, 25), (14, 6, 3, 25), (14, 6, 4, 25), (14, 6, 5, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_5_4_c1_pass :
    ∀ e ∈ certRowsW_14_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_14_5_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 6, 17), (14, 10, 0, 12), (14, 10, 1, 12), (14, 10, 2, 12), (14, 10, 3, 12),
   (14, 10, 4, 12), (14, 10, 5, 12), (14, 10, 6, 12), (14, 10, 7, 12), (14, 10, 8, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_5_4_c2_pass :
    ∀ e ∈ certRowsW_14_5_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_5_4_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_14_5_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 10, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_5_4_c3_pass :
    ∀ e ∈ certRowsW_14_5_4_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_5_4_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_14_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 28), (14, 4, 1, 28), (14, 4, 2, 28), (14, 5, 4, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_11_8_c0_pass :
    ∀ e ∈ certRowsW_14_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_14_11_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 19), (14, 8, 1, 19), (14, 8, 2, 19), (14, 8, 3, 19), (14, 8, 4, 19), (14, 8, 5, 19),
   (14, 8, 6, 19), (14, 9, 8, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_11_8_c1_pass :
    ∀ e ∈ certRowsW_14_11_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_8_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_14_11_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 8), (14, 11, 1, 8), (14, 11, 2, 8), (14, 11, 3, 8), (14, 11, 4, 8), (14, 11, 5, 8),
   (14, 11, 6, 8), (14, 11, 7, 8), (14, 11, 8, 8), (14, 12, 11, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_11_8_c2_pass :
    ∀ e ∈ certRowsW_14_11_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_8_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_14_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 0, 28), (14, 3, 1, 28), (14, 4, 3, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_2_c0_pass :
    ∀ e ∈ certRowsW_14_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_14_3_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 22), (14, 7, 1, 22), (14, 7, 2, 22), (14, 7, 3, 22), (14, 7, 4, 22), (14, 7, 5, 22),
   (14, 8, 7, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_2_c1_pass :
    ∀ e ∈ certRowsW_14_3_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_2_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_14_3_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 9, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_2_c2_pass :
    ∀ e ∈ certRowsW_14_3_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_2_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_14_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 15), (14, 9, 1, 15), (14, 9, 2, 15), (14, 9, 3, 15), (14, 9, 4, 15), (14, 9, 5, 15),
   (14, 9, 6, 15), (14, 9, 7, 15), (14, 10, 9, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_4_c0_pass :
    ∀ e ∈ certRowsW_14_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_14_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 10, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_15_8_c0_pass :
    ∀ e ∈ certRowsW_14_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_14_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 26), (14, 5, 1, 26), (14, 5, 2, 26), (14, 5, 3, 26), (14, 6, 0, 24), (14, 6, 1, 24),
   (14, 6, 2, 24), (14, 6, 3, 24), (14, 6, 4, 24), (14, 6, 5, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_2_1_c0_pass :
    ∀ e ∈ certRowsW_14_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 6, 16), (14, 11, 9, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_2_1_c1_pass :
    ∀ e ∈ certRowsW_14_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_14_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 11), (14, 10, 1, 11), (14, 10, 2, 11), (14, 10, 3, 11), (14, 10, 4, 11),
   (14, 10, 5, 11), (14, 10, 6, 11), (14, 10, 7, 11), (14, 10, 8, 11), (14, 11, 10, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_17_8_c0_pass :
    ∀ e ∈ certRowsW_14_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_14_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 4, 0, 27), (14, 4, 1, 27), (14, 4, 2, 27), (14, 5, 4, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_9_4_c0_pass :
    ∀ e ∈ certRowsW_14_9_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_14_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 18), (14, 8, 1, 18), (14, 8, 2, 18), (14, 8, 3, 18), (14, 8, 4, 18), (14, 8, 5, 18),
   (14, 8, 6, 18), (14, 9, 8, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_9_4_c1_pass :
    ∀ e ∈ certRowsW_14_9_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_14_9_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 8, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_9_4_c2_pass :
    ∀ e ∈ certRowsW_14_9_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_9_4_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_14_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 21), (14, 7, 1, 21), (14, 7, 2, 21), (14, 7, 3, 21), (14, 7, 4, 21), (14, 7, 5, 21),
   (14, 8, 7, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_19_8_c0_pass :
    ∀ e ∈ certRowsW_14_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_14_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 7), (14, 11, 1, 7), (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7),
   (14, 11, 6, 7), (14, 11, 7, 7), (14, 11, 8, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_11_4_c0_pass :
    ∀ e ∈ certRowsW_14_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_14_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 25), (14, 5, 1, 25), (14, 5, 2, 25), (14, 5, 3, 25), (14, 6, 0, 23), (14, 6, 1, 23),
   (14, 6, 2, 23), (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_1_c0_pass :
    ∀ e ∈ certRowsW_14_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_14_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 6, 15), (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14),
   (14, 9, 5, 14), (14, 9, 6, 14), (14, 9, 7, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_1_c1_pass :
    ∀ e ∈ certRowsW_14_3_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_14_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 9, 6), (14, 12, 7, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_3_1_c2_pass :
    ∀ e ∈ certRowsW_14_3_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_14_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 8, 0, 17), (14, 8, 1, 17), (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17),
   (14, 8, 6, 17), (14, 9, 8, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_2_c0_pass :
    ∀ e ∈ certRowsW_14_7_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_14_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 9, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_2_c1_pass :
    ∀ e ∈ certRowsW_14_7_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_14_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20), (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20),
   (14, 8, 7, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_15_4_c0_pass :
    ∀ e ∈ certRowsW_14_15_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_14_15_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_15_4_c1_pass :
    ∀ e ∈ certRowsW_14_15_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_15_4_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_14_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 10, 0, 10), (14, 10, 1, 10), (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10),
   (14, 10, 5, 10), (14, 10, 6, 10), (14, 10, 7, 10), (14, 10, 8, 10), (14, 11, 9, 5),
   (14, 11, 10, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_4_1_c0_pass :
    ∀ e ∈ certRowsW_14_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_14_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 5, 2), (14, 12, 10, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_9_2_c0_pass :
    ∀ e ∈ certRowsW_14_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_14_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 13), (14, 9, 1, 13), (14, 9, 2, 13), (14, 9, 3, 13), (14, 9, 4, 13), (14, 9, 5, 13),
   (14, 9, 6, 13), (14, 9, 7, 13), (14, 10, 9, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_5_1_c0_pass :
    ∀ e ∈ certRowsW_14_5_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_1_c0_pass :
    ∀ e ∈ certRowsW_14_7_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18), (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26),
   (14, 4, 3, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_1_c1_pass :
    ∀ e ∈ certRowsW_14_7_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 5, 0, 24), (14, 5, 1, 24), (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22),
   (14, 6, 1, 22), (14, 6, 2, 22), (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_1_c2_pass :
    ∀ e ∈ certRowsW_14_7_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 7, 0, 19), (14, 7, 1, 19), (14, 7, 2, 19), (14, 7, 3, 19), (14, 7, 4, 19), (14, 7, 5, 19),
   (14, 7, 6, 14), (14, 8, 0, 16), (14, 8, 1, 16), (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16),
   (14, 8, 5, 16), (14, 8, 6, 16), (14, 8, 7, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_1_c3_pass :
    ∀ e ∈ certRowsW_14_7_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 9, 0, 12), (14, 9, 1, 12), (14, 9, 2, 12), (14, 9, 3, 12), (14, 9, 4, 12), (14, 9, 5, 12),
   (14, 9, 6, 12), (14, 9, 7, 12), (14, 9, 8, 8), (14, 10, 0, 9), (14, 10, 1, 9), (14, 10, 2, 9),
   (14, 10, 3, 9), (14, 10, 4, 9), (14, 10, 5, 9), (14, 10, 6, 9), (14, 10, 7, 9), (14, 10, 8, 9),
   (14, 10, 9, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_1_c4_pass :
    ∀ e ∈ certRowsW_14_7_1_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_14_7_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 6), (14, 11, 1, 6), (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6), (14, 11, 5, 6),
   (14, 11, 6, 6), (14, 11, 7, 6), (14, 11, 8, 6), (14, 11, 9, 4), (14, 11, 10, 1), (14, 12, 0, 2),
   (14, 12, 1, 2), (14, 12, 2, 2), (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 1), (14, 12, 6, 1),
   (14, 12, 7, 1), (14, 12, 8, 1), (14, 12, 9, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_14_7_1_c5_pass :
    ∀ e ∈ certRowsW_14_7_1_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 7 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_14_7_1_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certTableW_14 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_14_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_14_5_8_c1),
  ((3 : ℚ) / 4, certRowsW_14_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_14_3_4_c1),
  ((3 : ℚ) / 4, certRowsW_14_3_4_c2),
  ((7 : ℚ) / 8, certRowsW_14_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_14_7_8_c1),
  ((7 : ℚ) / 8, certRowsW_14_7_8_c2),
  ((1 : ℚ), certRowsW_14_1_1_c0),
  ((1 : ℚ), certRowsW_14_1_1_c1),
  ((5 : ℚ) / 4, certRowsW_14_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_14_5_4_c1),
  ((5 : ℚ) / 4, certRowsW_14_5_4_c2),
  ((5 : ℚ) / 4, certRowsW_14_5_4_c3),
  ((11 : ℚ) / 8, certRowsW_14_11_8_c0),
  ((11 : ℚ) / 8, certRowsW_14_11_8_c1),
  ((11 : ℚ) / 8, certRowsW_14_11_8_c2),
  ((3 : ℚ) / 2, certRowsW_14_3_2_c0),
  ((3 : ℚ) / 2, certRowsW_14_3_2_c1),
  ((3 : ℚ) / 2, certRowsW_14_3_2_c2),
  ((7 : ℚ) / 4, certRowsW_14_7_4_c0),
  ((15 : ℚ) / 8, certRowsW_14_15_8_c0),
  ((2 : ℚ), certRowsW_14_2_1_c0),
  ((2 : ℚ), certRowsW_14_2_1_c1),
  ((17 : ℚ) / 8, certRowsW_14_17_8_c0),
  ((9 : ℚ) / 4, certRowsW_14_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_14_9_4_c1),
  ((9 : ℚ) / 4, certRowsW_14_9_4_c2),
  ((19 : ℚ) / 8, certRowsW_14_19_8_c0),
  ((11 : ℚ) / 4, certRowsW_14_11_4_c0),
  ((3 : ℚ), certRowsW_14_3_1_c0),
  ((3 : ℚ), certRowsW_14_3_1_c1),
  ((3 : ℚ), certRowsW_14_3_1_c2),
  ((7 : ℚ) / 2, certRowsW_14_7_2_c0),
  ((7 : ℚ) / 2, certRowsW_14_7_2_c1),
  ((15 : ℚ) / 4, certRowsW_14_15_4_c0),
  ((15 : ℚ) / 4, certRowsW_14_15_4_c1),
  ((4 : ℚ), certRowsW_14_4_1_c0),
  ((9 : ℚ) / 2, certRowsW_14_9_2_c0),
  ((5 : ℚ), certRowsW_14_5_1_c0),
  ((7 : ℚ), certRowsW_14_7_1_c0),
  ((7 : ℚ), certRowsW_14_7_1_c1),
  ((7 : ℚ), certRowsW_14_7_1_c2),
  ((7 : ℚ), certRowsW_14_7_1_c3),
  ((7 : ℚ), certRowsW_14_7_1_c4),
  ((7 : ℚ), certRowsW_14_7_1_c5)
]

theorem certTableW_14_pass :
    ∀ p ∈ certTableW_14, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_14_5_8_c0_pass e he
  · exact certRowsW_14_5_8_c1_pass e he
  · exact certRowsW_14_3_4_c0_pass e he
  · exact certRowsW_14_3_4_c1_pass e he
  · exact certRowsW_14_3_4_c2_pass e he
  · exact certRowsW_14_7_8_c0_pass e he
  · exact certRowsW_14_7_8_c1_pass e he
  · exact certRowsW_14_7_8_c2_pass e he
  · exact certRowsW_14_1_1_c0_pass e he
  · exact certRowsW_14_1_1_c1_pass e he
  · exact certRowsW_14_5_4_c0_pass e he
  · exact certRowsW_14_5_4_c1_pass e he
  · exact certRowsW_14_5_4_c2_pass e he
  · exact certRowsW_14_5_4_c3_pass e he
  · exact certRowsW_14_11_8_c0_pass e he
  · exact certRowsW_14_11_8_c1_pass e he
  · exact certRowsW_14_11_8_c2_pass e he
  · exact certRowsW_14_3_2_c0_pass e he
  · exact certRowsW_14_3_2_c1_pass e he
  · exact certRowsW_14_3_2_c2_pass e he
  · exact certRowsW_14_7_4_c0_pass e he
  · exact certRowsW_14_15_8_c0_pass e he
  · exact certRowsW_14_2_1_c0_pass e he
  · exact certRowsW_14_2_1_c1_pass e he
  · exact certRowsW_14_17_8_c0_pass e he
  · exact certRowsW_14_9_4_c0_pass e he
  · exact certRowsW_14_9_4_c1_pass e he
  · exact certRowsW_14_9_4_c2_pass e he
  · exact certRowsW_14_19_8_c0_pass e he
  · exact certRowsW_14_11_4_c0_pass e he
  · exact certRowsW_14_3_1_c0_pass e he
  · exact certRowsW_14_3_1_c1_pass e he
  · exact certRowsW_14_3_1_c2_pass e he
  · exact certRowsW_14_7_2_c0_pass e he
  · exact certRowsW_14_7_2_c1_pass e he
  · exact certRowsW_14_15_4_c0_pass e he
  · exact certRowsW_14_15_4_c1_pass e he
  · exact certRowsW_14_4_1_c0_pass e he
  · exact certRowsW_14_9_2_c0_pass e he
  · exact certRowsW_14_5_1_c0_pass e he
  · exact certRowsW_14_7_1_c0_pass e he
  · exact certRowsW_14_7_1_c1_pass e he
  · exact certRowsW_14_7_1_c2_pass e he
  · exact certRowsW_14_7_1_c3_pass e he
  · exact certRowsW_14_7_1_c4_pass e he
  · exact certRowsW_14_7_1_c5_pass e he

/-! ## Per-Slice Tables (`n = 14`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_14_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 27), (14, 2, 1, 16), (14, 3, 0, 29), (14, 3, 1, 29), (14, 3, 2, 19),
   (14, 4, 0, 29), (14, 4, 1, 29), (14, 4, 2, 29), (14, 4, 3, 21), (14, 5, 0, 28), (14, 5, 1, 28),
   (14, 5, 2, 28), (14, 5, 3, 28), (14, 5, 4, 21), (14, 6, 0, 26), (14, 6, 1, 26), (14, 6, 2, 26),
   (14, 6, 3, 26), (14, 6, 4, 26), (14, 6, 5, 20), (14, 7, 0, 23), (14, 7, 1, 23), (14, 7, 2, 23),
   (14, 7, 3, 23), (14, 7, 4, 23), (14, 7, 5, 23), (14, 7, 6, 18), (14, 8, 0, 20), (14, 8, 1, 20),
   (14, 8, 2, 20), (14, 8, 3, 20), (14, 8, 4, 20), (14, 8, 5, 20), (14, 8, 6, 20), (14, 8, 7, 15),
   (14, 9, 0, 16), (14, 9, 1, 16), (14, 9, 2, 16), (14, 9, 3, 16), (14, 9, 4, 16), (14, 9, 5, 16),
   (14, 9, 6, 16), (14, 9, 7, 16), (14, 9, 8, 12), (14, 10, 0, 13), (14, 10, 1, 13),
   (14, 10, 2, 13), (14, 10, 3, 13), (14, 10, 4, 13), (14, 10, 5, 13), (14, 10, 6, 13),
   (14, 10, 7, 13), (14, 10, 8, 13), (14, 10, 9, 8), (14, 11, 0, 9), (14, 11, 1, 9),
   (14, 11, 2, 9), (14, 11, 3, 9), (14, 11, 4, 9), (14, 11, 5, 9), (14, 11, 6, 9), (14, 11, 7, 9),
   (14, 11, 8, 9), (14, 11, 9, 7), (14, 11, 10, 5), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 2), (14, 12, 10, 2), (14, 12, 11, 1)]

theorem tableRppW_14_5_8_pass :
    ∀ e ∈ tableRppW_14_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_14_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 27), (14, 2, 1, 16), (14, 3, 0, 29), (14, 3, 1, 29), (14, 3, 2, 19),
   (14, 4, 0, 29), (14, 4, 1, 29), (14, 4, 2, 29), (14, 4, 3, 21), (14, 5, 0, 28), (14, 5, 1, 28),
   (14, 5, 2, 28), (14, 5, 3, 28), (14, 5, 4, 21), (14, 6, 0, 26), (14, 6, 1, 26), (14, 6, 2, 26),
   (14, 6, 3, 26), (14, 6, 4, 26), (14, 6, 5, 20), (14, 7, 0, 23), (14, 7, 1, 23), (14, 7, 2, 23),
   (14, 7, 3, 23), (14, 7, 4, 23), (14, 7, 5, 23), (14, 7, 6, 18), (14, 8, 0, 20), (14, 8, 1, 20),
   (14, 8, 2, 20), (14, 8, 3, 20), (14, 8, 4, 20), (14, 8, 5, 20), (14, 8, 6, 20), (14, 8, 7, 15),
   (14, 9, 0, 16), (14, 9, 1, 16), (14, 9, 2, 16), (14, 9, 3, 16), (14, 9, 4, 16), (14, 9, 5, 16),
   (14, 9, 6, 16), (14, 9, 7, 16), (14, 9, 8, 12), (14, 10, 0, 12), (14, 10, 1, 12),
   (14, 10, 2, 12), (14, 10, 3, 12), (14, 10, 4, 12), (14, 10, 5, 12), (14, 10, 6, 12),
   (14, 10, 7, 12), (14, 10, 8, 12), (14, 10, 9, 8), (14, 11, 0, 8), (14, 11, 1, 8),
   (14, 11, 2, 8), (14, 11, 3, 8), (14, 11, 4, 8), (14, 11, 5, 8), (14, 11, 6, 8), (14, 11, 7, 8),
   (14, 11, 8, 8), (14, 11, 9, 7), (14, 11, 10, 4), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 2), (14, 12, 10, 2), (14, 12, 11, 0)]

theorem tableRppW_14_3_4_pass :
    ∀ e ∈ tableRppW_14_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_14_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 27), (14, 2, 1, 16), (14, 3, 0, 29), (14, 3, 1, 29), (14, 3, 2, 19),
   (14, 4, 0, 28), (14, 4, 1, 28), (14, 4, 2, 28), (14, 4, 3, 21), (14, 5, 0, 27), (14, 5, 1, 27),
   (14, 5, 2, 27), (14, 5, 3, 27), (14, 5, 4, 20), (14, 6, 0, 25), (14, 6, 1, 25), (14, 6, 2, 25),
   (14, 6, 3, 25), (14, 6, 4, 25), (14, 6, 5, 19), (14, 7, 0, 23), (14, 7, 1, 23), (14, 7, 2, 23),
   (14, 7, 3, 23), (14, 7, 4, 23), (14, 7, 5, 23), (14, 7, 6, 17), (14, 8, 0, 19), (14, 8, 1, 19),
   (14, 8, 2, 19), (14, 8, 3, 19), (14, 8, 4, 19), (14, 8, 5, 19), (14, 8, 6, 19), (14, 8, 7, 15),
   (14, 9, 0, 16), (14, 9, 1, 16), (14, 9, 2, 16), (14, 9, 3, 16), (14, 9, 4, 16), (14, 9, 5, 16),
   (14, 9, 6, 16), (14, 9, 7, 16), (14, 9, 8, 11), (14, 10, 0, 12), (14, 10, 1, 12),
   (14, 10, 2, 12), (14, 10, 3, 12), (14, 10, 4, 12), (14, 10, 5, 12), (14, 10, 6, 12),
   (14, 10, 7, 12), (14, 10, 8, 12), (14, 10, 9, 8), (14, 11, 0, 8), (14, 11, 1, 8),
   (14, 11, 2, 8), (14, 11, 3, 8), (14, 11, 4, 8), (14, 11, 5, 8), (14, 11, 6, 8), (14, 11, 7, 8),
   (14, 11, 8, 8), (14, 11, 9, 7), (14, 11, 10, 4), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 2), (14, 12, 10, 2), (14, 12, 11, 0)]

theorem tableRppW_14_7_8_pass :
    ∀ e ∈ tableRppW_14_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_14_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 27), (14, 2, 1, 16), (14, 3, 0, 28), (14, 3, 1, 28), (14, 3, 2, 19),
   (14, 4, 0, 28), (14, 4, 1, 28), (14, 4, 2, 28), (14, 4, 3, 20), (14, 5, 0, 27), (14, 5, 1, 27),
   (14, 5, 2, 27), (14, 5, 3, 27), (14, 5, 4, 20), (14, 6, 0, 25), (14, 6, 1, 25), (14, 6, 2, 25),
   (14, 6, 3, 25), (14, 6, 4, 25), (14, 6, 5, 19), (14, 7, 0, 22), (14, 7, 1, 22), (14, 7, 2, 22),
   (14, 7, 3, 22), (14, 7, 4, 22), (14, 7, 5, 22), (14, 7, 6, 17), (14, 8, 0, 19), (14, 8, 1, 19),
   (14, 8, 2, 19), (14, 8, 3, 19), (14, 8, 4, 19), (14, 8, 5, 19), (14, 8, 6, 19), (14, 8, 7, 14),
   (14, 9, 0, 16), (14, 9, 1, 16), (14, 9, 2, 16), (14, 9, 3, 16), (14, 9, 4, 16), (14, 9, 5, 16),
   (14, 9, 6, 16), (14, 9, 7, 16), (14, 9, 8, 11), (14, 10, 0, 12), (14, 10, 1, 12),
   (14, 10, 2, 12), (14, 10, 3, 12), (14, 10, 4, 12), (14, 10, 5, 12), (14, 10, 6, 12),
   (14, 10, 7, 12), (14, 10, 8, 12), (14, 10, 9, 8), (14, 11, 0, 8), (14, 11, 1, 8),
   (14, 11, 2, 8), (14, 11, 3, 8), (14, 11, 4, 8), (14, 11, 5, 8), (14, 11, 6, 8), (14, 11, 7, 8),
   (14, 11, 8, 8), (14, 11, 9, 7), (14, 11, 10, 4), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 2), (14, 12, 10, 1), (14, 12, 11, 0)]

theorem tableRppW_14_1_1_pass :
    ∀ e ∈ tableRppW_14_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_14_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 27), (14, 2, 1, 16), (14, 3, 0, 28), (14, 3, 1, 28), (14, 3, 2, 19),
   (14, 4, 0, 28), (14, 4, 1, 28), (14, 4, 2, 28), (14, 4, 3, 20), (14, 5, 0, 27), (14, 5, 1, 27),
   (14, 5, 2, 27), (14, 5, 3, 27), (14, 5, 4, 20), (14, 6, 0, 25), (14, 6, 1, 25), (14, 6, 2, 25),
   (14, 6, 3, 25), (14, 6, 4, 25), (14, 6, 5, 19), (14, 7, 0, 22), (14, 7, 1, 22), (14, 7, 2, 22),
   (14, 7, 3, 22), (14, 7, 4, 22), (14, 7, 5, 22), (14, 7, 6, 17), (14, 8, 0, 19), (14, 8, 1, 19),
   (14, 8, 2, 19), (14, 8, 3, 19), (14, 8, 4, 19), (14, 8, 5, 19), (14, 8, 6, 19), (14, 8, 7, 14),
   (14, 9, 0, 15), (14, 9, 1, 15), (14, 9, 2, 15), (14, 9, 3, 15), (14, 9, 4, 15), (14, 9, 5, 15),
   (14, 9, 6, 15), (14, 9, 7, 15), (14, 9, 8, 11), (14, 10, 0, 12), (14, 10, 1, 12),
   (14, 10, 2, 12), (14, 10, 3, 12), (14, 10, 4, 12), (14, 10, 5, 12), (14, 10, 6, 12),
   (14, 10, 7, 12), (14, 10, 8, 12), (14, 10, 9, 7), (14, 11, 0, 8), (14, 11, 1, 8),
   (14, 11, 2, 8), (14, 11, 3, 8), (14, 11, 4, 8), (14, 11, 5, 8), (14, 11, 6, 8), (14, 11, 7, 8),
   (14, 11, 8, 8), (14, 11, 9, 6), (14, 11, 10, 4), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 2), (14, 12, 10, 1), (14, 12, 11, 0)]

theorem tableRppW_14_9_8_pass :
    ∀ e ∈ tableRppW_14_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_14_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 27), (14, 2, 1, 16), (14, 3, 0, 28), (14, 3, 1, 28), (14, 3, 2, 19),
   (14, 4, 0, 28), (14, 4, 1, 28), (14, 4, 2, 28), (14, 4, 3, 20), (14, 5, 0, 27), (14, 5, 1, 27),
   (14, 5, 2, 27), (14, 5, 3, 27), (14, 5, 4, 20), (14, 6, 0, 25), (14, 6, 1, 25), (14, 6, 2, 25),
   (14, 6, 3, 25), (14, 6, 4, 25), (14, 6, 5, 19), (14, 7, 0, 22), (14, 7, 1, 22), (14, 7, 2, 22),
   (14, 7, 3, 22), (14, 7, 4, 22), (14, 7, 5, 22), (14, 7, 6, 17), (14, 8, 0, 19), (14, 8, 1, 19),
   (14, 8, 2, 19), (14, 8, 3, 19), (14, 8, 4, 19), (14, 8, 5, 19), (14, 8, 6, 19), (14, 8, 7, 14),
   (14, 9, 0, 15), (14, 9, 1, 15), (14, 9, 2, 15), (14, 9, 3, 15), (14, 9, 4, 15), (14, 9, 5, 15),
   (14, 9, 6, 15), (14, 9, 7, 15), (14, 9, 8, 11), (14, 10, 0, 12), (14, 10, 1, 12),
   (14, 10, 2, 12), (14, 10, 3, 12), (14, 10, 4, 12), (14, 10, 5, 12), (14, 10, 6, 12),
   (14, 10, 7, 12), (14, 10, 8, 12), (14, 10, 9, 7), (14, 11, 0, 8), (14, 11, 1, 8),
   (14, 11, 2, 8), (14, 11, 3, 8), (14, 11, 4, 8), (14, 11, 5, 8), (14, 11, 6, 8), (14, 11, 7, 8),
   (14, 11, 8, 8), (14, 11, 9, 6), (14, 11, 10, 4), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 2), (14, 12, 10, 1), (14, 12, 11, 0)]

theorem tableRppW_14_5_4_pass :
    ∀ e ∈ tableRppW_14_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_14_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 28), (14, 3, 1, 28), (14, 3, 2, 18),
   (14, 4, 0, 28), (14, 4, 1, 28), (14, 4, 2, 28), (14, 4, 3, 20), (14, 5, 0, 26), (14, 5, 1, 26),
   (14, 5, 2, 26), (14, 5, 3, 26), (14, 5, 4, 20), (14, 6, 0, 24), (14, 6, 1, 24), (14, 6, 2, 24),
   (14, 6, 3, 24), (14, 6, 4, 24), (14, 6, 5, 18), (14, 7, 0, 22), (14, 7, 1, 22), (14, 7, 2, 22),
   (14, 7, 3, 22), (14, 7, 4, 22), (14, 7, 5, 22), (14, 7, 6, 16), (14, 8, 0, 19), (14, 8, 1, 19),
   (14, 8, 2, 19), (14, 8, 3, 19), (14, 8, 4, 19), (14, 8, 5, 19), (14, 8, 6, 19), (14, 8, 7, 14),
   (14, 9, 0, 15), (14, 9, 1, 15), (14, 9, 2, 15), (14, 9, 3, 15), (14, 9, 4, 15), (14, 9, 5, 15),
   (14, 9, 6, 15), (14, 9, 7, 15), (14, 9, 8, 11), (14, 10, 0, 11), (14, 10, 1, 11),
   (14, 10, 2, 11), (14, 10, 3, 11), (14, 10, 4, 11), (14, 10, 5, 11), (14, 10, 6, 11),
   (14, 10, 7, 11), (14, 10, 8, 11), (14, 10, 9, 7), (14, 11, 0, 8), (14, 11, 1, 8),
   (14, 11, 2, 8), (14, 11, 3, 8), (14, 11, 4, 8), (14, 11, 5, 8), (14, 11, 6, 8), (14, 11, 7, 8),
   (14, 11, 8, 8), (14, 11, 9, 6), (14, 11, 10, 3), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 2), (14, 12, 10, 1), (14, 12, 11, 0)]

theorem tableRppW_14_11_8_pass :
    ∀ e ∈ tableRppW_14_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_14_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 28), (14, 3, 1, 28), (14, 3, 2, 18),
   (14, 4, 0, 27), (14, 4, 1, 27), (14, 4, 2, 27), (14, 4, 3, 20), (14, 5, 0, 26), (14, 5, 1, 26),
   (14, 5, 2, 26), (14, 5, 3, 26), (14, 5, 4, 19), (14, 6, 0, 24), (14, 6, 1, 24), (14, 6, 2, 24),
   (14, 6, 3, 24), (14, 6, 4, 24), (14, 6, 5, 18), (14, 7, 0, 22), (14, 7, 1, 22), (14, 7, 2, 22),
   (14, 7, 3, 22), (14, 7, 4, 22), (14, 7, 5, 22), (14, 7, 6, 16), (14, 8, 0, 18), (14, 8, 1, 18),
   (14, 8, 2, 18), (14, 8, 3, 18), (14, 8, 4, 18), (14, 8, 5, 18), (14, 8, 6, 18), (14, 8, 7, 14),
   (14, 9, 0, 15), (14, 9, 1, 15), (14, 9, 2, 15), (14, 9, 3, 15), (14, 9, 4, 15), (14, 9, 5, 15),
   (14, 9, 6, 15), (14, 9, 7, 15), (14, 9, 8, 10), (14, 10, 0, 11), (14, 10, 1, 11),
   (14, 10, 2, 11), (14, 10, 3, 11), (14, 10, 4, 11), (14, 10, 5, 11), (14, 10, 6, 11),
   (14, 10, 7, 11), (14, 10, 8, 11), (14, 10, 9, 7), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 6), (14, 11, 10, 3), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 2), (14, 12, 10, 1)]

theorem tableRppW_14_3_2_pass :
    ∀ e ∈ tableRppW_14_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_14_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 27), (14, 4, 1, 27), (14, 4, 2, 27), (14, 4, 3, 19), (14, 5, 0, 26), (14, 5, 1, 26),
   (14, 5, 2, 26), (14, 5, 3, 26), (14, 5, 4, 19), (14, 6, 0, 24), (14, 6, 1, 24), (14, 6, 2, 24),
   (14, 6, 3, 24), (14, 6, 4, 24), (14, 6, 5, 18), (14, 7, 0, 21), (14, 7, 1, 21), (14, 7, 2, 21),
   (14, 7, 3, 21), (14, 7, 4, 21), (14, 7, 5, 21), (14, 7, 6, 16), (14, 8, 0, 18), (14, 8, 1, 18),
   (14, 8, 2, 18), (14, 8, 3, 18), (14, 8, 4, 18), (14, 8, 5, 18), (14, 8, 6, 18), (14, 8, 7, 13),
   (14, 9, 0, 15), (14, 9, 1, 15), (14, 9, 2, 15), (14, 9, 3, 15), (14, 9, 4, 15), (14, 9, 5, 15),
   (14, 9, 6, 15), (14, 9, 7, 15), (14, 9, 8, 10), (14, 10, 0, 11), (14, 10, 1, 11),
   (14, 10, 2, 11), (14, 10, 3, 11), (14, 10, 4, 11), (14, 10, 5, 11), (14, 10, 6, 11),
   (14, 10, 7, 11), (14, 10, 8, 11), (14, 10, 9, 7), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 6), (14, 11, 10, 3), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 1), (14, 12, 10, 1)]

theorem tableRppW_14_13_8_pass :
    ∀ e ∈ tableRppW_14_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_14_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 27), (14, 4, 1, 27), (14, 4, 2, 27), (14, 4, 3, 19), (14, 5, 0, 26), (14, 5, 1, 26),
   (14, 5, 2, 26), (14, 5, 3, 26), (14, 5, 4, 19), (14, 6, 0, 24), (14, 6, 1, 24), (14, 6, 2, 24),
   (14, 6, 3, 24), (14, 6, 4, 24), (14, 6, 5, 18), (14, 7, 0, 21), (14, 7, 1, 21), (14, 7, 2, 21),
   (14, 7, 3, 21), (14, 7, 4, 21), (14, 7, 5, 21), (14, 7, 6, 16), (14, 8, 0, 18), (14, 8, 1, 18),
   (14, 8, 2, 18), (14, 8, 3, 18), (14, 8, 4, 18), (14, 8, 5, 18), (14, 8, 6, 18), (14, 8, 7, 13),
   (14, 9, 0, 15), (14, 9, 1, 15), (14, 9, 2, 15), (14, 9, 3, 15), (14, 9, 4, 15), (14, 9, 5, 15),
   (14, 9, 6, 15), (14, 9, 7, 15), (14, 9, 8, 10), (14, 10, 0, 11), (14, 10, 1, 11),
   (14, 10, 2, 11), (14, 10, 3, 11), (14, 10, 4, 11), (14, 10, 5, 11), (14, 10, 6, 11),
   (14, 10, 7, 11), (14, 10, 8, 11), (14, 10, 9, 7), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 6), (14, 11, 10, 3), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 1), (14, 12, 10, 1)]

theorem tableRppW_14_7_4_pass :
    ∀ e ∈ tableRppW_14_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_14_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 27), (14, 4, 1, 27), (14, 4, 2, 27), (14, 4, 3, 19), (14, 5, 0, 26), (14, 5, 1, 26),
   (14, 5, 2, 26), (14, 5, 3, 26), (14, 5, 4, 19), (14, 6, 0, 24), (14, 6, 1, 24), (14, 6, 2, 24),
   (14, 6, 3, 24), (14, 6, 4, 24), (14, 6, 5, 18), (14, 7, 0, 21), (14, 7, 1, 21), (14, 7, 2, 21),
   (14, 7, 3, 21), (14, 7, 4, 21), (14, 7, 5, 21), (14, 7, 6, 16), (14, 8, 0, 18), (14, 8, 1, 18),
   (14, 8, 2, 18), (14, 8, 3, 18), (14, 8, 4, 18), (14, 8, 5, 18), (14, 8, 6, 18), (14, 8, 7, 13),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 10), (14, 10, 0, 11), (14, 10, 1, 11),
   (14, 10, 2, 11), (14, 10, 3, 11), (14, 10, 4, 11), (14, 10, 5, 11), (14, 10, 6, 11),
   (14, 10, 7, 11), (14, 10, 8, 11), (14, 10, 9, 6), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 6), (14, 11, 10, 3), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 1), (14, 12, 10, 1)]

theorem tableRppW_14_15_8_pass :
    ∀ e ∈ tableRppW_14_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_14_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 27), (14, 4, 1, 27), (14, 4, 2, 27), (14, 4, 3, 19), (14, 5, 0, 26), (14, 5, 1, 26),
   (14, 5, 2, 26), (14, 5, 3, 26), (14, 5, 4, 19), (14, 6, 0, 24), (14, 6, 1, 24), (14, 6, 2, 24),
   (14, 6, 3, 24), (14, 6, 4, 24), (14, 6, 5, 18), (14, 7, 0, 21), (14, 7, 1, 21), (14, 7, 2, 21),
   (14, 7, 3, 21), (14, 7, 4, 21), (14, 7, 5, 21), (14, 7, 6, 16), (14, 8, 0, 18), (14, 8, 1, 18),
   (14, 8, 2, 18), (14, 8, 3, 18), (14, 8, 4, 18), (14, 8, 5, 18), (14, 8, 6, 18), (14, 8, 7, 13),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 10), (14, 10, 0, 11), (14, 10, 1, 11),
   (14, 10, 2, 11), (14, 10, 3, 11), (14, 10, 4, 11), (14, 10, 5, 11), (14, 10, 6, 11),
   (14, 10, 7, 11), (14, 10, 8, 11), (14, 10, 9, 6), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 6), (14, 11, 10, 3), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_2_1_pass :
    ∀ e ∈ tableRppW_14_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_14_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 27), (14, 4, 1, 27), (14, 4, 2, 27), (14, 4, 3, 19), (14, 5, 0, 25), (14, 5, 1, 25),
   (14, 5, 2, 25), (14, 5, 3, 25), (14, 5, 4, 19), (14, 6, 0, 23), (14, 6, 1, 23), (14, 6, 2, 23),
   (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17), (14, 7, 0, 21), (14, 7, 1, 21), (14, 7, 2, 21),
   (14, 7, 3, 21), (14, 7, 4, 21), (14, 7, 5, 21), (14, 7, 6, 15), (14, 8, 0, 18), (14, 8, 1, 18),
   (14, 8, 2, 18), (14, 8, 3, 18), (14, 8, 4, 18), (14, 8, 5, 18), (14, 8, 6, 18), (14, 8, 7, 13),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 10), (14, 10, 0, 11), (14, 10, 1, 11),
   (14, 10, 2, 11), (14, 10, 3, 11), (14, 10, 4, 11), (14, 10, 5, 11), (14, 10, 6, 11),
   (14, 10, 7, 11), (14, 10, 8, 11), (14, 10, 9, 6), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 5), (14, 11, 10, 3), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_17_8_pass :
    ∀ e ∈ tableRppW_14_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_14_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 27), (14, 4, 1, 27), (14, 4, 2, 27), (14, 4, 3, 19), (14, 5, 0, 25), (14, 5, 1, 25),
   (14, 5, 2, 25), (14, 5, 3, 25), (14, 5, 4, 19), (14, 6, 0, 23), (14, 6, 1, 23), (14, 6, 2, 23),
   (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17), (14, 7, 0, 21), (14, 7, 1, 21), (14, 7, 2, 21),
   (14, 7, 3, 21), (14, 7, 4, 21), (14, 7, 5, 21), (14, 7, 6, 15), (14, 8, 0, 18), (14, 8, 1, 18),
   (14, 8, 2, 18), (14, 8, 3, 18), (14, 8, 4, 18), (14, 8, 5, 18), (14, 8, 6, 18), (14, 8, 7, 13),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 10), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 6), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 2),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_9_4_pass :
    ∀ e ∈ tableRppW_14_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_14_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 25), (14, 5, 1, 25),
   (14, 5, 2, 25), (14, 5, 3, 25), (14, 5, 4, 18), (14, 6, 0, 23), (14, 6, 1, 23), (14, 6, 2, 23),
   (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17), (14, 7, 0, 21), (14, 7, 1, 21), (14, 7, 2, 21),
   (14, 7, 3, 21), (14, 7, 4, 21), (14, 7, 5, 21), (14, 7, 6, 15), (14, 8, 0, 17), (14, 8, 1, 17),
   (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17), (14, 8, 6, 17), (14, 8, 7, 13),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 9), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 6), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 1),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_19_8_pass :
    ∀ e ∈ tableRppW_14_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_14_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 25), (14, 5, 1, 25),
   (14, 5, 2, 25), (14, 5, 3, 25), (14, 5, 4, 18), (14, 6, 0, 23), (14, 6, 1, 23), (14, 6, 2, 23),
   (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17), (14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20),
   (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20), (14, 7, 6, 15), (14, 8, 0, 17), (14, 8, 1, 17),
   (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17), (14, 8, 6, 17), (14, 8, 7, 12),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 9), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 6), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 1),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_5_2_pass :
    ∀ e ∈ tableRppW_14_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_14_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 25), (14, 5, 1, 25),
   (14, 5, 2, 25), (14, 5, 3, 25), (14, 5, 4, 18), (14, 6, 0, 23), (14, 6, 1, 23), (14, 6, 2, 23),
   (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17), (14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20),
   (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20), (14, 7, 6, 15), (14, 8, 0, 17), (14, 8, 1, 17),
   (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17), (14, 8, 6, 17), (14, 8, 7, 12),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 9), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 6), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 1),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_21_8_pass :
    ∀ e ∈ tableRppW_14_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_14_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 25), (14, 5, 1, 25),
   (14, 5, 2, 25), (14, 5, 3, 25), (14, 5, 4, 18), (14, 6, 0, 23), (14, 6, 1, 23), (14, 6, 2, 23),
   (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17), (14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20),
   (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20), (14, 7, 6, 15), (14, 8, 0, 17), (14, 8, 1, 17),
   (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17), (14, 8, 6, 17), (14, 8, 7, 12),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 9), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 6), (14, 11, 0, 7), (14, 11, 1, 7),
   (14, 11, 2, 7), (14, 11, 3, 7), (14, 11, 4, 7), (14, 11, 5, 7), (14, 11, 6, 7), (14, 11, 7, 7),
   (14, 11, 8, 7), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 1),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_11_4_pass :
    ∀ e ∈ tableRppW_14_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_14_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 25), (14, 5, 1, 25),
   (14, 5, 2, 25), (14, 5, 3, 25), (14, 5, 4, 18), (14, 6, 0, 23), (14, 6, 1, 23), (14, 6, 2, 23),
   (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17), (14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20),
   (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20), (14, 7, 6, 15), (14, 8, 0, 17), (14, 8, 1, 17),
   (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17), (14, 8, 6, 17), (14, 8, 7, 12),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 9), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 6), (14, 11, 0, 6), (14, 11, 1, 6),
   (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6), (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6),
   (14, 11, 8, 6), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 1),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_23_8_pass :
    ∀ e ∈ tableRppW_14_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_14_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 25), (14, 5, 1, 25),
   (14, 5, 2, 25), (14, 5, 3, 25), (14, 5, 4, 18), (14, 6, 0, 23), (14, 6, 1, 23), (14, 6, 2, 23),
   (14, 6, 3, 23), (14, 6, 4, 23), (14, 6, 5, 17), (14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20),
   (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20), (14, 7, 6, 15), (14, 8, 0, 17), (14, 8, 1, 17),
   (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17), (14, 8, 6, 17), (14, 8, 7, 12),
   (14, 9, 0, 14), (14, 9, 1, 14), (14, 9, 2, 14), (14, 9, 3, 14), (14, 9, 4, 14), (14, 9, 5, 14),
   (14, 9, 6, 14), (14, 9, 7, 14), (14, 9, 8, 9), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 6), (14, 11, 0, 6), (14, 11, 1, 6),
   (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6), (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6),
   (14, 11, 8, 6), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 2), (14, 12, 8, 1),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_3_1_pass :
    ∀ e ∈ tableRppW_14_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_14_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20),
   (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20), (14, 7, 6, 14), (14, 8, 0, 17), (14, 8, 1, 17),
   (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17), (14, 8, 6, 17), (14, 8, 7, 12),
   (14, 9, 0, 13), (14, 9, 1, 13), (14, 9, 2, 13), (14, 9, 3, 13), (14, 9, 4, 13), (14, 9, 5, 13),
   (14, 9, 6, 13), (14, 9, 7, 13), (14, 9, 8, 9), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 5), (14, 11, 0, 6), (14, 11, 1, 6),
   (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6), (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6),
   (14, 11, 8, 6), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 1), (14, 12, 8, 1),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_13_4_pass :
    ∀ e ∈ tableRppW_14_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_14_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20),
   (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20), (14, 7, 6, 14), (14, 8, 0, 17), (14, 8, 1, 17),
   (14, 8, 2, 17), (14, 8, 3, 17), (14, 8, 4, 17), (14, 8, 5, 17), (14, 8, 6, 17), (14, 8, 7, 12),
   (14, 9, 0, 13), (14, 9, 1, 13), (14, 9, 2, 13), (14, 9, 3, 13), (14, 9, 4, 13), (14, 9, 5, 13),
   (14, 9, 6, 13), (14, 9, 7, 13), (14, 9, 8, 9), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 5), (14, 11, 0, 6), (14, 11, 1, 6),
   (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6), (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6),
   (14, 11, 8, 6), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 1), (14, 12, 8, 1),
   (14, 12, 9, 1), (14, 12, 10, 0)]

theorem tableRppW_14_7_2_pass :
    ∀ e ∈ tableRppW_14_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_14_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 20), (14, 7, 1, 20), (14, 7, 2, 20),
   (14, 7, 3, 20), (14, 7, 4, 20), (14, 7, 5, 20), (14, 7, 6, 14), (14, 8, 0, 16), (14, 8, 1, 16),
   (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16), (14, 8, 5, 16), (14, 8, 6, 16), (14, 8, 7, 12),
   (14, 9, 0, 13), (14, 9, 1, 13), (14, 9, 2, 13), (14, 9, 3, 13), (14, 9, 4, 13), (14, 9, 5, 13),
   (14, 9, 6, 13), (14, 9, 7, 13), (14, 9, 8, 8), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 5), (14, 11, 0, 6), (14, 11, 1, 6),
   (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6), (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6),
   (14, 11, 8, 6), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 2), (14, 12, 7, 1), (14, 12, 8, 1),
   (14, 12, 9, 0), (14, 12, 10, 0)]

theorem tableRppW_14_15_4_pass :
    ∀ e ∈ tableRppW_14_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_14_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 19), (14, 7, 1, 19), (14, 7, 2, 19),
   (14, 7, 3, 19), (14, 7, 4, 19), (14, 7, 5, 19), (14, 7, 6, 14), (14, 8, 0, 16), (14, 8, 1, 16),
   (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16), (14, 8, 5, 16), (14, 8, 6, 16), (14, 8, 7, 11),
   (14, 9, 0, 13), (14, 9, 1, 13), (14, 9, 2, 13), (14, 9, 3, 13), (14, 9, 4, 13), (14, 9, 5, 13),
   (14, 9, 6, 13), (14, 9, 7, 13), (14, 9, 8, 8), (14, 10, 0, 10), (14, 10, 1, 10),
   (14, 10, 2, 10), (14, 10, 3, 10), (14, 10, 4, 10), (14, 10, 5, 10), (14, 10, 6, 10),
   (14, 10, 7, 10), (14, 10, 8, 10), (14, 10, 9, 5), (14, 11, 0, 6), (14, 11, 1, 6),
   (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6), (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6),
   (14, 11, 8, 6), (14, 11, 9, 5), (14, 11, 10, 2), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2),
   (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2), (14, 12, 6, 1), (14, 12, 7, 1), (14, 12, 8, 1),
   (14, 12, 9, 0), (14, 12, 10, 0)]

theorem tableRppW_14_4_1_pass :
    ∀ e ∈ tableRppW_14_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 9/2`, `M = 64`. -/
def tableRppW_14_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 19), (14, 7, 1, 19), (14, 7, 2, 19),
   (14, 7, 3, 19), (14, 7, 4, 19), (14, 7, 5, 19), (14, 7, 6, 14), (14, 8, 0, 16), (14, 8, 1, 16),
   (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16), (14, 8, 5, 16), (14, 8, 6, 16), (14, 8, 7, 11),
   (14, 9, 0, 13), (14, 9, 1, 13), (14, 9, 2, 13), (14, 9, 3, 13), (14, 9, 4, 13), (14, 9, 5, 13),
   (14, 9, 6, 13), (14, 9, 7, 13), (14, 9, 8, 8), (14, 10, 0, 9), (14, 10, 1, 9), (14, 10, 2, 9),
   (14, 10, 3, 9), (14, 10, 4, 9), (14, 10, 5, 9), (14, 10, 6, 9), (14, 10, 7, 9), (14, 10, 8, 9),
   (14, 10, 9, 5), (14, 11, 0, 6), (14, 11, 1, 6), (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6),
   (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6), (14, 11, 8, 6), (14, 11, 9, 4), (14, 11, 10, 1),
   (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2), (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 2),
   (14, 12, 6, 1), (14, 12, 7, 1), (14, 12, 8, 1), (14, 12, 9, 0), (14, 12, 10, 0)]

theorem tableRppW_14_9_2_pass :
    ∀ e ∈ tableRppW_14_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 5/1`, `M = 64`. -/
def tableRppW_14_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 19), (14, 7, 1, 19), (14, 7, 2, 19),
   (14, 7, 3, 19), (14, 7, 4, 19), (14, 7, 5, 19), (14, 7, 6, 14), (14, 8, 0, 16), (14, 8, 1, 16),
   (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16), (14, 8, 5, 16), (14, 8, 6, 16), (14, 8, 7, 11),
   (14, 9, 0, 13), (14, 9, 1, 13), (14, 9, 2, 13), (14, 9, 3, 13), (14, 9, 4, 13), (14, 9, 5, 13),
   (14, 9, 6, 13), (14, 9, 7, 13), (14, 9, 8, 8), (14, 10, 0, 9), (14, 10, 1, 9), (14, 10, 2, 9),
   (14, 10, 3, 9), (14, 10, 4, 9), (14, 10, 5, 9), (14, 10, 6, 9), (14, 10, 7, 9), (14, 10, 8, 9),
   (14, 10, 9, 5), (14, 11, 0, 6), (14, 11, 1, 6), (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6),
   (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6), (14, 11, 8, 6), (14, 11, 9, 4), (14, 11, 10, 1),
   (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2), (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 1),
   (14, 12, 6, 1), (14, 12, 7, 1), (14, 12, 8, 1), (14, 12, 9, 0)]

theorem tableRppW_14_5_1_pass :
    ∀ e ∈ tableRppW_14_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 11/2`, `M = 64`. -/
def tableRppW_14_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 19), (14, 7, 1, 19), (14, 7, 2, 19),
   (14, 7, 3, 19), (14, 7, 4, 19), (14, 7, 5, 19), (14, 7, 6, 14), (14, 8, 0, 16), (14, 8, 1, 16),
   (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16), (14, 8, 5, 16), (14, 8, 6, 16), (14, 8, 7, 11),
   (14, 9, 0, 12), (14, 9, 1, 12), (14, 9, 2, 12), (14, 9, 3, 12), (14, 9, 4, 12), (14, 9, 5, 12),
   (14, 9, 6, 12), (14, 9, 7, 12), (14, 9, 8, 8), (14, 10, 0, 9), (14, 10, 1, 9), (14, 10, 2, 9),
   (14, 10, 3, 9), (14, 10, 4, 9), (14, 10, 5, 9), (14, 10, 6, 9), (14, 10, 7, 9), (14, 10, 8, 9),
   (14, 10, 9, 4), (14, 11, 0, 6), (14, 11, 1, 6), (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6),
   (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6), (14, 11, 8, 6), (14, 11, 9, 4), (14, 11, 10, 1),
   (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2), (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 1),
   (14, 12, 6, 1), (14, 12, 7, 1), (14, 12, 8, 1), (14, 12, 9, 0)]

theorem tableRppW_14_11_2_pass :
    ∀ e ∈ tableRppW_14_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 6/1`, `M = 64`. -/
def tableRppW_14_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 19), (14, 7, 1, 19), (14, 7, 2, 19),
   (14, 7, 3, 19), (14, 7, 4, 19), (14, 7, 5, 19), (14, 7, 6, 14), (14, 8, 0, 16), (14, 8, 1, 16),
   (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16), (14, 8, 5, 16), (14, 8, 6, 16), (14, 8, 7, 11),
   (14, 9, 0, 12), (14, 9, 1, 12), (14, 9, 2, 12), (14, 9, 3, 12), (14, 9, 4, 12), (14, 9, 5, 12),
   (14, 9, 6, 12), (14, 9, 7, 12), (14, 9, 8, 8), (14, 10, 0, 9), (14, 10, 1, 9), (14, 10, 2, 9),
   (14, 10, 3, 9), (14, 10, 4, 9), (14, 10, 5, 9), (14, 10, 6, 9), (14, 10, 7, 9), (14, 10, 8, 9),
   (14, 10, 9, 4), (14, 11, 0, 6), (14, 11, 1, 6), (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6),
   (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6), (14, 11, 8, 6), (14, 11, 9, 4), (14, 11, 10, 1),
   (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2), (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 1),
   (14, 12, 6, 1), (14, 12, 7, 1), (14, 12, 8, 1), (14, 12, 9, 0)]

theorem tableRppW_14_6_1_pass :
    ∀ e ∈ tableRppW_14_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 14`, `W_hi = 7/1`, `M = 64`. -/
def tableRppW_14_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 26), (14, 2, 1, 16), (14, 3, 0, 27), (14, 3, 1, 27), (14, 3, 2, 18),
   (14, 4, 0, 26), (14, 4, 1, 26), (14, 4, 2, 26), (14, 4, 3, 19), (14, 5, 0, 24), (14, 5, 1, 24),
   (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 18), (14, 6, 0, 22), (14, 6, 1, 22), (14, 6, 2, 22),
   (14, 6, 3, 22), (14, 6, 4, 22), (14, 6, 5, 16), (14, 7, 0, 19), (14, 7, 1, 19), (14, 7, 2, 19),
   (14, 7, 3, 19), (14, 7, 4, 19), (14, 7, 5, 19), (14, 7, 6, 14), (14, 8, 0, 16), (14, 8, 1, 16),
   (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16), (14, 8, 5, 16), (14, 8, 6, 16), (14, 8, 7, 11),
   (14, 9, 0, 12), (14, 9, 1, 12), (14, 9, 2, 12), (14, 9, 3, 12), (14, 9, 4, 12), (14, 9, 5, 12),
   (14, 9, 6, 12), (14, 9, 7, 12), (14, 9, 8, 8), (14, 10, 0, 9), (14, 10, 1, 9), (14, 10, 2, 9),
   (14, 10, 3, 9), (14, 10, 4, 9), (14, 10, 5, 9), (14, 10, 6, 9), (14, 10, 7, 9), (14, 10, 8, 9),
   (14, 10, 9, 4), (14, 11, 0, 6), (14, 11, 1, 6), (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6),
   (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6), (14, 11, 8, 6), (14, 11, 9, 4), (14, 11, 10, 1),
   (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2), (14, 12, 3, 2), (14, 12, 4, 2), (14, 12, 5, 1),
   (14, 12, 6, 1), (14, 12, 7, 1), (14, 12, 8, 1), (14, 12, 9, 0)]

theorem tableRppW_14_7_1_pass :
    ∀ e ∈ tableRppW_14_7_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_14_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 15`) -/

def certRowsW_15_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 32), (15, 4, 1, 32), (15, 4, 2, 32), (15, 5, 4, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_5_8_c0_pass :
    ∀ e ∈ certRowsW_15_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_15_5_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 27), (15, 7, 1, 27), (15, 7, 2, 27), (15, 7, 3, 27), (15, 7, 4, 27), (15, 7, 5, 27),
   (15, 8, 0, 24), (15, 8, 1, 24), (15, 8, 2, 24), (15, 8, 3, 24), (15, 8, 4, 24), (15, 8, 5, 24),
   (15, 8, 6, 24), (15, 8, 7, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_5_8_c1_pass :
    ∀ e ∈ certRowsW_15_5_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_8_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_15_5_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 8, 16), (15, 10, 0, 17), (15, 10, 1, 17), (15, 10, 2, 17), (15, 10, 3, 17),
   (15, 10, 4, 17), (15, 10, 5, 17), (15, 10, 6, 17), (15, 10, 7, 17), (15, 10, 8, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_5_8_c2_pass :
    ∀ e ∈ certRowsW_15_5_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_8_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_15_5_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 13), (15, 11, 1, 13), (15, 11, 2, 13), (15, 11, 3, 13), (15, 11, 4, 13),
   (15, 11, 5, 13), (15, 11, 6, 13), (15, 11, 7, 13), (15, 11, 8, 13), (15, 11, 9, 13),
   (15, 11, 10, 9), (15, 12, 11, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_5_8_c3_pass :
    ∀ e ∈ certRowsW_15_5_8_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_8_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_15_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 31), (15, 5, 1, 31), (15, 5, 2, 31), (15, 5, 3, 31), (15, 6, 5, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_3_4_c0_pass :
    ∀ e ∈ certRowsW_15_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_15_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 9), (15, 12, 1, 9), (15, 12, 2, 9), (15, 12, 3, 9), (15, 12, 4, 9), (15, 12, 5, 9),
   (15, 12, 6, 9), (15, 12, 7, 9), (15, 12, 8, 9), (15, 12, 9, 9), (15, 13, 12, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_3_4_c1_pass :
    ∀ e ∈ certRowsW_15_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_15_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 29), (15, 6, 1, 29), (15, 6, 2, 29), (15, 6, 3, 29), (15, 6, 4, 29), (15, 7, 6, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_7_8_c0_pass :
    ∀ e ∈ certRowsW_15_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_15_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 11, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_7_8_c1_pass :
    ∀ e ∈ certRowsW_15_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_15_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 31), (15, 3, 1, 31), (15, 4, 3, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_1_1_c0_pass :
    ∀ e ∈ certRowsW_15_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_15_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 20), (15, 9, 1, 20), (15, 9, 2, 20), (15, 9, 3, 20), (15, 9, 4, 20), (15, 9, 5, 20),
   (15, 9, 6, 20), (15, 9, 7, 20), (15, 10, 9, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_1_1_c1_pass :
    ∀ e ∈ certRowsW_15_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_15_1_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 10, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_1_1_c2_pass :
    ∀ e ∈ certRowsW_15_1_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_1_1_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_15_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 2, 0, 29), (15, 3, 2, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_9_8_c0_pass :
    ∀ e ∈ certRowsW_15_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_15_9_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 16), (15, 10, 1, 16), (15, 10, 2, 16), (15, 10, 3, 16), (15, 10, 4, 16),
   (15, 10, 5, 16), (15, 10, 6, 16), (15, 10, 7, 16), (15, 10, 8, 16), (15, 11, 10, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_9_8_c1_pass :
    ∀ e ∈ certRowsW_15_9_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_8_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_15_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 31), (15, 4, 1, 31), (15, 4, 2, 31), (15, 5, 0, 30), (15, 5, 1, 30), (15, 5, 2, 30),
   (15, 5, 3, 30), (15, 5, 4, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_5_4_c0_pass :
    ∀ e ∈ certRowsW_15_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_15_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 5, 22), (15, 7, 0, 26), (15, 7, 1, 26), (15, 7, 2, 26), (15, 7, 3, 26), (15, 7, 4, 26),
   (15, 7, 5, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_5_4_c1_pass :
    ∀ e ∈ certRowsW_15_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_15_5_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 23), (15, 8, 1, 23), (15, 8, 2, 23), (15, 8, 3, 23), (15, 8, 4, 23), (15, 8, 5, 23),
   (15, 8, 6, 23), (15, 8, 7, 18), (15, 9, 8, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_5_4_c2_pass :
    ∀ e ∈ certRowsW_15_5_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_4_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_15_5_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 12), (15, 11, 1, 12), (15, 11, 2, 12), (15, 11, 3, 12), (15, 11, 4, 12),
   (15, 11, 5, 12), (15, 11, 6, 12), (15, 11, 7, 12), (15, 11, 8, 12), (15, 11, 9, 12),
   (15, 12, 11, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_5_4_c3_pass :
    ∀ e ∈ certRowsW_15_5_4_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_5_4_c3 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_15_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 8), (15, 12, 1, 8), (15, 12, 2, 8), (15, 12, 3, 8), (15, 12, 4, 8), (15, 12, 5, 8),
   (15, 12, 6, 8), (15, 12, 7, 8), (15, 12, 8, 8), (15, 12, 9, 8), (15, 13, 12, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_11_8_c0_pass :
    ∀ e ∈ certRowsW_15_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_15_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 28), (15, 6, 1, 28), (15, 6, 2, 28), (15, 6, 3, 28), (15, 6, 4, 28), (15, 7, 6, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_3_2_c0_pass :
    ∀ e ∈ certRowsW_15_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_15_3_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 10, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_3_2_c1_pass :
    ∀ e ∈ certRowsW_15_3_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_3_2_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_15_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 19), (15, 9, 1, 19), (15, 9, 2, 19), (15, 9, 3, 19), (15, 9, 4, 19), (15, 9, 5, 19),
   (15, 9, 6, 19), (15, 9, 7, 19), (15, 10, 9, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_13_8_c0_pass :
    ∀ e ∈ certRowsW_15_13_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_15_7_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 30), (15, 3, 1, 30), (15, 4, 3, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_7_4_c0_pass :
    ∀ e ∈ certRowsW_15_7_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 7 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_7_4_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((7 : ℚ) / 4) by norm_num] at h

def certRowsW_15_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 25), (15, 7, 1, 25), (15, 7, 2, 25), (15, 7, 3, 25), (15, 7, 4, 25), (15, 7, 5, 25),
   (15, 8, 0, 22), (15, 8, 1, 22), (15, 8, 2, 22), (15, 8, 3, 22), (15, 8, 4, 22), (15, 8, 5, 22),
   (15, 8, 6, 22), (15, 8, 7, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_8_c0_pass :
    ∀ e ∈ certRowsW_15_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 8, 14), (15, 13, 11, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_8_c1_pass :
    ∀ e ∈ certRowsW_15_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_15_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 30), (15, 4, 1, 30), (15, 4, 2, 30), (15, 5, 0, 29), (15, 5, 1, 29), (15, 5, 2, 29),
   (15, 5, 3, 29), (15, 5, 4, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_2_1_c0_pass :
    ∀ e ∈ certRowsW_15_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 5, 21), (15, 10, 0, 15), (15, 10, 1, 15), (15, 10, 2, 15), (15, 10, 3, 15),
   (15, 10, 4, 15), (15, 10, 5, 15), (15, 10, 6, 15), (15, 10, 7, 15), (15, 10, 8, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_2_1_c1_pass :
    ∀ e ∈ certRowsW_15_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_2_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 10, 7), (15, 12, 10, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_2_1_c2_pass :
    ∀ e ∈ certRowsW_15_2_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_2_1_c2 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_15_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 9, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_17_8_c0_pass :
    ∀ e ∈ certRowsW_15_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_15_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 27), (15, 6, 1, 27), (15, 6, 2, 27), (15, 6, 3, 27), (15, 6, 4, 27), (15, 7, 6, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_9_4_c0_pass :
    ∀ e ∈ certRowsW_15_9_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 11), (15, 11, 1, 11), (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11),
   (15, 11, 5, 11), (15, 11, 6, 11), (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11),
   (15, 12, 11, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_9_4_c1_pass :
    ∀ e ∈ certRowsW_15_9_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_15_21_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 10, 9, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_21_8_c0_pass :
    ∀ e ∈ certRowsW_15_21_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 21 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_21_8_c0 (by decide +kernel)
  rwa [show (((21 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((21 : ℚ) / 8) by norm_num] at h

def certRowsW_15_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 7), (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7),
   (15, 12, 6, 7), (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_11_4_c0_pass :
    ∀ e ∈ certRowsW_15_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_15_23_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24), (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24),
   (15, 8, 7, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_23_8_c0_pass :
    ∀ e ∈ certRowsW_15_23_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_23_8_c0 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_15_23_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 8, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_23_8_c1_pass :
    ∀ e ∈ certRowsW_15_23_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 23 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_23_8_c1 (by decide +kernel)
  rwa [show (((23 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((23 : ℚ) / 8) by norm_num] at h

def certRowsW_15_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 5, 0, 28), (15, 5, 1, 28), (15, 5, 2, 28),
   (15, 5, 3, 28), (15, 5, 4, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_3_1_c0_pass :
    ∀ e ∈ certRowsW_15_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_15_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 5, 20), (15, 8, 0, 21), (15, 8, 1, 21), (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21),
   (15, 8, 5, 21), (15, 8, 6, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_3_1_c1_pass :
    ∀ e ∈ certRowsW_15_3_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_15_3_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 8, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_3_1_c2_pass :
    ∀ e ∈ certRowsW_15_3_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_3_1_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_15_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 6, 0, 26), (15, 6, 1, 26), (15, 6, 2, 26), (15, 6, 3, 26), (15, 6, 4, 26), (15, 7, 6, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_13_4_c0_pass :
    ∀ e ∈ certRowsW_15_13_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 14), (15, 10, 1, 14), (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14),
   (15, 10, 5, 14), (15, 10, 6, 14), (15, 10, 7, 14), (15, 10, 8, 14), (15, 11, 10, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_13_4_c1_pass :
    ∀ e ∈ certRowsW_15_13_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_15_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 7, 2), (15, 13, 10, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_7_2_c0_pass :
    ∀ e ∈ certRowsW_15_7_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_15_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 23), (15, 7, 1, 23), (15, 7, 2, 23), (15, 7, 3, 23), (15, 7, 4, 23), (15, 7, 5, 23),
   (15, 8, 7, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_4_1_c0_pass :
    ∀ e ∈ certRowsW_15_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_15_4_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 17), (15, 9, 1, 17), (15, 9, 2, 17), (15, 9, 3, 17), (15, 9, 4, 17), (15, 9, 5, 17),
   (15, 9, 6, 17), (15, 9, 7, 17), (15, 10, 9, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_4_1_c1_pass :
    ∀ e ∈ certRowsW_15_4_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_4_1_c1 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_15_4_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 10), (15, 11, 1, 10), (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10),
   (15, 11, 5, 10), (15, 11, 6, 10), (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10),
   (15, 12, 10, 5), (15, 12, 11, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_4_1_c2_pass :
    ∀ e ∈ certRowsW_15_4_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_4_1_c2 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_15_4_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 11, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_4_1_c3_pass :
    ∀ e ∈ certRowsW_15_4_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_4_1_c3 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_15_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 8, 0, 20), (15, 8, 1, 20), (15, 8, 2, 20), (15, 8, 3, 20), (15, 8, 4, 20), (15, 8, 5, 20),
   (15, 8, 6, 20), (15, 9, 8, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_9_2_c0_pass :
    ∀ e ∈ certRowsW_15_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_9_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_9_2_c1_pass :
    ∀ e ∈ certRowsW_15_9_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_9_2_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_15_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 10, 0, 13), (15, 10, 1, 13), (15, 10, 2, 13), (15, 10, 3, 13), (15, 10, 4, 13),
   (15, 10, 5, 13), (15, 10, 6, 13), (15, 10, 7, 13), (15, 10, 8, 13), (15, 11, 10, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_11_2_c0_pass :
    ∀ e ∈ certRowsW_15_11_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_15_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 5, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_11_2_c1_pass :
    ∀ e ∈ certRowsW_15_11_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_15_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 9, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_6_1_c0_pass :
    ∀ e ∈ certRowsW_15_6_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_15_15_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_2_c0_pass :
    ∀ e ∈ certRowsW_15_15_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 15 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20), (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28),
   (15, 4, 3, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_2_c1_pass :
    ∀ e ∈ certRowsW_15_15_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 15 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 5, 0, 27), (15, 5, 1, 27), (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25),
   (15, 6, 1, 25), (15, 6, 2, 25), (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_2_c2_pass :
    ∀ e ∈ certRowsW_15_15_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 15 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 7, 0, 22), (15, 7, 1, 22), (15, 7, 2, 22), (15, 7, 3, 22), (15, 7, 4, 22), (15, 7, 5, 22),
   (15, 7, 6, 17), (15, 8, 0, 19), (15, 8, 1, 19), (15, 8, 2, 19), (15, 8, 3, 19), (15, 8, 4, 19),
   (15, 8, 5, 19), (15, 8, 6, 19), (15, 8, 7, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_2_c3_pass :
    ∀ e ∈ certRowsW_15_15_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 15 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c3 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 9, 0, 16), (15, 9, 1, 16), (15, 9, 2, 16), (15, 9, 3, 16), (15, 9, 4, 16), (15, 9, 5, 16),
   (15, 9, 6, 16), (15, 9, 7, 16), (15, 9, 8, 11), (15, 10, 0, 12), (15, 10, 1, 12),
   (15, 10, 2, 12), (15, 10, 3, 12), (15, 10, 4, 12), (15, 10, 5, 12), (15, 10, 6, 12),
   (15, 10, 7, 12), (15, 10, 8, 12), (15, 10, 9, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_2_c4_pass :
    ∀ e ∈ certRowsW_15_15_2_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 15 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c4 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 11, 0, 9), (15, 11, 1, 9), (15, 11, 2, 9), (15, 11, 3, 9), (15, 11, 4, 9), (15, 11, 5, 9),
   (15, 11, 6, 9), (15, 11, 7, 9), (15, 11, 8, 9), (15, 11, 9, 9), (15, 11, 10, 4), (15, 12, 0, 6),
   (15, 12, 1, 6), (15, 12, 2, 6), (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6),
   (15, 12, 7, 6), (15, 12, 8, 6), (15, 12, 9, 6), (15, 12, 10, 4), (15, 12, 11, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_2_c5_pass :
    ∀ e ∈ certRowsW_15_15_2_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 15 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c5 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certRowsW_15_15_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 1),
   (15, 13, 6, 1), (15, 13, 7, 1), (15, 13, 8, 1), (15, 13, 9, 0), (15, 13, 10, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_15_15_2_c6_pass :
    ∀ e ∈ certRowsW_15_15_2_c6, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 15 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_15_15_2_c6 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((15 : ℚ) / 2) by norm_num] at h

def certTableW_15 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_15_5_8_c0),
  ((5 : ℚ) / 8, certRowsW_15_5_8_c1),
  ((5 : ℚ) / 8, certRowsW_15_5_8_c2),
  ((5 : ℚ) / 8, certRowsW_15_5_8_c3),
  ((3 : ℚ) / 4, certRowsW_15_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_15_3_4_c1),
  ((7 : ℚ) / 8, certRowsW_15_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_15_7_8_c1),
  ((1 : ℚ), certRowsW_15_1_1_c0),
  ((1 : ℚ), certRowsW_15_1_1_c1),
  ((1 : ℚ), certRowsW_15_1_1_c2),
  ((9 : ℚ) / 8, certRowsW_15_9_8_c0),
  ((9 : ℚ) / 8, certRowsW_15_9_8_c1),
  ((5 : ℚ) / 4, certRowsW_15_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_15_5_4_c1),
  ((5 : ℚ) / 4, certRowsW_15_5_4_c2),
  ((5 : ℚ) / 4, certRowsW_15_5_4_c3),
  ((11 : ℚ) / 8, certRowsW_15_11_8_c0),
  ((3 : ℚ) / 2, certRowsW_15_3_2_c0),
  ((3 : ℚ) / 2, certRowsW_15_3_2_c1),
  ((13 : ℚ) / 8, certRowsW_15_13_8_c0),
  ((7 : ℚ) / 4, certRowsW_15_7_4_c0),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_15_15_8_c1),
  ((2 : ℚ), certRowsW_15_2_1_c0),
  ((2 : ℚ), certRowsW_15_2_1_c1),
  ((2 : ℚ), certRowsW_15_2_1_c2),
  ((17 : ℚ) / 8, certRowsW_15_17_8_c0),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_15_9_4_c1),
  ((21 : ℚ) / 8, certRowsW_15_21_8_c0),
  ((11 : ℚ) / 4, certRowsW_15_11_4_c0),
  ((23 : ℚ) / 8, certRowsW_15_23_8_c0),
  ((23 : ℚ) / 8, certRowsW_15_23_8_c1),
  ((3 : ℚ), certRowsW_15_3_1_c0),
  ((3 : ℚ), certRowsW_15_3_1_c1),
  ((3 : ℚ), certRowsW_15_3_1_c2),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_15_13_4_c1),
  ((7 : ℚ) / 2, certRowsW_15_7_2_c0),
  ((4 : ℚ), certRowsW_15_4_1_c0),
  ((4 : ℚ), certRowsW_15_4_1_c1),
  ((4 : ℚ), certRowsW_15_4_1_c2),
  ((4 : ℚ), certRowsW_15_4_1_c3),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c0),
  ((9 : ℚ) / 2, certRowsW_15_9_2_c1),
  ((11 : ℚ) / 2, certRowsW_15_11_2_c0),
  ((11 : ℚ) / 2, certRowsW_15_11_2_c1),
  ((6 : ℚ), certRowsW_15_6_1_c0),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c0),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c1),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c2),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c3),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c4),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c5),
  ((15 : ℚ) / 2, certRowsW_15_15_2_c6)
]

theorem certTableW_15_pass :
    ∀ p ∈ certTableW_15, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_15_5_8_c0_pass e he
  · exact certRowsW_15_5_8_c1_pass e he
  · exact certRowsW_15_5_8_c2_pass e he
  · exact certRowsW_15_5_8_c3_pass e he
  · exact certRowsW_15_3_4_c0_pass e he
  · exact certRowsW_15_3_4_c1_pass e he
  · exact certRowsW_15_7_8_c0_pass e he
  · exact certRowsW_15_7_8_c1_pass e he
  · exact certRowsW_15_1_1_c0_pass e he
  · exact certRowsW_15_1_1_c1_pass e he
  · exact certRowsW_15_1_1_c2_pass e he
  · exact certRowsW_15_9_8_c0_pass e he
  · exact certRowsW_15_9_8_c1_pass e he
  · exact certRowsW_15_5_4_c0_pass e he
  · exact certRowsW_15_5_4_c1_pass e he
  · exact certRowsW_15_5_4_c2_pass e he
  · exact certRowsW_15_5_4_c3_pass e he
  · exact certRowsW_15_11_8_c0_pass e he
  · exact certRowsW_15_3_2_c0_pass e he
  · exact certRowsW_15_3_2_c1_pass e he
  · exact certRowsW_15_13_8_c0_pass e he
  · exact certRowsW_15_7_4_c0_pass e he
  · exact certRowsW_15_15_8_c0_pass e he
  · exact certRowsW_15_15_8_c1_pass e he
  · exact certRowsW_15_2_1_c0_pass e he
  · exact certRowsW_15_2_1_c1_pass e he
  · exact certRowsW_15_2_1_c2_pass e he
  · exact certRowsW_15_17_8_c0_pass e he
  · exact certRowsW_15_9_4_c0_pass e he
  · exact certRowsW_15_9_4_c1_pass e he
  · exact certRowsW_15_21_8_c0_pass e he
  · exact certRowsW_15_11_4_c0_pass e he
  · exact certRowsW_15_23_8_c0_pass e he
  · exact certRowsW_15_23_8_c1_pass e he
  · exact certRowsW_15_3_1_c0_pass e he
  · exact certRowsW_15_3_1_c1_pass e he
  · exact certRowsW_15_3_1_c2_pass e he
  · exact certRowsW_15_13_4_c0_pass e he
  · exact certRowsW_15_13_4_c1_pass e he
  · exact certRowsW_15_7_2_c0_pass e he
  · exact certRowsW_15_4_1_c0_pass e he
  · exact certRowsW_15_4_1_c1_pass e he
  · exact certRowsW_15_4_1_c2_pass e he
  · exact certRowsW_15_4_1_c3_pass e he
  · exact certRowsW_15_9_2_c0_pass e he
  · exact certRowsW_15_9_2_c1_pass e he
  · exact certRowsW_15_11_2_c0_pass e he
  · exact certRowsW_15_11_2_c1_pass e he
  · exact certRowsW_15_6_1_c0_pass e he
  · exact certRowsW_15_15_2_c0_pass e he
  · exact certRowsW_15_15_2_c1_pass e he
  · exact certRowsW_15_15_2_c2_pass e he
  · exact certRowsW_15_15_2_c3_pass e he
  · exact certRowsW_15_15_2_c4_pass e he
  · exact certRowsW_15_15_2_c5_pass e he
  · exact certRowsW_15_15_2_c6_pass e he

/-! ## Per-Slice Tables (`n = 15`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_15_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 29), (15, 2, 1, 17), (15, 3, 0, 31), (15, 3, 1, 31), (15, 3, 2, 21),
   (15, 4, 0, 32), (15, 4, 1, 32), (15, 4, 2, 32), (15, 4, 3, 23), (15, 5, 0, 31), (15, 5, 1, 31),
   (15, 5, 2, 31), (15, 5, 3, 31), (15, 5, 4, 24), (15, 6, 0, 29), (15, 6, 1, 29), (15, 6, 2, 29),
   (15, 6, 3, 29), (15, 6, 4, 29), (15, 6, 5, 23), (15, 7, 0, 27), (15, 7, 1, 27), (15, 7, 2, 27),
   (15, 7, 3, 27), (15, 7, 4, 27), (15, 7, 5, 27), (15, 7, 6, 21), (15, 8, 0, 24), (15, 8, 1, 24),
   (15, 8, 2, 24), (15, 8, 3, 24), (15, 8, 4, 24), (15, 8, 5, 24), (15, 8, 6, 24), (15, 8, 7, 19),
   (15, 9, 0, 20), (15, 9, 1, 20), (15, 9, 2, 20), (15, 9, 3, 20), (15, 9, 4, 20), (15, 9, 5, 20),
   (15, 9, 6, 20), (15, 9, 7, 20), (15, 9, 8, 16), (15, 10, 0, 17), (15, 10, 1, 17),
   (15, 10, 2, 17), (15, 10, 3, 17), (15, 10, 4, 17), (15, 10, 5, 17), (15, 10, 6, 17),
   (15, 10, 7, 17), (15, 10, 8, 17), (15, 10, 9, 12), (15, 11, 0, 13), (15, 11, 1, 13),
   (15, 11, 2, 13), (15, 11, 3, 13), (15, 11, 4, 13), (15, 11, 5, 13), (15, 11, 6, 13),
   (15, 11, 7, 13), (15, 11, 8, 13), (15, 11, 9, 13), (15, 11, 10, 9), (15, 12, 0, 9),
   (15, 12, 1, 9), (15, 12, 2, 9), (15, 12, 3, 9), (15, 12, 4, 9), (15, 12, 5, 9), (15, 12, 6, 9),
   (15, 12, 7, 9), (15, 12, 8, 9), (15, 12, 9, 9), (15, 12, 10, 7), (15, 12, 11, 5),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 2),
   (15, 13, 11, 2), (15, 13, 12, 1)]

theorem tableRppW_15_5_8_pass :
    ∀ e ∈ tableRppW_15_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_15_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 29), (15, 2, 1, 17), (15, 3, 0, 31), (15, 3, 1, 31), (15, 3, 2, 21),
   (15, 4, 0, 31), (15, 4, 1, 31), (15, 4, 2, 31), (15, 4, 3, 23), (15, 5, 0, 31), (15, 5, 1, 31),
   (15, 5, 2, 31), (15, 5, 3, 31), (15, 5, 4, 23), (15, 6, 0, 29), (15, 6, 1, 29), (15, 6, 2, 29),
   (15, 6, 3, 29), (15, 6, 4, 29), (15, 6, 5, 23), (15, 7, 0, 26), (15, 7, 1, 26), (15, 7, 2, 26),
   (15, 7, 3, 26), (15, 7, 4, 26), (15, 7, 5, 26), (15, 7, 6, 21), (15, 8, 0, 23), (15, 8, 1, 23),
   (15, 8, 2, 23), (15, 8, 3, 23), (15, 8, 4, 23), (15, 8, 5, 23), (15, 8, 6, 23), (15, 8, 7, 18),
   (15, 9, 0, 20), (15, 9, 1, 20), (15, 9, 2, 20), (15, 9, 3, 20), (15, 9, 4, 20), (15, 9, 5, 20),
   (15, 9, 6, 20), (15, 9, 7, 20), (15, 9, 8, 15), (15, 10, 0, 16), (15, 10, 1, 16),
   (15, 10, 2, 16), (15, 10, 3, 16), (15, 10, 4, 16), (15, 10, 5, 16), (15, 10, 6, 16),
   (15, 10, 7, 16), (15, 10, 8, 16), (15, 10, 9, 12), (15, 11, 0, 12), (15, 11, 1, 12),
   (15, 11, 2, 12), (15, 11, 3, 12), (15, 11, 4, 12), (15, 11, 5, 12), (15, 11, 6, 12),
   (15, 11, 7, 12), (15, 11, 8, 12), (15, 11, 9, 12), (15, 11, 10, 8), (15, 12, 0, 9),
   (15, 12, 1, 9), (15, 12, 2, 9), (15, 12, 3, 9), (15, 12, 4, 9), (15, 12, 5, 9), (15, 12, 6, 9),
   (15, 12, 7, 9), (15, 12, 8, 9), (15, 12, 9, 9), (15, 12, 10, 7), (15, 12, 11, 4),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 2),
   (15, 13, 11, 2), (15, 13, 12, 1)]

theorem tableRppW_15_3_4_pass :
    ∀ e ∈ tableRppW_15_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_15_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 29), (15, 2, 1, 17), (15, 3, 0, 31), (15, 3, 1, 31), (15, 3, 2, 21),
   (15, 4, 0, 31), (15, 4, 1, 31), (15, 4, 2, 31), (15, 4, 3, 23), (15, 5, 0, 30), (15, 5, 1, 30),
   (15, 5, 2, 30), (15, 5, 3, 30), (15, 5, 4, 23), (15, 6, 0, 29), (15, 6, 1, 29), (15, 6, 2, 29),
   (15, 6, 3, 29), (15, 6, 4, 29), (15, 6, 5, 22), (15, 7, 0, 26), (15, 7, 1, 26), (15, 7, 2, 26),
   (15, 7, 3, 26), (15, 7, 4, 26), (15, 7, 5, 26), (15, 7, 6, 21), (15, 8, 0, 23), (15, 8, 1, 23),
   (15, 8, 2, 23), (15, 8, 3, 23), (15, 8, 4, 23), (15, 8, 5, 23), (15, 8, 6, 23), (15, 8, 7, 18),
   (15, 9, 0, 20), (15, 9, 1, 20), (15, 9, 2, 20), (15, 9, 3, 20), (15, 9, 4, 20), (15, 9, 5, 20),
   (15, 9, 6, 20), (15, 9, 7, 20), (15, 9, 8, 15), (15, 10, 0, 16), (15, 10, 1, 16),
   (15, 10, 2, 16), (15, 10, 3, 16), (15, 10, 4, 16), (15, 10, 5, 16), (15, 10, 6, 16),
   (15, 10, 7, 16), (15, 10, 8, 16), (15, 10, 9, 12), (15, 11, 0, 12), (15, 11, 1, 12),
   (15, 11, 2, 12), (15, 11, 3, 12), (15, 11, 4, 12), (15, 11, 5, 12), (15, 11, 6, 12),
   (15, 11, 7, 12), (15, 11, 8, 12), (15, 11, 9, 12), (15, 11, 10, 8), (15, 12, 0, 8),
   (15, 12, 1, 8), (15, 12, 2, 8), (15, 12, 3, 8), (15, 12, 4, 8), (15, 12, 5, 8), (15, 12, 6, 8),
   (15, 12, 7, 8), (15, 12, 8, 8), (15, 12, 9, 8), (15, 12, 10, 7), (15, 12, 11, 4),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 2),
   (15, 13, 11, 2), (15, 13, 12, 0)]

theorem tableRppW_15_7_8_pass :
    ∀ e ∈ tableRppW_15_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_15_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 29), (15, 2, 1, 17), (15, 3, 0, 31), (15, 3, 1, 31), (15, 3, 2, 21),
   (15, 4, 0, 31), (15, 4, 1, 31), (15, 4, 2, 31), (15, 4, 3, 23), (15, 5, 0, 30), (15, 5, 1, 30),
   (15, 5, 2, 30), (15, 5, 3, 30), (15, 5, 4, 23), (15, 6, 0, 28), (15, 6, 1, 28), (15, 6, 2, 28),
   (15, 6, 3, 28), (15, 6, 4, 28), (15, 6, 5, 22), (15, 7, 0, 26), (15, 7, 1, 26), (15, 7, 2, 26),
   (15, 7, 3, 26), (15, 7, 4, 26), (15, 7, 5, 26), (15, 7, 6, 20), (15, 8, 0, 23), (15, 8, 1, 23),
   (15, 8, 2, 23), (15, 8, 3, 23), (15, 8, 4, 23), (15, 8, 5, 23), (15, 8, 6, 23), (15, 8, 7, 18),
   (15, 9, 0, 20), (15, 9, 1, 20), (15, 9, 2, 20), (15, 9, 3, 20), (15, 9, 4, 20), (15, 9, 5, 20),
   (15, 9, 6, 20), (15, 9, 7, 20), (15, 9, 8, 15), (15, 10, 0, 16), (15, 10, 1, 16),
   (15, 10, 2, 16), (15, 10, 3, 16), (15, 10, 4, 16), (15, 10, 5, 16), (15, 10, 6, 16),
   (15, 10, 7, 16), (15, 10, 8, 16), (15, 10, 9, 12), (15, 11, 0, 12), (15, 11, 1, 12),
   (15, 11, 2, 12), (15, 11, 3, 12), (15, 11, 4, 12), (15, 11, 5, 12), (15, 11, 6, 12),
   (15, 11, 7, 12), (15, 11, 8, 12), (15, 11, 9, 12), (15, 11, 10, 8), (15, 12, 0, 8),
   (15, 12, 1, 8), (15, 12, 2, 8), (15, 12, 3, 8), (15, 12, 4, 8), (15, 12, 5, 8), (15, 12, 6, 8),
   (15, 12, 7, 8), (15, 12, 8, 8), (15, 12, 9, 8), (15, 12, 10, 7), (15, 12, 11, 4),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 2),
   (15, 13, 11, 1), (15, 13, 12, 0)]

theorem tableRppW_15_1_1_pass :
    ∀ e ∈ tableRppW_15_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_15_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 29), (15, 2, 1, 17), (15, 3, 0, 30), (15, 3, 1, 30), (15, 3, 2, 21),
   (15, 4, 0, 31), (15, 4, 1, 31), (15, 4, 2, 31), (15, 4, 3, 22), (15, 5, 0, 30), (15, 5, 1, 30),
   (15, 5, 2, 30), (15, 5, 3, 30), (15, 5, 4, 23), (15, 6, 0, 28), (15, 6, 1, 28), (15, 6, 2, 28),
   (15, 6, 3, 28), (15, 6, 4, 28), (15, 6, 5, 22), (15, 7, 0, 26), (15, 7, 1, 26), (15, 7, 2, 26),
   (15, 7, 3, 26), (15, 7, 4, 26), (15, 7, 5, 26), (15, 7, 6, 20), (15, 8, 0, 23), (15, 8, 1, 23),
   (15, 8, 2, 23), (15, 8, 3, 23), (15, 8, 4, 23), (15, 8, 5, 23), (15, 8, 6, 23), (15, 8, 7, 18),
   (15, 9, 0, 19), (15, 9, 1, 19), (15, 9, 2, 19), (15, 9, 3, 19), (15, 9, 4, 19), (15, 9, 5, 19),
   (15, 9, 6, 19), (15, 9, 7, 19), (15, 9, 8, 15), (15, 10, 0, 16), (15, 10, 1, 16),
   (15, 10, 2, 16), (15, 10, 3, 16), (15, 10, 4, 16), (15, 10, 5, 16), (15, 10, 6, 16),
   (15, 10, 7, 16), (15, 10, 8, 16), (15, 10, 9, 11), (15, 11, 0, 12), (15, 11, 1, 12),
   (15, 11, 2, 12), (15, 11, 3, 12), (15, 11, 4, 12), (15, 11, 5, 12), (15, 11, 6, 12),
   (15, 11, 7, 12), (15, 11, 8, 12), (15, 11, 9, 12), (15, 11, 10, 8), (15, 12, 0, 8),
   (15, 12, 1, 8), (15, 12, 2, 8), (15, 12, 3, 8), (15, 12, 4, 8), (15, 12, 5, 8), (15, 12, 6, 8),
   (15, 12, 7, 8), (15, 12, 8, 8), (15, 12, 9, 8), (15, 12, 10, 6), (15, 12, 11, 4),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 2),
   (15, 13, 11, 1), (15, 13, 12, 0)]

theorem tableRppW_15_9_8_pass :
    ∀ e ∈ tableRppW_15_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_15_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 30), (15, 3, 1, 30), (15, 3, 2, 20),
   (15, 4, 0, 31), (15, 4, 1, 31), (15, 4, 2, 31), (15, 4, 3, 22), (15, 5, 0, 30), (15, 5, 1, 30),
   (15, 5, 2, 30), (15, 5, 3, 30), (15, 5, 4, 23), (15, 6, 0, 28), (15, 6, 1, 28), (15, 6, 2, 28),
   (15, 6, 3, 28), (15, 6, 4, 28), (15, 6, 5, 22), (15, 7, 0, 26), (15, 7, 1, 26), (15, 7, 2, 26),
   (15, 7, 3, 26), (15, 7, 4, 26), (15, 7, 5, 26), (15, 7, 6, 20), (15, 8, 0, 23), (15, 8, 1, 23),
   (15, 8, 2, 23), (15, 8, 3, 23), (15, 8, 4, 23), (15, 8, 5, 23), (15, 8, 6, 23), (15, 8, 7, 18),
   (15, 9, 0, 19), (15, 9, 1, 19), (15, 9, 2, 19), (15, 9, 3, 19), (15, 9, 4, 19), (15, 9, 5, 19),
   (15, 9, 6, 19), (15, 9, 7, 19), (15, 9, 8, 15), (15, 10, 0, 15), (15, 10, 1, 15),
   (15, 10, 2, 15), (15, 10, 3, 15), (15, 10, 4, 15), (15, 10, 5, 15), (15, 10, 6, 15),
   (15, 10, 7, 15), (15, 10, 8, 15), (15, 10, 9, 11), (15, 11, 0, 12), (15, 11, 1, 12),
   (15, 11, 2, 12), (15, 11, 3, 12), (15, 11, 4, 12), (15, 11, 5, 12), (15, 11, 6, 12),
   (15, 11, 7, 12), (15, 11, 8, 12), (15, 11, 9, 12), (15, 11, 10, 7), (15, 12, 0, 8),
   (15, 12, 1, 8), (15, 12, 2, 8), (15, 12, 3, 8), (15, 12, 4, 8), (15, 12, 5, 8), (15, 12, 6, 8),
   (15, 12, 7, 8), (15, 12, 8, 8), (15, 12, 9, 8), (15, 12, 10, 6), (15, 12, 11, 4),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 2),
   (15, 13, 11, 1), (15, 13, 12, 0)]

theorem tableRppW_15_5_4_pass :
    ∀ e ∈ tableRppW_15_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_15_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 30), (15, 3, 1, 30), (15, 3, 2, 20),
   (15, 4, 0, 30), (15, 4, 1, 30), (15, 4, 2, 30), (15, 4, 3, 22), (15, 5, 0, 29), (15, 5, 1, 29),
   (15, 5, 2, 29), (15, 5, 3, 29), (15, 5, 4, 22), (15, 6, 0, 28), (15, 6, 1, 28), (15, 6, 2, 28),
   (15, 6, 3, 28), (15, 6, 4, 28), (15, 6, 5, 21), (15, 7, 0, 25), (15, 7, 1, 25), (15, 7, 2, 25),
   (15, 7, 3, 25), (15, 7, 4, 25), (15, 7, 5, 25), (15, 7, 6, 20), (15, 8, 0, 22), (15, 8, 1, 22),
   (15, 8, 2, 22), (15, 8, 3, 22), (15, 8, 4, 22), (15, 8, 5, 22), (15, 8, 6, 22), (15, 8, 7, 17),
   (15, 9, 0, 19), (15, 9, 1, 19), (15, 9, 2, 19), (15, 9, 3, 19), (15, 9, 4, 19), (15, 9, 5, 19),
   (15, 9, 6, 19), (15, 9, 7, 19), (15, 9, 8, 14), (15, 10, 0, 15), (15, 10, 1, 15),
   (15, 10, 2, 15), (15, 10, 3, 15), (15, 10, 4, 15), (15, 10, 5, 15), (15, 10, 6, 15),
   (15, 10, 7, 15), (15, 10, 8, 15), (15, 10, 9, 11), (15, 11, 0, 11), (15, 11, 1, 11),
   (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11), (15, 11, 5, 11), (15, 11, 6, 11),
   (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11), (15, 11, 10, 7), (15, 12, 0, 8),
   (15, 12, 1, 8), (15, 12, 2, 8), (15, 12, 3, 8), (15, 12, 4, 8), (15, 12, 5, 8), (15, 12, 6, 8),
   (15, 12, 7, 8), (15, 12, 8, 8), (15, 12, 9, 8), (15, 12, 10, 6), (15, 12, 11, 3),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 2),
   (15, 13, 11, 1), (15, 13, 12, 0)]

theorem tableRppW_15_11_8_pass :
    ∀ e ∈ tableRppW_15_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_15_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 30), (15, 3, 1, 30), (15, 3, 2, 20),
   (15, 4, 0, 30), (15, 4, 1, 30), (15, 4, 2, 30), (15, 4, 3, 22), (15, 5, 0, 29), (15, 5, 1, 29),
   (15, 5, 2, 29), (15, 5, 3, 29), (15, 5, 4, 22), (15, 6, 0, 28), (15, 6, 1, 28), (15, 6, 2, 28),
   (15, 6, 3, 28), (15, 6, 4, 28), (15, 6, 5, 21), (15, 7, 0, 25), (15, 7, 1, 25), (15, 7, 2, 25),
   (15, 7, 3, 25), (15, 7, 4, 25), (15, 7, 5, 25), (15, 7, 6, 20), (15, 8, 0, 22), (15, 8, 1, 22),
   (15, 8, 2, 22), (15, 8, 3, 22), (15, 8, 4, 22), (15, 8, 5, 22), (15, 8, 6, 22), (15, 8, 7, 17),
   (15, 9, 0, 19), (15, 9, 1, 19), (15, 9, 2, 19), (15, 9, 3, 19), (15, 9, 4, 19), (15, 9, 5, 19),
   (15, 9, 6, 19), (15, 9, 7, 19), (15, 9, 8, 14), (15, 10, 0, 15), (15, 10, 1, 15),
   (15, 10, 2, 15), (15, 10, 3, 15), (15, 10, 4, 15), (15, 10, 5, 15), (15, 10, 6, 15),
   (15, 10, 7, 15), (15, 10, 8, 15), (15, 10, 9, 11), (15, 11, 0, 11), (15, 11, 1, 11),
   (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11), (15, 11, 5, 11), (15, 11, 6, 11),
   (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11), (15, 11, 10, 7), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 6), (15, 12, 11, 3),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 2),
   (15, 13, 11, 1)]

theorem tableRppW_15_3_2_pass :
    ∀ e ∈ tableRppW_15_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_15_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 30), (15, 3, 1, 30), (15, 3, 2, 20),
   (15, 4, 0, 30), (15, 4, 1, 30), (15, 4, 2, 30), (15, 4, 3, 22), (15, 5, 0, 29), (15, 5, 1, 29),
   (15, 5, 2, 29), (15, 5, 3, 29), (15, 5, 4, 22), (15, 6, 0, 27), (15, 6, 1, 27), (15, 6, 2, 27),
   (15, 6, 3, 27), (15, 6, 4, 27), (15, 6, 5, 21), (15, 7, 0, 25), (15, 7, 1, 25), (15, 7, 2, 25),
   (15, 7, 3, 25), (15, 7, 4, 25), (15, 7, 5, 25), (15, 7, 6, 19), (15, 8, 0, 22), (15, 8, 1, 22),
   (15, 8, 2, 22), (15, 8, 3, 22), (15, 8, 4, 22), (15, 8, 5, 22), (15, 8, 6, 22), (15, 8, 7, 17),
   (15, 9, 0, 19), (15, 9, 1, 19), (15, 9, 2, 19), (15, 9, 3, 19), (15, 9, 4, 19), (15, 9, 5, 19),
   (15, 9, 6, 19), (15, 9, 7, 19), (15, 9, 8, 14), (15, 10, 0, 15), (15, 10, 1, 15),
   (15, 10, 2, 15), (15, 10, 3, 15), (15, 10, 4, 15), (15, 10, 5, 15), (15, 10, 6, 15),
   (15, 10, 7, 15), (15, 10, 8, 15), (15, 10, 9, 11), (15, 11, 0, 11), (15, 11, 1, 11),
   (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11), (15, 11, 5, 11), (15, 11, 6, 11),
   (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11), (15, 11, 10, 7), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 6), (15, 12, 11, 3),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 1),
   (15, 13, 11, 1)]

theorem tableRppW_15_13_8_pass :
    ∀ e ∈ tableRppW_15_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_15_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 30), (15, 3, 1, 30), (15, 3, 2, 20),
   (15, 4, 0, 30), (15, 4, 1, 30), (15, 4, 2, 30), (15, 4, 3, 22), (15, 5, 0, 29), (15, 5, 1, 29),
   (15, 5, 2, 29), (15, 5, 3, 29), (15, 5, 4, 22), (15, 6, 0, 27), (15, 6, 1, 27), (15, 6, 2, 27),
   (15, 6, 3, 27), (15, 6, 4, 27), (15, 6, 5, 21), (15, 7, 0, 25), (15, 7, 1, 25), (15, 7, 2, 25),
   (15, 7, 3, 25), (15, 7, 4, 25), (15, 7, 5, 25), (15, 7, 6, 19), (15, 8, 0, 22), (15, 8, 1, 22),
   (15, 8, 2, 22), (15, 8, 3, 22), (15, 8, 4, 22), (15, 8, 5, 22), (15, 8, 6, 22), (15, 8, 7, 17),
   (15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 9, 8, 14), (15, 10, 0, 15), (15, 10, 1, 15),
   (15, 10, 2, 15), (15, 10, 3, 15), (15, 10, 4, 15), (15, 10, 5, 15), (15, 10, 6, 15),
   (15, 10, 7, 15), (15, 10, 8, 15), (15, 10, 9, 10), (15, 11, 0, 11), (15, 11, 1, 11),
   (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11), (15, 11, 5, 11), (15, 11, 6, 11),
   (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11), (15, 11, 10, 7), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 6), (15, 12, 11, 3),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 1),
   (15, 13, 11, 1)]

theorem tableRppW_15_7_4_pass :
    ∀ e ∈ tableRppW_15_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_15_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 30), (15, 4, 1, 30), (15, 4, 2, 30), (15, 4, 3, 21), (15, 5, 0, 29), (15, 5, 1, 29),
   (15, 5, 2, 29), (15, 5, 3, 29), (15, 5, 4, 22), (15, 6, 0, 27), (15, 6, 1, 27), (15, 6, 2, 27),
   (15, 6, 3, 27), (15, 6, 4, 27), (15, 6, 5, 21), (15, 7, 0, 25), (15, 7, 1, 25), (15, 7, 2, 25),
   (15, 7, 3, 25), (15, 7, 4, 25), (15, 7, 5, 25), (15, 7, 6, 19), (15, 8, 0, 22), (15, 8, 1, 22),
   (15, 8, 2, 22), (15, 8, 3, 22), (15, 8, 4, 22), (15, 8, 5, 22), (15, 8, 6, 22), (15, 8, 7, 17),
   (15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 9, 8, 14), (15, 10, 0, 15), (15, 10, 1, 15),
   (15, 10, 2, 15), (15, 10, 3, 15), (15, 10, 4, 15), (15, 10, 5, 15), (15, 10, 6, 15),
   (15, 10, 7, 15), (15, 10, 8, 15), (15, 10, 9, 10), (15, 11, 0, 11), (15, 11, 1, 11),
   (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11), (15, 11, 5, 11), (15, 11, 6, 11),
   (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11), (15, 11, 10, 7), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 6), (15, 12, 11, 3),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 1),
   (15, 13, 11, 1)]

theorem tableRppW_15_15_8_pass :
    ∀ e ∈ tableRppW_15_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_15_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 30), (15, 4, 1, 30), (15, 4, 2, 30), (15, 4, 3, 21), (15, 5, 0, 29), (15, 5, 1, 29),
   (15, 5, 2, 29), (15, 5, 3, 29), (15, 5, 4, 22), (15, 6, 0, 27), (15, 6, 1, 27), (15, 6, 2, 27),
   (15, 6, 3, 27), (15, 6, 4, 27), (15, 6, 5, 21), (15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24),
   (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24), (15, 7, 6, 19), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 16),
   (15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 9, 8, 13), (15, 10, 0, 15), (15, 10, 1, 15),
   (15, 10, 2, 15), (15, 10, 3, 15), (15, 10, 4, 15), (15, 10, 5, 15), (15, 10, 6, 15),
   (15, 10, 7, 15), (15, 10, 8, 15), (15, 10, 9, 10), (15, 11, 0, 11), (15, 11, 1, 11),
   (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11), (15, 11, 5, 11), (15, 11, 6, 11),
   (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11), (15, 11, 10, 7), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 6), (15, 12, 11, 3),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_2_1_pass :
    ∀ e ∈ tableRppW_15_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_15_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 4, 3, 21), (15, 5, 0, 28), (15, 5, 1, 28),
   (15, 5, 2, 28), (15, 5, 3, 28), (15, 5, 4, 21), (15, 6, 0, 27), (15, 6, 1, 27), (15, 6, 2, 27),
   (15, 6, 3, 27), (15, 6, 4, 27), (15, 6, 5, 20), (15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24),
   (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24), (15, 7, 6, 19), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 16),
   (15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 9, 8, 13), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 10), (15, 11, 0, 11), (15, 11, 1, 11),
   (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11), (15, 11, 5, 11), (15, 11, 6, 11),
   (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11), (15, 11, 10, 6), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 5), (15, 12, 11, 3),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 2), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_17_8_pass :
    ∀ e ∈ tableRppW_15_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_15_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 4, 3, 21), (15, 5, 0, 28), (15, 5, 1, 28),
   (15, 5, 2, 28), (15, 5, 3, 28), (15, 5, 4, 21), (15, 6, 0, 27), (15, 6, 1, 27), (15, 6, 2, 27),
   (15, 6, 3, 27), (15, 6, 4, 27), (15, 6, 5, 20), (15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24),
   (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24), (15, 7, 6, 19), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 16),
   (15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 9, 8, 13), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 10), (15, 11, 0, 11), (15, 11, 1, 11),
   (15, 11, 2, 11), (15, 11, 3, 11), (15, 11, 4, 11), (15, 11, 5, 11), (15, 11, 6, 11),
   (15, 11, 7, 11), (15, 11, 8, 11), (15, 11, 9, 11), (15, 11, 10, 6), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 5), (15, 12, 11, 3),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_9_4_pass :
    ∀ e ∈ tableRppW_15_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_15_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 4, 3, 21), (15, 5, 0, 28), (15, 5, 1, 28),
   (15, 5, 2, 28), (15, 5, 3, 28), (15, 5, 4, 21), (15, 6, 0, 26), (15, 6, 1, 26), (15, 6, 2, 26),
   (15, 6, 3, 26), (15, 6, 4, 26), (15, 6, 5, 20), (15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24),
   (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24), (15, 7, 6, 18), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 16),
   (15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 9, 8, 13), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 10), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 6), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_19_8_pass :
    ∀ e ∈ tableRppW_15_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_15_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 4, 3, 21), (15, 5, 0, 28), (15, 5, 1, 28),
   (15, 5, 2, 28), (15, 5, 3, 28), (15, 5, 4, 21), (15, 6, 0, 26), (15, 6, 1, 26), (15, 6, 2, 26),
   (15, 6, 3, 26), (15, 6, 4, 26), (15, 6, 5, 20), (15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24),
   (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24), (15, 7, 6, 18), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 16),
   (15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 9, 8, 13), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 10), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 6), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_5_2_pass :
    ∀ e ∈ tableRppW_15_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_15_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 4, 3, 21), (15, 5, 0, 28), (15, 5, 1, 28),
   (15, 5, 2, 28), (15, 5, 3, 28), (15, 5, 4, 21), (15, 6, 0, 26), (15, 6, 1, 26), (15, 6, 2, 26),
   (15, 6, 3, 26), (15, 6, 4, 26), (15, 6, 5, 20), (15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24),
   (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24), (15, 7, 6, 18), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 16),
   (15, 9, 0, 18), (15, 9, 1, 18), (15, 9, 2, 18), (15, 9, 3, 18), (15, 9, 4, 18), (15, 9, 5, 18),
   (15, 9, 6, 18), (15, 9, 7, 18), (15, 9, 8, 13), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 10), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 6), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_21_8_pass :
    ∀ e ∈ tableRppW_15_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_15_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 4, 3, 21), (15, 5, 0, 28), (15, 5, 1, 28),
   (15, 5, 2, 28), (15, 5, 3, 28), (15, 5, 4, 21), (15, 6, 0, 26), (15, 6, 1, 26), (15, 6, 2, 26),
   (15, 6, 3, 26), (15, 6, 4, 26), (15, 6, 5, 20), (15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24),
   (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24), (15, 7, 6, 18), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 16),
   (15, 9, 0, 17), (15, 9, 1, 17), (15, 9, 2, 17), (15, 9, 3, 17), (15, 9, 4, 17), (15, 9, 5, 17),
   (15, 9, 6, 17), (15, 9, 7, 17), (15, 9, 8, 13), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 9), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 6), (15, 12, 0, 7),
   (15, 12, 1, 7), (15, 12, 2, 7), (15, 12, 3, 7), (15, 12, 4, 7), (15, 12, 5, 7), (15, 12, 6, 7),
   (15, 12, 7, 7), (15, 12, 8, 7), (15, 12, 9, 7), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_11_4_pass :
    ∀ e ∈ tableRppW_15_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_15_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 4, 3, 21), (15, 5, 0, 28), (15, 5, 1, 28),
   (15, 5, 2, 28), (15, 5, 3, 28), (15, 5, 4, 21), (15, 6, 0, 26), (15, 6, 1, 26), (15, 6, 2, 26),
   (15, 6, 3, 26), (15, 6, 4, 26), (15, 6, 5, 20), (15, 7, 0, 24), (15, 7, 1, 24), (15, 7, 2, 24),
   (15, 7, 3, 24), (15, 7, 4, 24), (15, 7, 5, 24), (15, 7, 6, 18), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 16),
   (15, 9, 0, 17), (15, 9, 1, 17), (15, 9, 2, 17), (15, 9, 3, 17), (15, 9, 4, 17), (15, 9, 5, 17),
   (15, 9, 6, 17), (15, 9, 7, 17), (15, 9, 8, 13), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 9), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 6), (15, 12, 0, 6),
   (15, 12, 1, 6), (15, 12, 2, 6), (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6),
   (15, 12, 7, 6), (15, 12, 8, 6), (15, 12, 9, 6), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 2), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_23_8_pass :
    ∀ e ∈ tableRppW_15_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_15_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 29), (15, 4, 1, 29), (15, 4, 2, 29), (15, 4, 3, 21), (15, 5, 0, 28), (15, 5, 1, 28),
   (15, 5, 2, 28), (15, 5, 3, 28), (15, 5, 4, 21), (15, 6, 0, 26), (15, 6, 1, 26), (15, 6, 2, 26),
   (15, 6, 3, 26), (15, 6, 4, 26), (15, 6, 5, 20), (15, 7, 0, 23), (15, 7, 1, 23), (15, 7, 2, 23),
   (15, 7, 3, 23), (15, 7, 4, 23), (15, 7, 5, 23), (15, 7, 6, 18), (15, 8, 0, 21), (15, 8, 1, 21),
   (15, 8, 2, 21), (15, 8, 3, 21), (15, 8, 4, 21), (15, 8, 5, 21), (15, 8, 6, 21), (15, 8, 7, 15),
   (15, 9, 0, 17), (15, 9, 1, 17), (15, 9, 2, 17), (15, 9, 3, 17), (15, 9, 4, 17), (15, 9, 5, 17),
   (15, 9, 6, 17), (15, 9, 7, 17), (15, 9, 8, 13), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 9), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 6), (15, 12, 0, 6),
   (15, 12, 1, 6), (15, 12, 2, 6), (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6),
   (15, 12, 7, 6), (15, 12, 8, 6), (15, 12, 9, 6), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_3_1_pass :
    ∀ e ∈ tableRppW_15_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_15_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 26), (15, 6, 1, 26), (15, 6, 2, 26),
   (15, 6, 3, 26), (15, 6, 4, 26), (15, 6, 5, 19), (15, 7, 0, 23), (15, 7, 1, 23), (15, 7, 2, 23),
   (15, 7, 3, 23), (15, 7, 4, 23), (15, 7, 5, 23), (15, 7, 6, 18), (15, 8, 0, 20), (15, 8, 1, 20),
   (15, 8, 2, 20), (15, 8, 3, 20), (15, 8, 4, 20), (15, 8, 5, 20), (15, 8, 6, 20), (15, 8, 7, 15),
   (15, 9, 0, 17), (15, 9, 1, 17), (15, 9, 2, 17), (15, 9, 3, 17), (15, 9, 4, 17), (15, 9, 5, 17),
   (15, 9, 6, 17), (15, 9, 7, 17), (15, 9, 8, 12), (15, 10, 0, 14), (15, 10, 1, 14),
   (15, 10, 2, 14), (15, 10, 3, 14), (15, 10, 4, 14), (15, 10, 5, 14), (15, 10, 6, 14),
   (15, 10, 7, 14), (15, 10, 8, 14), (15, 10, 9, 9), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 6), (15, 12, 0, 6),
   (15, 12, 1, 6), (15, 12, 2, 6), (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6),
   (15, 12, 7, 6), (15, 12, 8, 6), (15, 12, 9, 6), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_13_4_pass :
    ∀ e ∈ tableRppW_15_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_15_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 23), (15, 7, 1, 23), (15, 7, 2, 23),
   (15, 7, 3, 23), (15, 7, 4, 23), (15, 7, 5, 23), (15, 7, 6, 17), (15, 8, 0, 20), (15, 8, 1, 20),
   (15, 8, 2, 20), (15, 8, 3, 20), (15, 8, 4, 20), (15, 8, 5, 20), (15, 8, 6, 20), (15, 8, 7, 15),
   (15, 9, 0, 17), (15, 9, 1, 17), (15, 9, 2, 17), (15, 9, 3, 17), (15, 9, 4, 17), (15, 9, 5, 17),
   (15, 9, 6, 17), (15, 9, 7, 17), (15, 9, 8, 12), (15, 10, 0, 13), (15, 10, 1, 13),
   (15, 10, 2, 13), (15, 10, 3, 13), (15, 10, 4, 13), (15, 10, 5, 13), (15, 10, 6, 13),
   (15, 10, 7, 13), (15, 10, 8, 13), (15, 10, 9, 9), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 5), (15, 12, 0, 6),
   (15, 12, 1, 6), (15, 12, 2, 6), (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6),
   (15, 12, 7, 6), (15, 12, 8, 6), (15, 12, 9, 6), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 2), (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 1),
   (15, 13, 11, 0)]

theorem tableRppW_15_7_2_pass :
    ∀ e ∈ tableRppW_15_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_15_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 23), (15, 7, 1, 23), (15, 7, 2, 23),
   (15, 7, 3, 23), (15, 7, 4, 23), (15, 7, 5, 23), (15, 7, 6, 17), (15, 8, 0, 20), (15, 8, 1, 20),
   (15, 8, 2, 20), (15, 8, 3, 20), (15, 8, 4, 20), (15, 8, 5, 20), (15, 8, 6, 20), (15, 8, 7, 15),
   (15, 9, 0, 17), (15, 9, 1, 17), (15, 9, 2, 17), (15, 9, 3, 17), (15, 9, 4, 17), (15, 9, 5, 17),
   (15, 9, 6, 17), (15, 9, 7, 17), (15, 9, 8, 12), (15, 10, 0, 13), (15, 10, 1, 13),
   (15, 10, 2, 13), (15, 10, 3, 13), (15, 10, 4, 13), (15, 10, 5, 13), (15, 10, 6, 13),
   (15, 10, 7, 13), (15, 10, 8, 13), (15, 10, 9, 9), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 5), (15, 12, 0, 6),
   (15, 12, 1, 6), (15, 12, 2, 6), (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6),
   (15, 12, 7, 6), (15, 12, 8, 6), (15, 12, 9, 6), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 1), (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 0),
   (15, 13, 11, 0)]

theorem tableRppW_15_15_4_pass :
    ∀ e ∈ tableRppW_15_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_15_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 23), (15, 7, 1, 23), (15, 7, 2, 23),
   (15, 7, 3, 23), (15, 7, 4, 23), (15, 7, 5, 23), (15, 7, 6, 17), (15, 8, 0, 20), (15, 8, 1, 20),
   (15, 8, 2, 20), (15, 8, 3, 20), (15, 8, 4, 20), (15, 8, 5, 20), (15, 8, 6, 20), (15, 8, 7, 15),
   (15, 9, 0, 17), (15, 9, 1, 17), (15, 9, 2, 17), (15, 9, 3, 17), (15, 9, 4, 17), (15, 9, 5, 17),
   (15, 9, 6, 17), (15, 9, 7, 17), (15, 9, 8, 12), (15, 10, 0, 13), (15, 10, 1, 13),
   (15, 10, 2, 13), (15, 10, 3, 13), (15, 10, 4, 13), (15, 10, 5, 13), (15, 10, 6, 13),
   (15, 10, 7, 13), (15, 10, 8, 13), (15, 10, 9, 9), (15, 11, 0, 10), (15, 11, 1, 10),
   (15, 11, 2, 10), (15, 11, 3, 10), (15, 11, 4, 10), (15, 11, 5, 10), (15, 11, 6, 10),
   (15, 11, 7, 10), (15, 11, 8, 10), (15, 11, 9, 10), (15, 11, 10, 5), (15, 12, 0, 6),
   (15, 12, 1, 6), (15, 12, 2, 6), (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6),
   (15, 12, 7, 6), (15, 12, 8, 6), (15, 12, 9, 6), (15, 12, 10, 5), (15, 12, 11, 2),
   (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2),
   (15, 13, 6, 2), (15, 13, 7, 1), (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 0),
   (15, 13, 11, 0)]

theorem tableRppW_15_4_1_pass :
    ∀ e ∈ tableRppW_15_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 9/2`, `M = 64`. -/
def tableRppW_15_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 22), (15, 7, 1, 22), (15, 7, 2, 22),
   (15, 7, 3, 22), (15, 7, 4, 22), (15, 7, 5, 22), (15, 7, 6, 17), (15, 8, 0, 20), (15, 8, 1, 20),
   (15, 8, 2, 20), (15, 8, 3, 20), (15, 8, 4, 20), (15, 8, 5, 20), (15, 8, 6, 20), (15, 8, 7, 14),
   (15, 9, 0, 16), (15, 9, 1, 16), (15, 9, 2, 16), (15, 9, 3, 16), (15, 9, 4, 16), (15, 9, 5, 16),
   (15, 9, 6, 16), (15, 9, 7, 16), (15, 9, 8, 12), (15, 10, 0, 13), (15, 10, 1, 13),
   (15, 10, 2, 13), (15, 10, 3, 13), (15, 10, 4, 13), (15, 10, 5, 13), (15, 10, 6, 13),
   (15, 10, 7, 13), (15, 10, 8, 13), (15, 10, 9, 8), (15, 11, 0, 9), (15, 11, 1, 9),
   (15, 11, 2, 9), (15, 11, 3, 9), (15, 11, 4, 9), (15, 11, 5, 9), (15, 11, 6, 9), (15, 11, 7, 9),
   (15, 11, 8, 9), (15, 11, 9, 9), (15, 11, 10, 5), (15, 12, 0, 6), (15, 12, 1, 6), (15, 12, 2, 6),
   (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6), (15, 12, 7, 6), (15, 12, 8, 6),
   (15, 12, 9, 6), (15, 12, 10, 4), (15, 12, 11, 1), (15, 13, 0, 2), (15, 13, 1, 2),
   (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2), (15, 13, 6, 2), (15, 13, 7, 1),
   (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 0)]

theorem tableRppW_15_9_2_pass :
    ∀ e ∈ tableRppW_15_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 5/1`, `M = 64`. -/
def tableRppW_15_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 22), (15, 7, 1, 22), (15, 7, 2, 22),
   (15, 7, 3, 22), (15, 7, 4, 22), (15, 7, 5, 22), (15, 7, 6, 17), (15, 8, 0, 19), (15, 8, 1, 19),
   (15, 8, 2, 19), (15, 8, 3, 19), (15, 8, 4, 19), (15, 8, 5, 19), (15, 8, 6, 19), (15, 8, 7, 14),
   (15, 9, 0, 16), (15, 9, 1, 16), (15, 9, 2, 16), (15, 9, 3, 16), (15, 9, 4, 16), (15, 9, 5, 16),
   (15, 9, 6, 16), (15, 9, 7, 16), (15, 9, 8, 11), (15, 10, 0, 13), (15, 10, 1, 13),
   (15, 10, 2, 13), (15, 10, 3, 13), (15, 10, 4, 13), (15, 10, 5, 13), (15, 10, 6, 13),
   (15, 10, 7, 13), (15, 10, 8, 13), (15, 10, 9, 8), (15, 11, 0, 9), (15, 11, 1, 9),
   (15, 11, 2, 9), (15, 11, 3, 9), (15, 11, 4, 9), (15, 11, 5, 9), (15, 11, 6, 9), (15, 11, 7, 9),
   (15, 11, 8, 9), (15, 11, 9, 9), (15, 11, 10, 5), (15, 12, 0, 6), (15, 12, 1, 6), (15, 12, 2, 6),
   (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6), (15, 12, 7, 6), (15, 12, 8, 6),
   (15, 12, 9, 6), (15, 12, 10, 4), (15, 12, 11, 1), (15, 13, 0, 2), (15, 13, 1, 2),
   (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2), (15, 13, 6, 1), (15, 13, 7, 1),
   (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 0)]

theorem tableRppW_15_5_1_pass :
    ∀ e ∈ tableRppW_15_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 11/2`, `M = 64`. -/
def tableRppW_15_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 22), (15, 7, 1, 22), (15, 7, 2, 22),
   (15, 7, 3, 22), (15, 7, 4, 22), (15, 7, 5, 22), (15, 7, 6, 17), (15, 8, 0, 19), (15, 8, 1, 19),
   (15, 8, 2, 19), (15, 8, 3, 19), (15, 8, 4, 19), (15, 8, 5, 19), (15, 8, 6, 19), (15, 8, 7, 14),
   (15, 9, 0, 16), (15, 9, 1, 16), (15, 9, 2, 16), (15, 9, 3, 16), (15, 9, 4, 16), (15, 9, 5, 16),
   (15, 9, 6, 16), (15, 9, 7, 16), (15, 9, 8, 11), (15, 10, 0, 13), (15, 10, 1, 13),
   (15, 10, 2, 13), (15, 10, 3, 13), (15, 10, 4, 13), (15, 10, 5, 13), (15, 10, 6, 13),
   (15, 10, 7, 13), (15, 10, 8, 13), (15, 10, 9, 8), (15, 11, 0, 9), (15, 11, 1, 9),
   (15, 11, 2, 9), (15, 11, 3, 9), (15, 11, 4, 9), (15, 11, 5, 9), (15, 11, 6, 9), (15, 11, 7, 9),
   (15, 11, 8, 9), (15, 11, 9, 9), (15, 11, 10, 5), (15, 12, 0, 6), (15, 12, 1, 6), (15, 12, 2, 6),
   (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6), (15, 12, 7, 6), (15, 12, 8, 6),
   (15, 12, 9, 6), (15, 12, 10, 4), (15, 12, 11, 1), (15, 13, 0, 2), (15, 13, 1, 2),
   (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 2), (15, 13, 6, 1), (15, 13, 7, 1),
   (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 0)]

theorem tableRppW_15_11_2_pass :
    ∀ e ∈ tableRppW_15_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 6/1`, `M = 64`. -/
def tableRppW_15_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 22), (15, 7, 1, 22), (15, 7, 2, 22),
   (15, 7, 3, 22), (15, 7, 4, 22), (15, 7, 5, 22), (15, 7, 6, 17), (15, 8, 0, 19), (15, 8, 1, 19),
   (15, 8, 2, 19), (15, 8, 3, 19), (15, 8, 4, 19), (15, 8, 5, 19), (15, 8, 6, 19), (15, 8, 7, 14),
   (15, 9, 0, 16), (15, 9, 1, 16), (15, 9, 2, 16), (15, 9, 3, 16), (15, 9, 4, 16), (15, 9, 5, 16),
   (15, 9, 6, 16), (15, 9, 7, 16), (15, 9, 8, 11), (15, 10, 0, 12), (15, 10, 1, 12),
   (15, 10, 2, 12), (15, 10, 3, 12), (15, 10, 4, 12), (15, 10, 5, 12), (15, 10, 6, 12),
   (15, 10, 7, 12), (15, 10, 8, 12), (15, 10, 9, 8), (15, 11, 0, 9), (15, 11, 1, 9),
   (15, 11, 2, 9), (15, 11, 3, 9), (15, 11, 4, 9), (15, 11, 5, 9), (15, 11, 6, 9), (15, 11, 7, 9),
   (15, 11, 8, 9), (15, 11, 9, 9), (15, 11, 10, 4), (15, 12, 0, 6), (15, 12, 1, 6), (15, 12, 2, 6),
   (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6), (15, 12, 7, 6), (15, 12, 8, 6),
   (15, 12, 9, 6), (15, 12, 10, 4), (15, 12, 11, 1), (15, 13, 0, 2), (15, 13, 1, 2),
   (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 1), (15, 13, 6, 1), (15, 13, 7, 1),
   (15, 13, 8, 1), (15, 13, 9, 1), (15, 13, 10, 0)]

theorem tableRppW_15_6_1_pass :
    ∀ e ∈ tableRppW_15_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 7/1`, `M = 64`. -/
def tableRppW_15_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 22), (15, 7, 1, 22), (15, 7, 2, 22),
   (15, 7, 3, 22), (15, 7, 4, 22), (15, 7, 5, 22), (15, 7, 6, 17), (15, 8, 0, 19), (15, 8, 1, 19),
   (15, 8, 2, 19), (15, 8, 3, 19), (15, 8, 4, 19), (15, 8, 5, 19), (15, 8, 6, 19), (15, 8, 7, 14),
   (15, 9, 0, 16), (15, 9, 1, 16), (15, 9, 2, 16), (15, 9, 3, 16), (15, 9, 4, 16), (15, 9, 5, 16),
   (15, 9, 6, 16), (15, 9, 7, 16), (15, 9, 8, 11), (15, 10, 0, 12), (15, 10, 1, 12),
   (15, 10, 2, 12), (15, 10, 3, 12), (15, 10, 4, 12), (15, 10, 5, 12), (15, 10, 6, 12),
   (15, 10, 7, 12), (15, 10, 8, 12), (15, 10, 9, 8), (15, 11, 0, 9), (15, 11, 1, 9),
   (15, 11, 2, 9), (15, 11, 3, 9), (15, 11, 4, 9), (15, 11, 5, 9), (15, 11, 6, 9), (15, 11, 7, 9),
   (15, 11, 8, 9), (15, 11, 9, 9), (15, 11, 10, 4), (15, 12, 0, 6), (15, 12, 1, 6), (15, 12, 2, 6),
   (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6), (15, 12, 7, 6), (15, 12, 8, 6),
   (15, 12, 9, 6), (15, 12, 10, 4), (15, 12, 11, 1), (15, 13, 0, 2), (15, 13, 1, 2),
   (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 1), (15, 13, 6, 1), (15, 13, 7, 1),
   (15, 13, 8, 1), (15, 13, 9, 0), (15, 13, 10, 0)]

theorem tableRppW_15_7_1_pass :
    ∀ e ∈ tableRppW_15_7_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 15`, `W_hi = 15/2`, `M = 64`. -/
def tableRppW_15_15_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 28), (15, 2, 1, 17), (15, 3, 0, 29), (15, 3, 1, 29), (15, 3, 2, 20),
   (15, 4, 0, 28), (15, 4, 1, 28), (15, 4, 2, 28), (15, 4, 3, 21), (15, 5, 0, 27), (15, 5, 1, 27),
   (15, 5, 2, 27), (15, 5, 3, 27), (15, 5, 4, 20), (15, 6, 0, 25), (15, 6, 1, 25), (15, 6, 2, 25),
   (15, 6, 3, 25), (15, 6, 4, 25), (15, 6, 5, 19), (15, 7, 0, 22), (15, 7, 1, 22), (15, 7, 2, 22),
   (15, 7, 3, 22), (15, 7, 4, 22), (15, 7, 5, 22), (15, 7, 6, 17), (15, 8, 0, 19), (15, 8, 1, 19),
   (15, 8, 2, 19), (15, 8, 3, 19), (15, 8, 4, 19), (15, 8, 5, 19), (15, 8, 6, 19), (15, 8, 7, 14),
   (15, 9, 0, 16), (15, 9, 1, 16), (15, 9, 2, 16), (15, 9, 3, 16), (15, 9, 4, 16), (15, 9, 5, 16),
   (15, 9, 6, 16), (15, 9, 7, 16), (15, 9, 8, 11), (15, 10, 0, 12), (15, 10, 1, 12),
   (15, 10, 2, 12), (15, 10, 3, 12), (15, 10, 4, 12), (15, 10, 5, 12), (15, 10, 6, 12),
   (15, 10, 7, 12), (15, 10, 8, 12), (15, 10, 9, 8), (15, 11, 0, 9), (15, 11, 1, 9),
   (15, 11, 2, 9), (15, 11, 3, 9), (15, 11, 4, 9), (15, 11, 5, 9), (15, 11, 6, 9), (15, 11, 7, 9),
   (15, 11, 8, 9), (15, 11, 9, 9), (15, 11, 10, 4), (15, 12, 0, 6), (15, 12, 1, 6), (15, 12, 2, 6),
   (15, 12, 3, 6), (15, 12, 4, 6), (15, 12, 5, 6), (15, 12, 6, 6), (15, 12, 7, 6), (15, 12, 8, 6),
   (15, 12, 9, 6), (15, 12, 10, 4), (15, 12, 11, 1), (15, 13, 0, 2), (15, 13, 1, 2),
   (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 1), (15, 13, 6, 1), (15, 13, 7, 1),
   (15, 13, 8, 1), (15, 13, 9, 0), (15, 13, 10, 0)]

theorem tableRppW_15_15_2_pass :
    ∀ e ∈ tableRppW_15_15_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_15_pass ?_
  decide +kernel

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 16`) -/

def certRowsW_16_5_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 21), (16, 10, 1, 21), (16, 10, 2, 21), (16, 10, 3, 21), (16, 10, 4, 21),
   (16, 10, 5, 21), (16, 10, 6, 21), (16, 10, 7, 21), (16, 10, 8, 21), (16, 11, 10, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_8_c0_pass :
    ∀ e ∈ certRowsW_16_5_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 5 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_8_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((5 : ℚ) / 8) by norm_num] at h

def certRowsW_16_3_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 34), (16, 5, 1, 34), (16, 5, 2, 34), (16, 5, 3, 34), (16, 6, 5, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_3_4_c0_pass :
    ∀ e ∈ certRowsW_16_3_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_4_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_16_3_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 17), (16, 11, 1, 17), (16, 11, 2, 17), (16, 11, 3, 17), (16, 11, 4, 17),
   (16, 11, 5, 17), (16, 11, 6, 17), (16, 11, 7, 17), (16, 11, 8, 17), (16, 11, 9, 17),
   (16, 12, 0, 13), (16, 12, 1, 13), (16, 12, 2, 13), (16, 12, 3, 13), (16, 12, 4, 13),
   (16, 12, 5, 13), (16, 12, 6, 13), (16, 12, 7, 13), (16, 12, 8, 13), (16, 12, 9, 13),
   (16, 12, 10, 13), (16, 12, 11, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_3_4_c1_pass :
    ∀ e ∈ certRowsW_16_3_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_4_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_16_3_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 9), (16, 13, 1, 9), (16, 13, 2, 9), (16, 13, 3, 9), (16, 13, 4, 9), (16, 13, 5, 9),
   (16, 13, 6, 9), (16, 13, 7, 9), (16, 13, 8, 9), (16, 13, 9, 9), (16, 13, 10, 9),
   (16, 13, 12, 5), (16, 14, 13, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_3_4_c2_pass :
    ∀ e ∈ certRowsW_16_3_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 3 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_4_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((3 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 30), (16, 7, 1, 30), (16, 7, 2, 30), (16, 7, 3, 30), (16, 7, 4, 30), (16, 7, 5, 30),
   (16, 8, 7, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_7_8_c0_pass :
    ∀ e ∈ certRowsW_16_7_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_8_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_16_7_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 24), (16, 9, 1, 24), (16, 9, 2, 24), (16, 9, 3, 24), (16, 9, 4, 24), (16, 9, 5, 24),
   (16, 9, 6, 24), (16, 9, 7, 24), (16, 10, 9, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_7_8_c1_pass :
    ∀ e ∈ certRowsW_16_7_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_8_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_16_7_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 12, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_7_8_c2_pass :
    ∀ e ∈ certRowsW_16_7_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 7 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_8_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((7 : ℚ) / 8) by norm_num] at h

def certRowsW_16_1_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 2, 0, 31), (16, 3, 2, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_1_1_c0_pass :
    ∀ e ∈ certRowsW_16_1_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_1_1_c0 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_16_1_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 34), (16, 4, 1, 34), (16, 4, 2, 34), (16, 5, 4, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_1_1_c1_pass :
    ∀ e ∈ certRowsW_16_1_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_1_1_c1 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_16_1_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 32), (16, 6, 1, 32), (16, 6, 2, 32), (16, 6, 3, 32), (16, 6, 4, 32), (16, 7, 6, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_1_1_c2_pass :
    ∀ e ∈ certRowsW_16_1_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_1_1_c2 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_16_1_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 27), (16, 8, 1, 27), (16, 8, 2, 27), (16, 8, 3, 27), (16, 8, 4, 27), (16, 8, 5, 27),
   (16, 8, 6, 27), (16, 9, 8, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_1_1_c3_pass :
    ∀ e ∈ certRowsW_16_1_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 1 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_1_1_c3 (by decide +kernel)
  rwa [show (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((1 : ℚ)) by norm_num] at h

def certRowsW_16_9_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 33), (16, 3, 1, 33), (16, 4, 3, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_9_8_c0_pass :
    ∀ e ∈ certRowsW_16_9_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_8_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_16_9_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 20), (16, 10, 1, 20), (16, 10, 2, 20), (16, 10, 3, 20), (16, 10, 4, 20),
   (16, 10, 5, 20), (16, 10, 6, 20), (16, 10, 7, 20), (16, 10, 8, 20), (16, 11, 10, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_9_8_c1_pass :
    ∀ e ∈ certRowsW_16_9_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_8_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_16_9_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 11, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_9_8_c2_pass :
    ∀ e ∈ certRowsW_16_9_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 9 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_8_c2 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((9 : ℚ) / 8) by norm_num] at h

def certRowsW_16_5_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 33), (16, 5, 1, 33), (16, 5, 2, 33), (16, 5, 3, 33), (16, 6, 5, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_4_c0_pass :
    ∀ e ∈ certRowsW_16_5_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_4_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_16_5_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 16), (16, 11, 1, 16), (16, 11, 2, 16), (16, 11, 3, 16), (16, 11, 4, 16),
   (16, 11, 5, 16), (16, 11, 6, 16), (16, 11, 7, 16), (16, 11, 8, 16), (16, 11, 9, 16),
   (16, 12, 0, 12), (16, 12, 1, 12), (16, 12, 2, 12), (16, 12, 3, 12), (16, 12, 4, 12),
   (16, 12, 5, 12), (16, 12, 6, 12), (16, 12, 7, 12), (16, 12, 8, 12), (16, 12, 9, 12),
   (16, 12, 10, 12), (16, 12, 11, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_4_c1_pass :
    ∀ e ∈ certRowsW_16_5_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_4_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_16_5_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 12, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_4_c2_pass :
    ∀ e ∈ certRowsW_16_5_4_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 5 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_4_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((5 : ℚ) / 4) by norm_num] at h

def certRowsW_16_11_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 8), (16, 13, 1, 8), (16, 13, 2, 8), (16, 13, 3, 8), (16, 13, 4, 8), (16, 13, 5, 8),
   (16, 13, 6, 8), (16, 13, 7, 8), (16, 13, 8, 8), (16, 13, 9, 8), (16, 13, 10, 8),
   (16, 14, 13, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_11_8_c0_pass :
    ∀ e ∈ certRowsW_16_11_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 11 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_8_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((11 : ℚ) / 8) by norm_num] at h

def certRowsW_16_3_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 29), (16, 7, 1, 29), (16, 7, 2, 29), (16, 7, 3, 29), (16, 7, 4, 29), (16, 7, 5, 29),
   (16, 8, 7, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_3_2_c0_pass :
    ∀ e ∈ certRowsW_16_3_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_2_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_16_3_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 23), (16, 9, 1, 23), (16, 9, 2, 23), (16, 9, 3, 23), (16, 9, 4, 23), (16, 9, 5, 23),
   (16, 9, 6, 23), (16, 9, 7, 23), (16, 10, 9, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_3_2_c1_pass :
    ∀ e ∈ certRowsW_16_3_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_2_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_16_3_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 11, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_3_2_c2_pass :
    ∀ e ∈ certRowsW_16_3_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 3 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_2_c2 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((3 : ℚ) / 2) by norm_num] at h

def certRowsW_16_13_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 33), (16, 4, 1, 33), (16, 4, 2, 33), (16, 5, 4, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_13_8_c0_pass :
    ∀ e ∈ certRowsW_16_13_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 31), (16, 6, 1, 31), (16, 6, 2, 31), (16, 6, 3, 31), (16, 6, 4, 31), (16, 7, 6, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_13_8_c1_pass :
    ∀ e ∈ certRowsW_16_13_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_13_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 26), (16, 8, 1, 26), (16, 8, 2, 26), (16, 8, 3, 26), (16, 8, 4, 26), (16, 8, 5, 26),
   (16, 8, 6, 26), (16, 9, 8, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_13_8_c2_pass :
    ∀ e ∈ certRowsW_16_13_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 13 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_8_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((13 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 32), (16, 3, 1, 32), (16, 4, 3, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_15_8_c0_pass :
    ∀ e ∈ certRowsW_16_15_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 19), (16, 10, 1, 19), (16, 10, 2, 19), (16, 10, 3, 19), (16, 10, 4, 19),
   (16, 10, 5, 19), (16, 10, 6, 19), (16, 10, 7, 19), (16, 10, 8, 19), (16, 11, 10, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_15_8_c1_pass :
    ∀ e ∈ certRowsW_16_15_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c1 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_15_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 12, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_15_8_c2_pass :
    ∀ e ∈ certRowsW_16_15_8_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 15 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_8_c2 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((15 : ℚ) / 8) by norm_num] at h

def certRowsW_16_2_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 32), (16, 5, 1, 32), (16, 5, 2, 32), (16, 5, 3, 32), (16, 6, 5, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_2_1_c0_pass :
    ∀ e ∈ certRowsW_16_2_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c0 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_2_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 11, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_2_1_c1_pass :
    ∀ e ∈ certRowsW_16_2_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 2 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_2_1_c1 (by decide +kernel)
  rwa [show (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((2 : ℚ)) by norm_num] at h

def certRowsW_16_17_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 15), (16, 11, 1, 15), (16, 11, 2, 15), (16, 11, 3, 15), (16, 11, 4, 15),
   (16, 11, 5, 15), (16, 11, 6, 15), (16, 11, 7, 15), (16, 11, 8, 15), (16, 11, 9, 15),
   (16, 12, 11, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_17_8_c0_pass :
    ∀ e ∈ certRowsW_16_17_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c0 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_17_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 10, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_17_8_c1_pass :
    ∀ e ∈ certRowsW_16_17_8_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 17 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_17_8_c1 (by decide +kernel)
  rwa [show (((17 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((17 : ℚ) / 8) by norm_num] at h

def certRowsW_16_9_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 28), (16, 7, 1, 28), (16, 7, 2, 28), (16, 7, 3, 28), (16, 7, 4, 28), (16, 7, 5, 28),
   (16, 8, 7, 20)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_9_4_c0_pass :
    ∀ e ∈ certRowsW_16_9_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_4_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_16_9_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 11), (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11),
   (16, 12, 5, 11), (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11),
   (16, 12, 10, 11), (16, 13, 12, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_9_4_c1_pass :
    ∀ e ∈ certRowsW_16_9_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 9 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_4_c1 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((9 : ℚ) / 4) by norm_num] at h

def certRowsW_16_19_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 22), (16, 9, 1, 22), (16, 9, 2, 22), (16, 9, 3, 22), (16, 9, 4, 22), (16, 9, 5, 22),
   (16, 9, 6, 22), (16, 9, 7, 22), (16, 10, 9, 14)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_19_8_c0_pass :
    ∀ e ∈ certRowsW_16_19_8_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  have h := rppPassTableFastW_sound 2 64 19 8 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_19_8_c0 (by decide +kernel)
  rwa [show (((19 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((19 : ℚ) / 8) by norm_num] at h

def certRowsW_16_5_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 0, 32), (16, 4, 1, 32), (16, 4, 2, 32), (16, 5, 4, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_2_c0_pass :
    ∀ e ∈ certRowsW_16_5_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_2_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_16_5_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 30), (16, 6, 1, 30), (16, 6, 2, 30), (16, 6, 3, 30), (16, 6, 4, 30), (16, 7, 6, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_2_c1_pass :
    ∀ e ∈ certRowsW_16_5_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_2_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_16_5_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 25), (16, 8, 1, 25), (16, 8, 2, 25), (16, 8, 3, 25), (16, 8, 4, 25), (16, 8, 5, 25),
   (16, 8, 6, 25), (16, 9, 8, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_2_c2_pass :
    ∀ e ∈ certRowsW_16_5_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 5 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_2_c2 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((5 : ℚ) / 2) by norm_num] at h

def certRowsW_16_11_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7), (16, 13, 5, 7),
   (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7), (16, 14, 9, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_11_4_c0_pass :
    ∀ e ∈ certRowsW_16_11_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 11 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_4_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((11 : ℚ) / 4) by norm_num] at h

def certRowsW_16_3_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 31), (16, 5, 1, 31), (16, 5, 2, 31), (16, 5, 3, 31), (16, 6, 5, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_3_1_c0_pass :
    ∀ e ∈ certRowsW_16_3_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c0 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_3_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 18), (16, 10, 1, 18), (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18),
   (16, 10, 5, 18), (16, 10, 6, 18), (16, 10, 7, 18), (16, 10, 8, 18), (16, 11, 10, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_3_1_c1_pass :
    ∀ e ∈ certRowsW_16_3_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 3 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_3_1_c1 (by decide +kernel)
  rwa [show (((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((3 : ℚ)) by norm_num] at h

def certRowsW_16_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 27), (16, 7, 1, 27), (16, 7, 2, 27), (16, 7, 3, 27), (16, 7, 4, 27), (16, 7, 5, 27),
   (16, 8, 7, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_13_4_c0_pass :
    ∀ e ∈ certRowsW_16_13_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 11, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_13_4_c1_pass :
    ∀ e ∈ certRowsW_16_13_4_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 13 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_16_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 6, 0, 29), (16, 6, 1, 29), (16, 6, 2, 29), (16, 6, 3, 29), (16, 6, 4, 29), (16, 7, 6, 21)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_7_2_c0_pass :
    ∀ e ∈ certRowsW_16_7_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 21), (16, 9, 1, 21), (16, 9, 2, 21), (16, 9, 3, 21), (16, 9, 4, 21), (16, 9, 5, 21),
   (16, 9, 6, 21), (16, 9, 7, 21), (16, 10, 9, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_7_2_c1_pass :
    ∀ e ∈ certRowsW_16_7_2_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 14), (16, 11, 1, 14), (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14),
   (16, 11, 5, 14), (16, 11, 6, 14), (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14),
   (16, 12, 11, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_7_2_c2_pass :
    ∀ e ∈ certRowsW_16_7_2_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_7_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 8, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_7_2_c3_pass :
    ∀ e ∈ certRowsW_16_7_2_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 7 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_7_2_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_16_15_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 0, 24), (16, 8, 1, 24), (16, 8, 2, 24), (16, 8, 3, 24), (16, 8, 4, 24), (16, 8, 5, 24),
   (16, 8, 6, 24), (16, 9, 8, 16)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_15_4_c0_pass :
    ∀ e ∈ certRowsW_16_15_4_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  have h := rppPassTableFastW_sound 2 64 15 4 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_15_4_c0 (by decide +kernel)
  rwa [show (((15 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((15 : ℚ) / 4) by norm_num] at h

def certRowsW_16_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 10), (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10),
   (16, 12, 5, 10), (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10),
   (16, 12, 10, 10), (16, 13, 11, 5), (16, 13, 12, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_4_1_c0_pass :
    ∀ e ∈ certRowsW_16_4_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_16_4_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 7, 2), (16, 14, 12, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_4_1_c1_pass :
    ∀ e ∈ certRowsW_16_4_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 4 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_4_1_c1 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_16_9_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 10, 0, 17), (16, 10, 1, 17), (16, 10, 2, 17), (16, 10, 3, 17), (16, 10, 4, 17),
   (16, 10, 5, 17), (16, 10, 6, 17), (16, 10, 7, 17), (16, 10, 8, 17), (16, 11, 10, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_9_2_c0_pass :
    ∀ e ∈ certRowsW_16_9_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 9 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_9_2_c0 (by decide +kernel)
  rwa [show (((9 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((9 : ℚ) / 2) by norm_num] at h

def certRowsW_16_5_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 26), (16, 7, 1, 26), (16, 7, 2, 26), (16, 7, 3, 26), (16, 7, 4, 26), (16, 7, 5, 26),
   (16, 8, 7, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_1_c0_pass :
    ∀ e ∈ certRowsW_16_5_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_1_c0 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_16_5_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 14, 6, 2)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_5_1_c1_pass :
    ∀ e ∈ certRowsW_16_5_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 5 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_5_1_c1 (by decide +kernel)
  rwa [show (((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((5 : ℚ)) by norm_num] at h

def certRowsW_16_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 20), (16, 9, 1, 20), (16, 9, 2, 20), (16, 9, 3, 20), (16, 9, 4, 20), (16, 9, 5, 20),
   (16, 9, 6, 20), (16, 9, 7, 20), (16, 10, 9, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_11_2_c0_pass :
    ∀ e ∈ certRowsW_16_11_2_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastW_sound 2 64 11 2 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_16_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 13), (16, 11, 1, 13), (16, 11, 2, 13), (16, 11, 3, 13), (16, 11, 4, 13),
   (16, 11, 5, 13), (16, 11, 6, 13), (16, 11, 7, 13), (16, 11, 8, 13), (16, 11, 9, 13),
   (16, 12, 11, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_6_1_c0_pass :
    ∀ e ∈ certRowsW_16_6_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_16_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6), (16, 13, 5, 6),
   (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6), (16, 14, 5, 2),
   (16, 14, 10, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_6_1_c1_pass :
    ∀ e ∈ certRowsW_16_6_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 6 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_8_1_c0_pass :
    ∀ e ∈ certRowsW_16_8_1_c0, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((8 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 8 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c0 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22), (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31),
   (16, 4, 3, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_8_1_c1_pass :
    ∀ e ∈ certRowsW_16_8_1_c1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((8 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 8 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c1 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 5, 0, 30), (16, 5, 1, 30), (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28),
   (16, 6, 1, 28), (16, 6, 2, 28), (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_8_1_c2_pass :
    ∀ e ∈ certRowsW_16_8_1_c2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((8 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 8 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c2 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 7, 0, 25), (16, 7, 1, 25), (16, 7, 2, 25), (16, 7, 3, 25), (16, 7, 4, 25), (16, 7, 5, 25),
   (16, 7, 6, 20), (16, 8, 0, 23), (16, 8, 1, 23), (16, 8, 2, 23), (16, 8, 3, 23), (16, 8, 4, 23),
   (16, 8, 5, 23), (16, 8, 6, 23), (16, 8, 7, 17)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_8_1_c3_pass :
    ∀ e ∈ certRowsW_16_8_1_c3, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((8 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 8 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c3 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 9, 0, 19), (16, 9, 1, 19), (16, 9, 2, 19), (16, 9, 3, 19), (16, 9, 4, 19), (16, 9, 5, 19),
   (16, 9, 6, 19), (16, 9, 7, 19), (16, 9, 8, 15), (16, 10, 0, 16), (16, 10, 1, 16),
   (16, 10, 2, 16), (16, 10, 3, 16), (16, 10, 4, 16), (16, 10, 5, 16), (16, 10, 6, 16),
   (16, 10, 7, 16), (16, 10, 8, 16), (16, 10, 9, 11)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_8_1_c4_pass :
    ∀ e ∈ certRowsW_16_8_1_c4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((8 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 8 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c4 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 11, 0, 12), (16, 11, 1, 12), (16, 11, 2, 12), (16, 11, 3, 12), (16, 11, 4, 12),
   (16, 11, 5, 12), (16, 11, 6, 12), (16, 11, 7, 12), (16, 11, 8, 12), (16, 11, 9, 12),
   (16, 11, 10, 8), (16, 12, 0, 9), (16, 12, 1, 9), (16, 12, 2, 9), (16, 12, 3, 9), (16, 12, 4, 9),
   (16, 12, 5, 9), (16, 12, 6, 9), (16, 12, 7, 9), (16, 12, 8, 9), (16, 12, 9, 9), (16, 12, 10, 9),
   (16, 12, 11, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_8_1_c5_pass :
    ∀ e ∈ certRowsW_16_8_1_c5, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((8 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 8 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c5 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certRowsW_16_8_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 5), (16, 13, 1, 5), (16, 13, 2, 5), (16, 13, 3, 5), (16, 13, 4, 5), (16, 13, 5, 5),
   (16, 13, 6, 5), (16, 13, 7, 5), (16, 13, 8, 5), (16, 13, 9, 5), (16, 13, 10, 5),
   (16, 13, 11, 4), (16, 13, 12, 1), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 1), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 0), (16, 14, 11, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem certRowsW_16_8_1_c6_pass :
    ∀ e ∈ certRowsW_16_8_1_c6, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((8 : ℚ)) := by
  have h := rppPassTableFastW_sound 2 64 8 1 (by norm_num) (by norm_num) (by norm_num) certRowsW_16_8_1_c6 (by decide +kernel)
  rwa [show (((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((8 : ℚ)) by norm_num] at h

def certTableW_16 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((5 : ℚ) / 8, certRowsW_16_5_8_c0),
  ((3 : ℚ) / 4, certRowsW_16_3_4_c0),
  ((3 : ℚ) / 4, certRowsW_16_3_4_c1),
  ((3 : ℚ) / 4, certRowsW_16_3_4_c2),
  ((7 : ℚ) / 8, certRowsW_16_7_8_c0),
  ((7 : ℚ) / 8, certRowsW_16_7_8_c1),
  ((7 : ℚ) / 8, certRowsW_16_7_8_c2),
  ((1 : ℚ), certRowsW_16_1_1_c0),
  ((1 : ℚ), certRowsW_16_1_1_c1),
  ((1 : ℚ), certRowsW_16_1_1_c2),
  ((1 : ℚ), certRowsW_16_1_1_c3),
  ((9 : ℚ) / 8, certRowsW_16_9_8_c0),
  ((9 : ℚ) / 8, certRowsW_16_9_8_c1),
  ((9 : ℚ) / 8, certRowsW_16_9_8_c2),
  ((5 : ℚ) / 4, certRowsW_16_5_4_c0),
  ((5 : ℚ) / 4, certRowsW_16_5_4_c1),
  ((5 : ℚ) / 4, certRowsW_16_5_4_c2),
  ((11 : ℚ) / 8, certRowsW_16_11_8_c0),
  ((3 : ℚ) / 2, certRowsW_16_3_2_c0),
  ((3 : ℚ) / 2, certRowsW_16_3_2_c1),
  ((3 : ℚ) / 2, certRowsW_16_3_2_c2),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c0),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c1),
  ((13 : ℚ) / 8, certRowsW_16_13_8_c2),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c0),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c1),
  ((15 : ℚ) / 8, certRowsW_16_15_8_c2),
  ((2 : ℚ), certRowsW_16_2_1_c0),
  ((2 : ℚ), certRowsW_16_2_1_c1),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c0),
  ((17 : ℚ) / 8, certRowsW_16_17_8_c1),
  ((9 : ℚ) / 4, certRowsW_16_9_4_c0),
  ((9 : ℚ) / 4, certRowsW_16_9_4_c1),
  ((19 : ℚ) / 8, certRowsW_16_19_8_c0),
  ((5 : ℚ) / 2, certRowsW_16_5_2_c0),
  ((5 : ℚ) / 2, certRowsW_16_5_2_c1),
  ((5 : ℚ) / 2, certRowsW_16_5_2_c2),
  ((11 : ℚ) / 4, certRowsW_16_11_4_c0),
  ((3 : ℚ), certRowsW_16_3_1_c0),
  ((3 : ℚ), certRowsW_16_3_1_c1),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_16_13_4_c1),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c0),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c1),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c2),
  ((7 : ℚ) / 2, certRowsW_16_7_2_c3),
  ((15 : ℚ) / 4, certRowsW_16_15_4_c0),
  ((4 : ℚ), certRowsW_16_4_1_c0),
  ((4 : ℚ), certRowsW_16_4_1_c1),
  ((9 : ℚ) / 2, certRowsW_16_9_2_c0),
  ((5 : ℚ), certRowsW_16_5_1_c0),
  ((5 : ℚ), certRowsW_16_5_1_c1),
  ((11 : ℚ) / 2, certRowsW_16_11_2_c0),
  ((6 : ℚ), certRowsW_16_6_1_c0),
  ((6 : ℚ), certRowsW_16_6_1_c1),
  ((8 : ℚ), certRowsW_16_8_1_c0),
  ((8 : ℚ), certRowsW_16_8_1_c1),
  ((8 : ℚ), certRowsW_16_8_1_c2),
  ((8 : ℚ), certRowsW_16_8_1_c3),
  ((8 : ℚ), certRowsW_16_8_1_c4),
  ((8 : ℚ), certRowsW_16_8_1_c5),
  ((8 : ℚ), certRowsW_16_8_1_c6)
]

theorem certTableW_16_pass :
    ∀ p ∈ certTableW_16, ∀ e ∈ p.2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 p.1 := by
  intro p hp e he
  simp only [certTableW_16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_16_5_8_c0_pass e he
  · exact certRowsW_16_3_4_c0_pass e he
  · exact certRowsW_16_3_4_c1_pass e he
  · exact certRowsW_16_3_4_c2_pass e he
  · exact certRowsW_16_7_8_c0_pass e he
  · exact certRowsW_16_7_8_c1_pass e he
  · exact certRowsW_16_7_8_c2_pass e he
  · exact certRowsW_16_1_1_c0_pass e he
  · exact certRowsW_16_1_1_c1_pass e he
  · exact certRowsW_16_1_1_c2_pass e he
  · exact certRowsW_16_1_1_c3_pass e he
  · exact certRowsW_16_9_8_c0_pass e he
  · exact certRowsW_16_9_8_c1_pass e he
  · exact certRowsW_16_9_8_c2_pass e he
  · exact certRowsW_16_5_4_c0_pass e he
  · exact certRowsW_16_5_4_c1_pass e he
  · exact certRowsW_16_5_4_c2_pass e he
  · exact certRowsW_16_11_8_c0_pass e he
  · exact certRowsW_16_3_2_c0_pass e he
  · exact certRowsW_16_3_2_c1_pass e he
  · exact certRowsW_16_3_2_c2_pass e he
  · exact certRowsW_16_13_8_c0_pass e he
  · exact certRowsW_16_13_8_c1_pass e he
  · exact certRowsW_16_13_8_c2_pass e he
  · exact certRowsW_16_15_8_c0_pass e he
  · exact certRowsW_16_15_8_c1_pass e he
  · exact certRowsW_16_15_8_c2_pass e he
  · exact certRowsW_16_2_1_c0_pass e he
  · exact certRowsW_16_2_1_c1_pass e he
  · exact certRowsW_16_17_8_c0_pass e he
  · exact certRowsW_16_17_8_c1_pass e he
  · exact certRowsW_16_9_4_c0_pass e he
  · exact certRowsW_16_9_4_c1_pass e he
  · exact certRowsW_16_19_8_c0_pass e he
  · exact certRowsW_16_5_2_c0_pass e he
  · exact certRowsW_16_5_2_c1_pass e he
  · exact certRowsW_16_5_2_c2_pass e he
  · exact certRowsW_16_11_4_c0_pass e he
  · exact certRowsW_16_3_1_c0_pass e he
  · exact certRowsW_16_3_1_c1_pass e he
  · exact certRowsW_16_13_4_c0_pass e he
  · exact certRowsW_16_13_4_c1_pass e he
  · exact certRowsW_16_7_2_c0_pass e he
  · exact certRowsW_16_7_2_c1_pass e he
  · exact certRowsW_16_7_2_c2_pass e he
  · exact certRowsW_16_7_2_c3_pass e he
  · exact certRowsW_16_15_4_c0_pass e he
  · exact certRowsW_16_4_1_c0_pass e he
  · exact certRowsW_16_4_1_c1_pass e he
  · exact certRowsW_16_9_2_c0_pass e he
  · exact certRowsW_16_5_1_c0_pass e he
  · exact certRowsW_16_5_1_c1_pass e he
  · exact certRowsW_16_11_2_c0_pass e he
  · exact certRowsW_16_6_1_c0_pass e he
  · exact certRowsW_16_6_1_c1_pass e he
  · exact certRowsW_16_8_1_c0_pass e he
  · exact certRowsW_16_8_1_c1_pass e he
  · exact certRowsW_16_8_1_c2_pass e he
  · exact certRowsW_16_8_1_c3_pass e he
  · exact certRowsW_16_8_1_c4_pass e he
  · exact certRowsW_16_8_1_c5_pass e he
  · exact certRowsW_16_8_1_c6_pass e he

/-! ## Per-Slice Tables (`n = 16`) -/

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 5/8`, `M = 64`. -/
def tableRppW_16_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 31), (16, 2, 1, 19), (16, 3, 0, 33), (16, 3, 1, 33), (16, 3, 2, 23),
   (16, 4, 0, 34), (16, 4, 1, 34), (16, 4, 2, 34), (16, 4, 3, 25), (16, 5, 0, 34), (16, 5, 1, 34),
   (16, 5, 2, 34), (16, 5, 3, 34), (16, 5, 4, 26), (16, 6, 0, 32), (16, 6, 1, 32), (16, 6, 2, 32),
   (16, 6, 3, 32), (16, 6, 4, 32), (16, 6, 5, 26), (16, 7, 0, 30), (16, 7, 1, 30), (16, 7, 2, 30),
   (16, 7, 3, 30), (16, 7, 4, 30), (16, 7, 5, 30), (16, 7, 6, 24), (16, 8, 0, 27), (16, 8, 1, 27),
   (16, 8, 2, 27), (16, 8, 3, 27), (16, 8, 4, 27), (16, 8, 5, 27), (16, 8, 6, 27), (16, 8, 7, 22),
   (16, 9, 0, 24), (16, 9, 1, 24), (16, 9, 2, 24), (16, 9, 3, 24), (16, 9, 4, 24), (16, 9, 5, 24),
   (16, 9, 6, 24), (16, 9, 7, 24), (16, 9, 8, 19), (16, 10, 0, 21), (16, 10, 1, 21),
   (16, 10, 2, 21), (16, 10, 3, 21), (16, 10, 4, 21), (16, 10, 5, 21), (16, 10, 6, 21),
   (16, 10, 7, 21), (16, 10, 8, 21), (16, 10, 9, 16), (16, 11, 0, 17), (16, 11, 1, 17),
   (16, 11, 2, 17), (16, 11, 3, 17), (16, 11, 4, 17), (16, 11, 5, 17), (16, 11, 6, 17),
   (16, 11, 7, 17), (16, 11, 8, 17), (16, 11, 9, 17), (16, 11, 10, 13), (16, 12, 0, 13),
   (16, 12, 1, 13), (16, 12, 2, 13), (16, 12, 3, 13), (16, 12, 4, 13), (16, 12, 5, 13),
   (16, 12, 6, 13), (16, 12, 7, 13), (16, 12, 8, 13), (16, 12, 9, 13), (16, 12, 10, 13),
   (16, 12, 11, 9), (16, 13, 0, 9), (16, 13, 1, 9), (16, 13, 2, 9), (16, 13, 3, 9), (16, 13, 4, 9),
   (16, 13, 5, 9), (16, 13, 6, 9), (16, 13, 7, 9), (16, 13, 8, 9), (16, 13, 9, 9), (16, 13, 10, 9),
   (16, 13, 11, 7), (16, 13, 12, 5), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 2), (16, 14, 12, 2), (16, 14, 13, 1)]

theorem tableRppW_16_5_8_pass :
    ∀ e ∈ tableRppW_16_5_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 3/4`, `M = 64`. -/
def tableRppW_16_3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 31), (16, 2, 1, 19), (16, 3, 0, 33), (16, 3, 1, 33), (16, 3, 2, 23),
   (16, 4, 0, 34), (16, 4, 1, 34), (16, 4, 2, 34), (16, 4, 3, 25), (16, 5, 0, 34), (16, 5, 1, 34),
   (16, 5, 2, 34), (16, 5, 3, 34), (16, 5, 4, 26), (16, 6, 0, 32), (16, 6, 1, 32), (16, 6, 2, 32),
   (16, 6, 3, 32), (16, 6, 4, 32), (16, 6, 5, 26), (16, 7, 0, 30), (16, 7, 1, 30), (16, 7, 2, 30),
   (16, 7, 3, 30), (16, 7, 4, 30), (16, 7, 5, 30), (16, 7, 6, 24), (16, 8, 0, 27), (16, 8, 1, 27),
   (16, 8, 2, 27), (16, 8, 3, 27), (16, 8, 4, 27), (16, 8, 5, 27), (16, 8, 6, 27), (16, 8, 7, 22),
   (16, 9, 0, 24), (16, 9, 1, 24), (16, 9, 2, 24), (16, 9, 3, 24), (16, 9, 4, 24), (16, 9, 5, 24),
   (16, 9, 6, 24), (16, 9, 7, 24), (16, 9, 8, 19), (16, 10, 0, 20), (16, 10, 1, 20),
   (16, 10, 2, 20), (16, 10, 3, 20), (16, 10, 4, 20), (16, 10, 5, 20), (16, 10, 6, 20),
   (16, 10, 7, 20), (16, 10, 8, 20), (16, 10, 9, 16), (16, 11, 0, 17), (16, 11, 1, 17),
   (16, 11, 2, 17), (16, 11, 3, 17), (16, 11, 4, 17), (16, 11, 5, 17), (16, 11, 6, 17),
   (16, 11, 7, 17), (16, 11, 8, 17), (16, 11, 9, 17), (16, 11, 10, 12), (16, 12, 0, 13),
   (16, 12, 1, 13), (16, 12, 2, 13), (16, 12, 3, 13), (16, 12, 4, 13), (16, 12, 5, 13),
   (16, 12, 6, 13), (16, 12, 7, 13), (16, 12, 8, 13), (16, 12, 9, 13), (16, 12, 10, 13),
   (16, 12, 11, 9), (16, 13, 0, 9), (16, 13, 1, 9), (16, 13, 2, 9), (16, 13, 3, 9), (16, 13, 4, 9),
   (16, 13, 5, 9), (16, 13, 6, 9), (16, 13, 7, 9), (16, 13, 8, 9), (16, 13, 9, 9), (16, 13, 10, 9),
   (16, 13, 11, 7), (16, 13, 12, 5), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 2), (16, 14, 12, 2), (16, 14, 13, 1)]

theorem tableRppW_16_3_4_pass :
    ∀ e ∈ tableRppW_16_3_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 7/8`, `M = 64`. -/
def tableRppW_16_7_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 31), (16, 2, 1, 19), (16, 3, 0, 33), (16, 3, 1, 33), (16, 3, 2, 23),
   (16, 4, 0, 34), (16, 4, 1, 34), (16, 4, 2, 34), (16, 4, 3, 25), (16, 5, 0, 33), (16, 5, 1, 33),
   (16, 5, 2, 33), (16, 5, 3, 33), (16, 5, 4, 26), (16, 6, 0, 32), (16, 6, 1, 32), (16, 6, 2, 32),
   (16, 6, 3, 32), (16, 6, 4, 32), (16, 6, 5, 25), (16, 7, 0, 30), (16, 7, 1, 30), (16, 7, 2, 30),
   (16, 7, 3, 30), (16, 7, 4, 30), (16, 7, 5, 30), (16, 7, 6, 24), (16, 8, 0, 27), (16, 8, 1, 27),
   (16, 8, 2, 27), (16, 8, 3, 27), (16, 8, 4, 27), (16, 8, 5, 27), (16, 8, 6, 27), (16, 8, 7, 22),
   (16, 9, 0, 24), (16, 9, 1, 24), (16, 9, 2, 24), (16, 9, 3, 24), (16, 9, 4, 24), (16, 9, 5, 24),
   (16, 9, 6, 24), (16, 9, 7, 24), (16, 9, 8, 19), (16, 10, 0, 20), (16, 10, 1, 20),
   (16, 10, 2, 20), (16, 10, 3, 20), (16, 10, 4, 20), (16, 10, 5, 20), (16, 10, 6, 20),
   (16, 10, 7, 20), (16, 10, 8, 20), (16, 10, 9, 16), (16, 11, 0, 16), (16, 11, 1, 16),
   (16, 11, 2, 16), (16, 11, 3, 16), (16, 11, 4, 16), (16, 11, 5, 16), (16, 11, 6, 16),
   (16, 11, 7, 16), (16, 11, 8, 16), (16, 11, 9, 16), (16, 11, 10, 12), (16, 12, 0, 12),
   (16, 12, 1, 12), (16, 12, 2, 12), (16, 12, 3, 12), (16, 12, 4, 12), (16, 12, 5, 12),
   (16, 12, 6, 12), (16, 12, 7, 12), (16, 12, 8, 12), (16, 12, 9, 12), (16, 12, 10, 12),
   (16, 12, 11, 8), (16, 13, 0, 8), (16, 13, 1, 8), (16, 13, 2, 8), (16, 13, 3, 8), (16, 13, 4, 8),
   (16, 13, 5, 8), (16, 13, 6, 8), (16, 13, 7, 8), (16, 13, 8, 8), (16, 13, 9, 8), (16, 13, 10, 8),
   (16, 13, 11, 7), (16, 13, 12, 4), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 2), (16, 14, 12, 2), (16, 14, 13, 0)]

theorem tableRppW_16_7_8_pass :
    ∀ e ∈ tableRppW_16_7_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 1/1`, `M = 64`. -/
def tableRppW_16_1_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 31), (16, 2, 1, 19), (16, 3, 0, 33), (16, 3, 1, 33), (16, 3, 2, 23),
   (16, 4, 0, 34), (16, 4, 1, 34), (16, 4, 2, 34), (16, 4, 3, 25), (16, 5, 0, 33), (16, 5, 1, 33),
   (16, 5, 2, 33), (16, 5, 3, 33), (16, 5, 4, 26), (16, 6, 0, 32), (16, 6, 1, 32), (16, 6, 2, 32),
   (16, 6, 3, 32), (16, 6, 4, 32), (16, 6, 5, 25), (16, 7, 0, 29), (16, 7, 1, 29), (16, 7, 2, 29),
   (16, 7, 3, 29), (16, 7, 4, 29), (16, 7, 5, 29), (16, 7, 6, 24), (16, 8, 0, 27), (16, 8, 1, 27),
   (16, 8, 2, 27), (16, 8, 3, 27), (16, 8, 4, 27), (16, 8, 5, 27), (16, 8, 6, 27), (16, 8, 7, 21),
   (16, 9, 0, 23), (16, 9, 1, 23), (16, 9, 2, 23), (16, 9, 3, 23), (16, 9, 4, 23), (16, 9, 5, 23),
   (16, 9, 6, 23), (16, 9, 7, 23), (16, 9, 8, 19), (16, 10, 0, 20), (16, 10, 1, 20),
   (16, 10, 2, 20), (16, 10, 3, 20), (16, 10, 4, 20), (16, 10, 5, 20), (16, 10, 6, 20),
   (16, 10, 7, 20), (16, 10, 8, 20), (16, 10, 9, 15), (16, 11, 0, 16), (16, 11, 1, 16),
   (16, 11, 2, 16), (16, 11, 3, 16), (16, 11, 4, 16), (16, 11, 5, 16), (16, 11, 6, 16),
   (16, 11, 7, 16), (16, 11, 8, 16), (16, 11, 9, 16), (16, 11, 10, 12), (16, 12, 0, 12),
   (16, 12, 1, 12), (16, 12, 2, 12), (16, 12, 3, 12), (16, 12, 4, 12), (16, 12, 5, 12),
   (16, 12, 6, 12), (16, 12, 7, 12), (16, 12, 8, 12), (16, 12, 9, 12), (16, 12, 10, 12),
   (16, 12, 11, 8), (16, 13, 0, 8), (16, 13, 1, 8), (16, 13, 2, 8), (16, 13, 3, 8), (16, 13, 4, 8),
   (16, 13, 5, 8), (16, 13, 6, 8), (16, 13, 7, 8), (16, 13, 8, 8), (16, 13, 9, 8), (16, 13, 10, 8),
   (16, 13, 11, 7), (16, 13, 12, 4), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 2), (16, 14, 12, 1), (16, 14, 13, 0)]

theorem tableRppW_16_1_1_pass :
    ∀ e ∈ tableRppW_16_1_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((1 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 9/8`, `M = 64`. -/
def tableRppW_16_9_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 33), (16, 3, 1, 33), (16, 3, 2, 22),
   (16, 4, 0, 33), (16, 4, 1, 33), (16, 4, 2, 33), (16, 4, 3, 25), (16, 5, 0, 33), (16, 5, 1, 33),
   (16, 5, 2, 33), (16, 5, 3, 33), (16, 5, 4, 25), (16, 6, 0, 31), (16, 6, 1, 31), (16, 6, 2, 31),
   (16, 6, 3, 31), (16, 6, 4, 31), (16, 6, 5, 25), (16, 7, 0, 29), (16, 7, 1, 29), (16, 7, 2, 29),
   (16, 7, 3, 29), (16, 7, 4, 29), (16, 7, 5, 29), (16, 7, 6, 23), (16, 8, 0, 26), (16, 8, 1, 26),
   (16, 8, 2, 26), (16, 8, 3, 26), (16, 8, 4, 26), (16, 8, 5, 26), (16, 8, 6, 26), (16, 8, 7, 21),
   (16, 9, 0, 23), (16, 9, 1, 23), (16, 9, 2, 23), (16, 9, 3, 23), (16, 9, 4, 23), (16, 9, 5, 23),
   (16, 9, 6, 23), (16, 9, 7, 23), (16, 9, 8, 18), (16, 10, 0, 20), (16, 10, 1, 20),
   (16, 10, 2, 20), (16, 10, 3, 20), (16, 10, 4, 20), (16, 10, 5, 20), (16, 10, 6, 20),
   (16, 10, 7, 20), (16, 10, 8, 20), (16, 10, 9, 15), (16, 11, 0, 16), (16, 11, 1, 16),
   (16, 11, 2, 16), (16, 11, 3, 16), (16, 11, 4, 16), (16, 11, 5, 16), (16, 11, 6, 16),
   (16, 11, 7, 16), (16, 11, 8, 16), (16, 11, 9, 16), (16, 11, 10, 12), (16, 12, 0, 12),
   (16, 12, 1, 12), (16, 12, 2, 12), (16, 12, 3, 12), (16, 12, 4, 12), (16, 12, 5, 12),
   (16, 12, 6, 12), (16, 12, 7, 12), (16, 12, 8, 12), (16, 12, 9, 12), (16, 12, 10, 12),
   (16, 12, 11, 8), (16, 13, 0, 8), (16, 13, 1, 8), (16, 13, 2, 8), (16, 13, 3, 8), (16, 13, 4, 8),
   (16, 13, 5, 8), (16, 13, 6, 8), (16, 13, 7, 8), (16, 13, 8, 8), (16, 13, 9, 8), (16, 13, 10, 8),
   (16, 13, 11, 7), (16, 13, 12, 4), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 2), (16, 14, 12, 1), (16, 14, 13, 0)]

theorem tableRppW_16_9_8_pass :
    ∀ e ∈ tableRppW_16_9_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 5/4`, `M = 64`. -/
def tableRppW_16_5_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 32), (16, 3, 1, 32), (16, 3, 2, 22),
   (16, 4, 0, 33), (16, 4, 1, 33), (16, 4, 2, 33), (16, 4, 3, 24), (16, 5, 0, 33), (16, 5, 1, 33),
   (16, 5, 2, 33), (16, 5, 3, 33), (16, 5, 4, 25), (16, 6, 0, 31), (16, 6, 1, 31), (16, 6, 2, 31),
   (16, 6, 3, 31), (16, 6, 4, 31), (16, 6, 5, 25), (16, 7, 0, 29), (16, 7, 1, 29), (16, 7, 2, 29),
   (16, 7, 3, 29), (16, 7, 4, 29), (16, 7, 5, 29), (16, 7, 6, 23), (16, 8, 0, 26), (16, 8, 1, 26),
   (16, 8, 2, 26), (16, 8, 3, 26), (16, 8, 4, 26), (16, 8, 5, 26), (16, 8, 6, 26), (16, 8, 7, 21),
   (16, 9, 0, 23), (16, 9, 1, 23), (16, 9, 2, 23), (16, 9, 3, 23), (16, 9, 4, 23), (16, 9, 5, 23),
   (16, 9, 6, 23), (16, 9, 7, 23), (16, 9, 8, 18), (16, 10, 0, 19), (16, 10, 1, 19),
   (16, 10, 2, 19), (16, 10, 3, 19), (16, 10, 4, 19), (16, 10, 5, 19), (16, 10, 6, 19),
   (16, 10, 7, 19), (16, 10, 8, 19), (16, 10, 9, 15), (16, 11, 0, 16), (16, 11, 1, 16),
   (16, 11, 2, 16), (16, 11, 3, 16), (16, 11, 4, 16), (16, 11, 5, 16), (16, 11, 6, 16),
   (16, 11, 7, 16), (16, 11, 8, 16), (16, 11, 9, 16), (16, 11, 10, 11), (16, 12, 0, 12),
   (16, 12, 1, 12), (16, 12, 2, 12), (16, 12, 3, 12), (16, 12, 4, 12), (16, 12, 5, 12),
   (16, 12, 6, 12), (16, 12, 7, 12), (16, 12, 8, 12), (16, 12, 9, 12), (16, 12, 10, 12),
   (16, 12, 11, 8), (16, 13, 0, 8), (16, 13, 1, 8), (16, 13, 2, 8), (16, 13, 3, 8), (16, 13, 4, 8),
   (16, 13, 5, 8), (16, 13, 6, 8), (16, 13, 7, 8), (16, 13, 8, 8), (16, 13, 9, 8), (16, 13, 10, 8),
   (16, 13, 11, 6), (16, 13, 12, 4), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 2), (16, 14, 12, 1), (16, 14, 13, 0)]

theorem tableRppW_16_5_4_pass :
    ∀ e ∈ tableRppW_16_5_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 11/8`, `M = 64`. -/
def tableRppW_16_11_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 32), (16, 3, 1, 32), (16, 3, 2, 22),
   (16, 4, 0, 33), (16, 4, 1, 33), (16, 4, 2, 33), (16, 4, 3, 24), (16, 5, 0, 32), (16, 5, 1, 32),
   (16, 5, 2, 32), (16, 5, 3, 32), (16, 5, 4, 25), (16, 6, 0, 31), (16, 6, 1, 31), (16, 6, 2, 31),
   (16, 6, 3, 31), (16, 6, 4, 31), (16, 6, 5, 24), (16, 7, 0, 29), (16, 7, 1, 29), (16, 7, 2, 29),
   (16, 7, 3, 29), (16, 7, 4, 29), (16, 7, 5, 29), (16, 7, 6, 23), (16, 8, 0, 26), (16, 8, 1, 26),
   (16, 8, 2, 26), (16, 8, 3, 26), (16, 8, 4, 26), (16, 8, 5, 26), (16, 8, 6, 26), (16, 8, 7, 21),
   (16, 9, 0, 23), (16, 9, 1, 23), (16, 9, 2, 23), (16, 9, 3, 23), (16, 9, 4, 23), (16, 9, 5, 23),
   (16, 9, 6, 23), (16, 9, 7, 23), (16, 9, 8, 18), (16, 10, 0, 19), (16, 10, 1, 19),
   (16, 10, 2, 19), (16, 10, 3, 19), (16, 10, 4, 19), (16, 10, 5, 19), (16, 10, 6, 19),
   (16, 10, 7, 19), (16, 10, 8, 19), (16, 10, 9, 15), (16, 11, 0, 15), (16, 11, 1, 15),
   (16, 11, 2, 15), (16, 11, 3, 15), (16, 11, 4, 15), (16, 11, 5, 15), (16, 11, 6, 15),
   (16, 11, 7, 15), (16, 11, 8, 15), (16, 11, 9, 15), (16, 11, 10, 11), (16, 12, 0, 11),
   (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11), (16, 12, 5, 11),
   (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11), (16, 12, 10, 11),
   (16, 12, 11, 7), (16, 13, 0, 8), (16, 13, 1, 8), (16, 13, 2, 8), (16, 13, 3, 8), (16, 13, 4, 8),
   (16, 13, 5, 8), (16, 13, 6, 8), (16, 13, 7, 8), (16, 13, 8, 8), (16, 13, 9, 8), (16, 13, 10, 8),
   (16, 13, 11, 6), (16, 13, 12, 3), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 2), (16, 14, 12, 1), (16, 14, 13, 0)]

theorem tableRppW_16_11_8_pass :
    ∀ e ∈ tableRppW_16_11_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 3/2`, `M = 64`. -/
def tableRppW_16_3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 32), (16, 3, 1, 32), (16, 3, 2, 22),
   (16, 4, 0, 33), (16, 4, 1, 33), (16, 4, 2, 33), (16, 4, 3, 24), (16, 5, 0, 32), (16, 5, 1, 32),
   (16, 5, 2, 32), (16, 5, 3, 32), (16, 5, 4, 25), (16, 6, 0, 31), (16, 6, 1, 31), (16, 6, 2, 31),
   (16, 6, 3, 31), (16, 6, 4, 31), (16, 6, 5, 24), (16, 7, 0, 29), (16, 7, 1, 29), (16, 7, 2, 29),
   (16, 7, 3, 29), (16, 7, 4, 29), (16, 7, 5, 29), (16, 7, 6, 23), (16, 8, 0, 26), (16, 8, 1, 26),
   (16, 8, 2, 26), (16, 8, 3, 26), (16, 8, 4, 26), (16, 8, 5, 26), (16, 8, 6, 26), (16, 8, 7, 21),
   (16, 9, 0, 23), (16, 9, 1, 23), (16, 9, 2, 23), (16, 9, 3, 23), (16, 9, 4, 23), (16, 9, 5, 23),
   (16, 9, 6, 23), (16, 9, 7, 23), (16, 9, 8, 18), (16, 10, 0, 19), (16, 10, 1, 19),
   (16, 10, 2, 19), (16, 10, 3, 19), (16, 10, 4, 19), (16, 10, 5, 19), (16, 10, 6, 19),
   (16, 10, 7, 19), (16, 10, 8, 19), (16, 10, 9, 15), (16, 11, 0, 15), (16, 11, 1, 15),
   (16, 11, 2, 15), (16, 11, 3, 15), (16, 11, 4, 15), (16, 11, 5, 15), (16, 11, 6, 15),
   (16, 11, 7, 15), (16, 11, 8, 15), (16, 11, 9, 15), (16, 11, 10, 11), (16, 12, 0, 11),
   (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11), (16, 12, 5, 11),
   (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11), (16, 12, 10, 11),
   (16, 12, 11, 7), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 6), (16, 13, 12, 3), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 2), (16, 14, 12, 1)]

theorem tableRppW_16_3_2_pass :
    ∀ e ∈ tableRppW_16_3_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 13/8`, `M = 64`. -/
def tableRppW_16_13_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 32), (16, 3, 1, 32), (16, 3, 2, 22),
   (16, 4, 0, 33), (16, 4, 1, 33), (16, 4, 2, 33), (16, 4, 3, 24), (16, 5, 0, 32), (16, 5, 1, 32),
   (16, 5, 2, 32), (16, 5, 3, 32), (16, 5, 4, 25), (16, 6, 0, 31), (16, 6, 1, 31), (16, 6, 2, 31),
   (16, 6, 3, 31), (16, 6, 4, 31), (16, 6, 5, 24), (16, 7, 0, 28), (16, 7, 1, 28), (16, 7, 2, 28),
   (16, 7, 3, 28), (16, 7, 4, 28), (16, 7, 5, 28), (16, 7, 6, 23), (16, 8, 0, 26), (16, 8, 1, 26),
   (16, 8, 2, 26), (16, 8, 3, 26), (16, 8, 4, 26), (16, 8, 5, 26), (16, 8, 6, 26), (16, 8, 7, 20),
   (16, 9, 0, 22), (16, 9, 1, 22), (16, 9, 2, 22), (16, 9, 3, 22), (16, 9, 4, 22), (16, 9, 5, 22),
   (16, 9, 6, 22), (16, 9, 7, 22), (16, 9, 8, 18), (16, 10, 0, 19), (16, 10, 1, 19),
   (16, 10, 2, 19), (16, 10, 3, 19), (16, 10, 4, 19), (16, 10, 5, 19), (16, 10, 6, 19),
   (16, 10, 7, 19), (16, 10, 8, 19), (16, 10, 9, 14), (16, 11, 0, 15), (16, 11, 1, 15),
   (16, 11, 2, 15), (16, 11, 3, 15), (16, 11, 4, 15), (16, 11, 5, 15), (16, 11, 6, 15),
   (16, 11, 7, 15), (16, 11, 8, 15), (16, 11, 9, 15), (16, 11, 10, 11), (16, 12, 0, 11),
   (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11), (16, 12, 5, 11),
   (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11), (16, 12, 10, 11),
   (16, 12, 11, 7), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 6), (16, 13, 12, 3), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 1), (16, 14, 12, 1)]

theorem tableRppW_16_13_8_pass :
    ∀ e ∈ tableRppW_16_13_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 7/4`, `M = 64`. -/
def tableRppW_16_7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 32), (16, 3, 1, 32), (16, 3, 2, 22),
   (16, 4, 0, 32), (16, 4, 1, 32), (16, 4, 2, 32), (16, 4, 3, 24), (16, 5, 0, 32), (16, 5, 1, 32),
   (16, 5, 2, 32), (16, 5, 3, 32), (16, 5, 4, 24), (16, 6, 0, 30), (16, 6, 1, 30), (16, 6, 2, 30),
   (16, 6, 3, 30), (16, 6, 4, 30), (16, 6, 5, 24), (16, 7, 0, 28), (16, 7, 1, 28), (16, 7, 2, 28),
   (16, 7, 3, 28), (16, 7, 4, 28), (16, 7, 5, 28), (16, 7, 6, 22), (16, 8, 0, 25), (16, 8, 1, 25),
   (16, 8, 2, 25), (16, 8, 3, 25), (16, 8, 4, 25), (16, 8, 5, 25), (16, 8, 6, 25), (16, 8, 7, 20),
   (16, 9, 0, 22), (16, 9, 1, 22), (16, 9, 2, 22), (16, 9, 3, 22), (16, 9, 4, 22), (16, 9, 5, 22),
   (16, 9, 6, 22), (16, 9, 7, 22), (16, 9, 8, 17), (16, 10, 0, 19), (16, 10, 1, 19),
   (16, 10, 2, 19), (16, 10, 3, 19), (16, 10, 4, 19), (16, 10, 5, 19), (16, 10, 6, 19),
   (16, 10, 7, 19), (16, 10, 8, 19), (16, 10, 9, 14), (16, 11, 0, 15), (16, 11, 1, 15),
   (16, 11, 2, 15), (16, 11, 3, 15), (16, 11, 4, 15), (16, 11, 5, 15), (16, 11, 6, 15),
   (16, 11, 7, 15), (16, 11, 8, 15), (16, 11, 9, 15), (16, 11, 10, 11), (16, 12, 0, 11),
   (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11), (16, 12, 5, 11),
   (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11), (16, 12, 10, 11),
   (16, 12, 11, 7), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 6), (16, 13, 12, 3), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 1), (16, 14, 12, 1)]

theorem tableRppW_16_7_4_pass :
    ∀ e ∈ tableRppW_16_7_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 15/8`, `M = 64`. -/
def tableRppW_16_15_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 32), (16, 3, 1, 32), (16, 3, 2, 22),
   (16, 4, 0, 32), (16, 4, 1, 32), (16, 4, 2, 32), (16, 4, 3, 24), (16, 5, 0, 32), (16, 5, 1, 32),
   (16, 5, 2, 32), (16, 5, 3, 32), (16, 5, 4, 24), (16, 6, 0, 30), (16, 6, 1, 30), (16, 6, 2, 30),
   (16, 6, 3, 30), (16, 6, 4, 30), (16, 6, 5, 24), (16, 7, 0, 28), (16, 7, 1, 28), (16, 7, 2, 28),
   (16, 7, 3, 28), (16, 7, 4, 28), (16, 7, 5, 28), (16, 7, 6, 22), (16, 8, 0, 25), (16, 8, 1, 25),
   (16, 8, 2, 25), (16, 8, 3, 25), (16, 8, 4, 25), (16, 8, 5, 25), (16, 8, 6, 25), (16, 8, 7, 20),
   (16, 9, 0, 22), (16, 9, 1, 22), (16, 9, 2, 22), (16, 9, 3, 22), (16, 9, 4, 22), (16, 9, 5, 22),
   (16, 9, 6, 22), (16, 9, 7, 22), (16, 9, 8, 17), (16, 10, 0, 19), (16, 10, 1, 19),
   (16, 10, 2, 19), (16, 10, 3, 19), (16, 10, 4, 19), (16, 10, 5, 19), (16, 10, 6, 19),
   (16, 10, 7, 19), (16, 10, 8, 19), (16, 10, 9, 14), (16, 11, 0, 15), (16, 11, 1, 15),
   (16, 11, 2, 15), (16, 11, 3, 15), (16, 11, 4, 15), (16, 11, 5, 15), (16, 11, 6, 15),
   (16, 11, 7, 15), (16, 11, 8, 15), (16, 11, 9, 15), (16, 11, 10, 11), (16, 12, 0, 11),
   (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11), (16, 12, 5, 11),
   (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11), (16, 12, 10, 11),
   (16, 12, 11, 7), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 6), (16, 13, 12, 3), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 1), (16, 14, 12, 1)]

theorem tableRppW_16_15_8_pass :
    ∀ e ∈ tableRppW_16_15_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 2/1`, `M = 64`. -/
def tableRppW_16_2_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 32), (16, 4, 1, 32), (16, 4, 2, 32), (16, 4, 3, 23), (16, 5, 0, 32), (16, 5, 1, 32),
   (16, 5, 2, 32), (16, 5, 3, 32), (16, 5, 4, 24), (16, 6, 0, 30), (16, 6, 1, 30), (16, 6, 2, 30),
   (16, 6, 3, 30), (16, 6, 4, 30), (16, 6, 5, 24), (16, 7, 0, 28), (16, 7, 1, 28), (16, 7, 2, 28),
   (16, 7, 3, 28), (16, 7, 4, 28), (16, 7, 5, 28), (16, 7, 6, 22), (16, 8, 0, 25), (16, 8, 1, 25),
   (16, 8, 2, 25), (16, 8, 3, 25), (16, 8, 4, 25), (16, 8, 5, 25), (16, 8, 6, 25), (16, 8, 7, 20),
   (16, 9, 0, 22), (16, 9, 1, 22), (16, 9, 2, 22), (16, 9, 3, 22), (16, 9, 4, 22), (16, 9, 5, 22),
   (16, 9, 6, 22), (16, 9, 7, 22), (16, 9, 8, 17), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 14), (16, 11, 0, 15), (16, 11, 1, 15),
   (16, 11, 2, 15), (16, 11, 3, 15), (16, 11, 4, 15), (16, 11, 5, 15), (16, 11, 6, 15),
   (16, 11, 7, 15), (16, 11, 8, 15), (16, 11, 9, 15), (16, 11, 10, 10), (16, 12, 0, 11),
   (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11), (16, 12, 5, 11),
   (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11), (16, 12, 10, 11),
   (16, 12, 11, 7), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 6), (16, 13, 12, 3), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_2_1_pass :
    ∀ e ∈ tableRppW_16_2_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((2 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 17/8`, `M = 64`. -/
def tableRppW_16_17_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 32), (16, 4, 1, 32), (16, 4, 2, 32), (16, 4, 3, 23), (16, 5, 0, 31), (16, 5, 1, 31),
   (16, 5, 2, 31), (16, 5, 3, 31), (16, 5, 4, 24), (16, 6, 0, 30), (16, 6, 1, 30), (16, 6, 2, 30),
   (16, 6, 3, 30), (16, 6, 4, 30), (16, 6, 5, 23), (16, 7, 0, 28), (16, 7, 1, 28), (16, 7, 2, 28),
   (16, 7, 3, 28), (16, 7, 4, 28), (16, 7, 5, 28), (16, 7, 6, 22), (16, 8, 0, 25), (16, 8, 1, 25),
   (16, 8, 2, 25), (16, 8, 3, 25), (16, 8, 4, 25), (16, 8, 5, 25), (16, 8, 6, 25), (16, 8, 7, 20),
   (16, 9, 0, 22), (16, 9, 1, 22), (16, 9, 2, 22), (16, 9, 3, 22), (16, 9, 4, 22), (16, 9, 5, 22),
   (16, 9, 6, 22), (16, 9, 7, 22), (16, 9, 8, 17), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 14), (16, 11, 0, 15), (16, 11, 1, 15),
   (16, 11, 2, 15), (16, 11, 3, 15), (16, 11, 4, 15), (16, 11, 5, 15), (16, 11, 6, 15),
   (16, 11, 7, 15), (16, 11, 8, 15), (16, 11, 9, 15), (16, 11, 10, 10), (16, 12, 0, 11),
   (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11), (16, 12, 5, 11),
   (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11), (16, 12, 10, 11),
   (16, 12, 11, 7), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 5), (16, 13, 12, 3), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 2), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_17_8_pass :
    ∀ e ∈ tableRppW_16_17_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((17 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 9/4`, `M = 64`. -/
def tableRppW_16_9_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 32), (16, 4, 1, 32), (16, 4, 2, 32), (16, 4, 3, 23), (16, 5, 0, 31), (16, 5, 1, 31),
   (16, 5, 2, 31), (16, 5, 3, 31), (16, 5, 4, 24), (16, 6, 0, 30), (16, 6, 1, 30), (16, 6, 2, 30),
   (16, 6, 3, 30), (16, 6, 4, 30), (16, 6, 5, 23), (16, 7, 0, 28), (16, 7, 1, 28), (16, 7, 2, 28),
   (16, 7, 3, 28), (16, 7, 4, 28), (16, 7, 5, 28), (16, 7, 6, 22), (16, 8, 0, 25), (16, 8, 1, 25),
   (16, 8, 2, 25), (16, 8, 3, 25), (16, 8, 4, 25), (16, 8, 5, 25), (16, 8, 6, 25), (16, 8, 7, 20),
   (16, 9, 0, 22), (16, 9, 1, 22), (16, 9, 2, 22), (16, 9, 3, 22), (16, 9, 4, 22), (16, 9, 5, 22),
   (16, 9, 6, 22), (16, 9, 7, 22), (16, 9, 8, 17), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 14), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 10), (16, 12, 0, 11),
   (16, 12, 1, 11), (16, 12, 2, 11), (16, 12, 3, 11), (16, 12, 4, 11), (16, 12, 5, 11),
   (16, 12, 6, 11), (16, 12, 7, 11), (16, 12, 8, 11), (16, 12, 9, 11), (16, 12, 10, 11),
   (16, 12, 11, 6), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 5), (16, 13, 12, 3), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 1), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_9_4_pass :
    ∀ e ∈ tableRppW_16_9_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 19/8`, `M = 64`. -/
def tableRppW_16_19_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 32), (16, 4, 1, 32), (16, 4, 2, 32), (16, 4, 3, 23), (16, 5, 0, 31), (16, 5, 1, 31),
   (16, 5, 2, 31), (16, 5, 3, 31), (16, 5, 4, 24), (16, 6, 0, 30), (16, 6, 1, 30), (16, 6, 2, 30),
   (16, 6, 3, 30), (16, 6, 4, 30), (16, 6, 5, 23), (16, 7, 0, 27), (16, 7, 1, 27), (16, 7, 2, 27),
   (16, 7, 3, 27), (16, 7, 4, 27), (16, 7, 5, 27), (16, 7, 6, 22), (16, 8, 0, 25), (16, 8, 1, 25),
   (16, 8, 2, 25), (16, 8, 3, 25), (16, 8, 4, 25), (16, 8, 5, 25), (16, 8, 6, 25), (16, 8, 7, 19),
   (16, 9, 0, 22), (16, 9, 1, 22), (16, 9, 2, 22), (16, 9, 3, 22), (16, 9, 4, 22), (16, 9, 5, 22),
   (16, 9, 6, 22), (16, 9, 7, 22), (16, 9, 8, 17), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 14), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 10), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 6), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 1), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_19_8_pass :
    ∀ e ∈ tableRppW_16_19_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((19 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 5/2`, `M = 64`. -/
def tableRppW_16_5_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 32), (16, 4, 1, 32), (16, 4, 2, 32), (16, 4, 3, 23), (16, 5, 0, 31), (16, 5, 1, 31),
   (16, 5, 2, 31), (16, 5, 3, 31), (16, 5, 4, 24), (16, 6, 0, 30), (16, 6, 1, 30), (16, 6, 2, 30),
   (16, 6, 3, 30), (16, 6, 4, 30), (16, 6, 5, 23), (16, 7, 0, 27), (16, 7, 1, 27), (16, 7, 2, 27),
   (16, 7, 3, 27), (16, 7, 4, 27), (16, 7, 5, 27), (16, 7, 6, 22), (16, 8, 0, 25), (16, 8, 1, 25),
   (16, 8, 2, 25), (16, 8, 3, 25), (16, 8, 4, 25), (16, 8, 5, 25), (16, 8, 6, 25), (16, 8, 7, 19),
   (16, 9, 0, 21), (16, 9, 1, 21), (16, 9, 2, 21), (16, 9, 3, 21), (16, 9, 4, 21), (16, 9, 5, 21),
   (16, 9, 6, 21), (16, 9, 7, 21), (16, 9, 8, 17), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 13), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 10), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 6), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 1), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_5_2_pass :
    ∀ e ∈ tableRppW_16_5_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 21/8`, `M = 64`. -/
def tableRppW_16_21_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 31), (16, 5, 1, 31),
   (16, 5, 2, 31), (16, 5, 3, 31), (16, 5, 4, 23), (16, 6, 0, 29), (16, 6, 1, 29), (16, 6, 2, 29),
   (16, 6, 3, 29), (16, 6, 4, 29), (16, 6, 5, 23), (16, 7, 0, 27), (16, 7, 1, 27), (16, 7, 2, 27),
   (16, 7, 3, 27), (16, 7, 4, 27), (16, 7, 5, 27), (16, 7, 6, 21), (16, 8, 0, 24), (16, 8, 1, 24),
   (16, 8, 2, 24), (16, 8, 3, 24), (16, 8, 4, 24), (16, 8, 5, 24), (16, 8, 6, 24), (16, 8, 7, 19),
   (16, 9, 0, 21), (16, 9, 1, 21), (16, 9, 2, 21), (16, 9, 3, 21), (16, 9, 4, 21), (16, 9, 5, 21),
   (16, 9, 6, 21), (16, 9, 7, 21), (16, 9, 8, 16), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 13), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 10), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 6), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 1), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_21_8_pass :
    ∀ e ∈ tableRppW_16_21_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((21 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 11/4`, `M = 64`. -/
def tableRppW_16_11_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 31), (16, 5, 1, 31),
   (16, 5, 2, 31), (16, 5, 3, 31), (16, 5, 4, 23), (16, 6, 0, 29), (16, 6, 1, 29), (16, 6, 2, 29),
   (16, 6, 3, 29), (16, 6, 4, 29), (16, 6, 5, 23), (16, 7, 0, 27), (16, 7, 1, 27), (16, 7, 2, 27),
   (16, 7, 3, 27), (16, 7, 4, 27), (16, 7, 5, 27), (16, 7, 6, 21), (16, 8, 0, 24), (16, 8, 1, 24),
   (16, 8, 2, 24), (16, 8, 3, 24), (16, 8, 4, 24), (16, 8, 5, 24), (16, 8, 6, 24), (16, 8, 7, 19),
   (16, 9, 0, 21), (16, 9, 1, 21), (16, 9, 2, 21), (16, 9, 3, 21), (16, 9, 4, 21), (16, 9, 5, 21),
   (16, 9, 6, 21), (16, 9, 7, 21), (16, 9, 8, 16), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 13), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 10), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 6), (16, 13, 0, 7), (16, 13, 1, 7), (16, 13, 2, 7), (16, 13, 3, 7), (16, 13, 4, 7),
   (16, 13, 5, 7), (16, 13, 6, 7), (16, 13, 7, 7), (16, 13, 8, 7), (16, 13, 9, 7), (16, 13, 10, 7),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 2), (16, 14, 10, 1), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_11_4_pass :
    ∀ e ∈ tableRppW_16_11_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 23/8`, `M = 64`. -/
def tableRppW_16_23_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 31), (16, 5, 1, 31),
   (16, 5, 2, 31), (16, 5, 3, 31), (16, 5, 4, 23), (16, 6, 0, 29), (16, 6, 1, 29), (16, 6, 2, 29),
   (16, 6, 3, 29), (16, 6, 4, 29), (16, 6, 5, 23), (16, 7, 0, 27), (16, 7, 1, 27), (16, 7, 2, 27),
   (16, 7, 3, 27), (16, 7, 4, 27), (16, 7, 5, 27), (16, 7, 6, 21), (16, 8, 0, 24), (16, 8, 1, 24),
   (16, 8, 2, 24), (16, 8, 3, 24), (16, 8, 4, 24), (16, 8, 5, 24), (16, 8, 6, 24), (16, 8, 7, 19),
   (16, 9, 0, 21), (16, 9, 1, 21), (16, 9, 2, 21), (16, 9, 3, 21), (16, 9, 4, 21), (16, 9, 5, 21),
   (16, 9, 6, 21), (16, 9, 7, 21), (16, 9, 8, 16), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 13), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 10), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 6), (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6),
   (16, 13, 5, 6), (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_23_8_pass :
    ∀ e ∈ tableRppW_16_23_8, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((23 : ℚ) / 8) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 3/1`, `M = 64`. -/
def tableRppW_16_3_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 31), (16, 5, 1, 31),
   (16, 5, 2, 31), (16, 5, 3, 31), (16, 5, 4, 23), (16, 6, 0, 29), (16, 6, 1, 29), (16, 6, 2, 29),
   (16, 6, 3, 29), (16, 6, 4, 29), (16, 6, 5, 23), (16, 7, 0, 27), (16, 7, 1, 27), (16, 7, 2, 27),
   (16, 7, 3, 27), (16, 7, 4, 27), (16, 7, 5, 27), (16, 7, 6, 21), (16, 8, 0, 24), (16, 8, 1, 24),
   (16, 8, 2, 24), (16, 8, 3, 24), (16, 8, 4, 24), (16, 8, 5, 24), (16, 8, 6, 24), (16, 8, 7, 19),
   (16, 9, 0, 21), (16, 9, 1, 21), (16, 9, 2, 21), (16, 9, 3, 21), (16, 9, 4, 21), (16, 9, 5, 21),
   (16, 9, 6, 21), (16, 9, 7, 21), (16, 9, 8, 16), (16, 10, 0, 18), (16, 10, 1, 18),
   (16, 10, 2, 18), (16, 10, 3, 18), (16, 10, 4, 18), (16, 10, 5, 18), (16, 10, 6, 18),
   (16, 10, 7, 18), (16, 10, 8, 18), (16, 10, 9, 13), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 10), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 6), (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6),
   (16, 13, 5, 6), (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_3_1_pass :
    ∀ e ∈ tableRppW_16_3_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((3 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 13/4`, `M = 64`. -/
def tableRppW_16_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 29), (16, 6, 1, 29), (16, 6, 2, 29),
   (16, 6, 3, 29), (16, 6, 4, 29), (16, 6, 5, 22), (16, 7, 0, 27), (16, 7, 1, 27), (16, 7, 2, 27),
   (16, 7, 3, 27), (16, 7, 4, 27), (16, 7, 5, 27), (16, 7, 6, 21), (16, 8, 0, 24), (16, 8, 1, 24),
   (16, 8, 2, 24), (16, 8, 3, 24), (16, 8, 4, 24), (16, 8, 5, 24), (16, 8, 6, 24), (16, 8, 7, 19),
   (16, 9, 0, 21), (16, 9, 1, 21), (16, 9, 2, 21), (16, 9, 3, 21), (16, 9, 4, 21), (16, 9, 5, 21),
   (16, 9, 6, 21), (16, 9, 7, 21), (16, 9, 8, 16), (16, 10, 0, 17), (16, 10, 1, 17),
   (16, 10, 2, 17), (16, 10, 3, 17), (16, 10, 4, 17), (16, 10, 5, 17), (16, 10, 6, 17),
   (16, 10, 7, 17), (16, 10, 8, 17), (16, 10, 9, 13), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 9), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 6), (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6),
   (16, 13, 5, 6), (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 1), (16, 14, 12, 0)]

theorem tableRppW_16_13_4_pass :
    ∀ e ∈ tableRppW_16_13_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 7/2`, `M = 64`. -/
def tableRppW_16_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 29), (16, 6, 1, 29), (16, 6, 2, 29),
   (16, 6, 3, 29), (16, 6, 4, 29), (16, 6, 5, 22), (16, 7, 0, 26), (16, 7, 1, 26), (16, 7, 2, 26),
   (16, 7, 3, 26), (16, 7, 4, 26), (16, 7, 5, 26), (16, 7, 6, 21), (16, 8, 0, 24), (16, 8, 1, 24),
   (16, 8, 2, 24), (16, 8, 3, 24), (16, 8, 4, 24), (16, 8, 5, 24), (16, 8, 6, 24), (16, 8, 7, 18),
   (16, 9, 0, 21), (16, 9, 1, 21), (16, 9, 2, 21), (16, 9, 3, 21), (16, 9, 4, 21), (16, 9, 5, 21),
   (16, 9, 6, 21), (16, 9, 7, 21), (16, 9, 8, 16), (16, 10, 0, 17), (16, 10, 1, 17),
   (16, 10, 2, 17), (16, 10, 3, 17), (16, 10, 4, 17), (16, 10, 5, 17), (16, 10, 6, 17),
   (16, 10, 7, 17), (16, 10, 8, 17), (16, 10, 9, 13), (16, 11, 0, 14), (16, 11, 1, 14),
   (16, 11, 2, 14), (16, 11, 3, 14), (16, 11, 4, 14), (16, 11, 5, 14), (16, 11, 6, 14),
   (16, 11, 7, 14), (16, 11, 8, 14), (16, 11, 9, 14), (16, 11, 10, 9), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 6), (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6),
   (16, 13, 5, 6), (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 2),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 0), (16, 14, 12, 0)]

theorem tableRppW_16_7_2_pass :
    ∀ e ∈ tableRppW_16_7_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 15/4`, `M = 64`. -/
def tableRppW_16_15_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28), (16, 6, 1, 28), (16, 6, 2, 28),
   (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22), (16, 7, 0, 26), (16, 7, 1, 26), (16, 7, 2, 26),
   (16, 7, 3, 26), (16, 7, 4, 26), (16, 7, 5, 26), (16, 7, 6, 20), (16, 8, 0, 24), (16, 8, 1, 24),
   (16, 8, 2, 24), (16, 8, 3, 24), (16, 8, 4, 24), (16, 8, 5, 24), (16, 8, 6, 24), (16, 8, 7, 18),
   (16, 9, 0, 20), (16, 9, 1, 20), (16, 9, 2, 20), (16, 9, 3, 20), (16, 9, 4, 20), (16, 9, 5, 20),
   (16, 9, 6, 20), (16, 9, 7, 20), (16, 9, 8, 16), (16, 10, 0, 17), (16, 10, 1, 17),
   (16, 10, 2, 17), (16, 10, 3, 17), (16, 10, 4, 17), (16, 10, 5, 17), (16, 10, 6, 17),
   (16, 10, 7, 17), (16, 10, 8, 17), (16, 10, 9, 12), (16, 11, 0, 13), (16, 11, 1, 13),
   (16, 11, 2, 13), (16, 11, 3, 13), (16, 11, 4, 13), (16, 11, 5, 13), (16, 11, 6, 13),
   (16, 11, 7, 13), (16, 11, 8, 13), (16, 11, 9, 13), (16, 11, 10, 9), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 5), (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6),
   (16, 13, 5, 6), (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 0), (16, 14, 12, 0)]

theorem tableRppW_16_15_4_pass :
    ∀ e ∈ tableRppW_16_15_4, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((15 : ℚ) / 4) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 4/1`, `M = 64`. -/
def tableRppW_16_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28), (16, 6, 1, 28), (16, 6, 2, 28),
   (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22), (16, 7, 0, 26), (16, 7, 1, 26), (16, 7, 2, 26),
   (16, 7, 3, 26), (16, 7, 4, 26), (16, 7, 5, 26), (16, 7, 6, 20), (16, 8, 0, 23), (16, 8, 1, 23),
   (16, 8, 2, 23), (16, 8, 3, 23), (16, 8, 4, 23), (16, 8, 5, 23), (16, 8, 6, 23), (16, 8, 7, 18),
   (16, 9, 0, 20), (16, 9, 1, 20), (16, 9, 2, 20), (16, 9, 3, 20), (16, 9, 4, 20), (16, 9, 5, 20),
   (16, 9, 6, 20), (16, 9, 7, 20), (16, 9, 8, 15), (16, 10, 0, 17), (16, 10, 1, 17),
   (16, 10, 2, 17), (16, 10, 3, 17), (16, 10, 4, 17), (16, 10, 5, 17), (16, 10, 6, 17),
   (16, 10, 7, 17), (16, 10, 8, 17), (16, 10, 9, 12), (16, 11, 0, 13), (16, 11, 1, 13),
   (16, 11, 2, 13), (16, 11, 3, 13), (16, 11, 4, 13), (16, 11, 5, 13), (16, 11, 6, 13),
   (16, 11, 7, 13), (16, 11, 8, 13), (16, 11, 9, 13), (16, 11, 10, 9), (16, 12, 0, 10),
   (16, 12, 1, 10), (16, 12, 2, 10), (16, 12, 3, 10), (16, 12, 4, 10), (16, 12, 5, 10),
   (16, 12, 6, 10), (16, 12, 7, 10), (16, 12, 8, 10), (16, 12, 9, 10), (16, 12, 10, 10),
   (16, 12, 11, 5), (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6),
   (16, 13, 5, 6), (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 5), (16, 13, 12, 2), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 2), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 0), (16, 14, 12, 0)]

theorem tableRppW_16_4_1_pass :
    ∀ e ∈ tableRppW_16_4_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((4 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 9/2`, `M = 64`. -/
def tableRppW_16_9_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28), (16, 6, 1, 28), (16, 6, 2, 28),
   (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22), (16, 7, 0, 26), (16, 7, 1, 26), (16, 7, 2, 26),
   (16, 7, 3, 26), (16, 7, 4, 26), (16, 7, 5, 26), (16, 7, 6, 20), (16, 8, 0, 23), (16, 8, 1, 23),
   (16, 8, 2, 23), (16, 8, 3, 23), (16, 8, 4, 23), (16, 8, 5, 23), (16, 8, 6, 23), (16, 8, 7, 18),
   (16, 9, 0, 20), (16, 9, 1, 20), (16, 9, 2, 20), (16, 9, 3, 20), (16, 9, 4, 20), (16, 9, 5, 20),
   (16, 9, 6, 20), (16, 9, 7, 20), (16, 9, 8, 15), (16, 10, 0, 17), (16, 10, 1, 17),
   (16, 10, 2, 17), (16, 10, 3, 17), (16, 10, 4, 17), (16, 10, 5, 17), (16, 10, 6, 17),
   (16, 10, 7, 17), (16, 10, 8, 17), (16, 10, 9, 12), (16, 11, 0, 13), (16, 11, 1, 13),
   (16, 11, 2, 13), (16, 11, 3, 13), (16, 11, 4, 13), (16, 11, 5, 13), (16, 11, 6, 13),
   (16, 11, 7, 13), (16, 11, 8, 13), (16, 11, 9, 13), (16, 11, 10, 9), (16, 12, 0, 9),
   (16, 12, 1, 9), (16, 12, 2, 9), (16, 12, 3, 9), (16, 12, 4, 9), (16, 12, 5, 9), (16, 12, 6, 9),
   (16, 12, 7, 9), (16, 12, 8, 9), (16, 12, 9, 9), (16, 12, 10, 9), (16, 12, 11, 5),
   (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6), (16, 13, 5, 6),
   (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 4), (16, 13, 12, 1), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 1), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 0)]

theorem tableRppW_16_9_2_pass :
    ∀ e ∈ tableRppW_16_9_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((9 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 5/1`, `M = 64`. -/
def tableRppW_16_5_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28), (16, 6, 1, 28), (16, 6, 2, 28),
   (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22), (16, 7, 0, 26), (16, 7, 1, 26), (16, 7, 2, 26),
   (16, 7, 3, 26), (16, 7, 4, 26), (16, 7, 5, 26), (16, 7, 6, 20), (16, 8, 0, 23), (16, 8, 1, 23),
   (16, 8, 2, 23), (16, 8, 3, 23), (16, 8, 4, 23), (16, 8, 5, 23), (16, 8, 6, 23), (16, 8, 7, 18),
   (16, 9, 0, 20), (16, 9, 1, 20), (16, 9, 2, 20), (16, 9, 3, 20), (16, 9, 4, 20), (16, 9, 5, 20),
   (16, 9, 6, 20), (16, 9, 7, 20), (16, 9, 8, 15), (16, 10, 0, 16), (16, 10, 1, 16),
   (16, 10, 2, 16), (16, 10, 3, 16), (16, 10, 4, 16), (16, 10, 5, 16), (16, 10, 6, 16),
   (16, 10, 7, 16), (16, 10, 8, 16), (16, 10, 9, 12), (16, 11, 0, 13), (16, 11, 1, 13),
   (16, 11, 2, 13), (16, 11, 3, 13), (16, 11, 4, 13), (16, 11, 5, 13), (16, 11, 6, 13),
   (16, 11, 7, 13), (16, 11, 8, 13), (16, 11, 9, 13), (16, 11, 10, 8), (16, 12, 0, 9),
   (16, 12, 1, 9), (16, 12, 2, 9), (16, 12, 3, 9), (16, 12, 4, 9), (16, 12, 5, 9), (16, 12, 6, 9),
   (16, 12, 7, 9), (16, 12, 8, 9), (16, 12, 9, 9), (16, 12, 10, 9), (16, 12, 11, 5),
   (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6), (16, 13, 5, 6),
   (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 4), (16, 13, 12, 1), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 2), (16, 14, 7, 1), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 0)]

theorem tableRppW_16_5_1_pass :
    ∀ e ∈ tableRppW_16_5_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((5 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 11/2`, `M = 64`. -/
def tableRppW_16_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28), (16, 6, 1, 28), (16, 6, 2, 28),
   (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22), (16, 7, 0, 25), (16, 7, 1, 25), (16, 7, 2, 25),
   (16, 7, 3, 25), (16, 7, 4, 25), (16, 7, 5, 25), (16, 7, 6, 20), (16, 8, 0, 23), (16, 8, 1, 23),
   (16, 8, 2, 23), (16, 8, 3, 23), (16, 8, 4, 23), (16, 8, 5, 23), (16, 8, 6, 23), (16, 8, 7, 17),
   (16, 9, 0, 20), (16, 9, 1, 20), (16, 9, 2, 20), (16, 9, 3, 20), (16, 9, 4, 20), (16, 9, 5, 20),
   (16, 9, 6, 20), (16, 9, 7, 20), (16, 9, 8, 15), (16, 10, 0, 16), (16, 10, 1, 16),
   (16, 10, 2, 16), (16, 10, 3, 16), (16, 10, 4, 16), (16, 10, 5, 16), (16, 10, 6, 16),
   (16, 10, 7, 16), (16, 10, 8, 16), (16, 10, 9, 12), (16, 11, 0, 13), (16, 11, 1, 13),
   (16, 11, 2, 13), (16, 11, 3, 13), (16, 11, 4, 13), (16, 11, 5, 13), (16, 11, 6, 13),
   (16, 11, 7, 13), (16, 11, 8, 13), (16, 11, 9, 13), (16, 11, 10, 8), (16, 12, 0, 9),
   (16, 12, 1, 9), (16, 12, 2, 9), (16, 12, 3, 9), (16, 12, 4, 9), (16, 12, 5, 9), (16, 12, 6, 9),
   (16, 12, 7, 9), (16, 12, 8, 9), (16, 12, 9, 9), (16, 12, 10, 9), (16, 12, 11, 5),
   (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6), (16, 13, 5, 6),
   (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 4), (16, 13, 12, 1), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 0)]

theorem tableRppW_16_11_2_pass :
    ∀ e ∈ tableRppW_16_11_2, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 6/1`, `M = 64`. -/
def tableRppW_16_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28), (16, 6, 1, 28), (16, 6, 2, 28),
   (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22), (16, 7, 0, 25), (16, 7, 1, 25), (16, 7, 2, 25),
   (16, 7, 3, 25), (16, 7, 4, 25), (16, 7, 5, 25), (16, 7, 6, 20), (16, 8, 0, 23), (16, 8, 1, 23),
   (16, 8, 2, 23), (16, 8, 3, 23), (16, 8, 4, 23), (16, 8, 5, 23), (16, 8, 6, 23), (16, 8, 7, 17),
   (16, 9, 0, 19), (16, 9, 1, 19), (16, 9, 2, 19), (16, 9, 3, 19), (16, 9, 4, 19), (16, 9, 5, 19),
   (16, 9, 6, 19), (16, 9, 7, 19), (16, 9, 8, 15), (16, 10, 0, 16), (16, 10, 1, 16),
   (16, 10, 2, 16), (16, 10, 3, 16), (16, 10, 4, 16), (16, 10, 5, 16), (16, 10, 6, 16),
   (16, 10, 7, 16), (16, 10, 8, 16), (16, 10, 9, 11), (16, 11, 0, 13), (16, 11, 1, 13),
   (16, 11, 2, 13), (16, 11, 3, 13), (16, 11, 4, 13), (16, 11, 5, 13), (16, 11, 6, 13),
   (16, 11, 7, 13), (16, 11, 8, 13), (16, 11, 9, 13), (16, 11, 10, 8), (16, 12, 0, 9),
   (16, 12, 1, 9), (16, 12, 2, 9), (16, 12, 3, 9), (16, 12, 4, 9), (16, 12, 5, 9), (16, 12, 6, 9),
   (16, 12, 7, 9), (16, 12, 8, 9), (16, 12, 9, 9), (16, 12, 10, 9), (16, 12, 11, 5),
   (16, 13, 0, 6), (16, 13, 1, 6), (16, 13, 2, 6), (16, 13, 3, 6), (16, 13, 4, 6), (16, 13, 5, 6),
   (16, 13, 6, 6), (16, 13, 7, 6), (16, 13, 8, 6), (16, 13, 9, 6), (16, 13, 10, 6),
   (16, 13, 11, 4), (16, 13, 12, 1), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 2), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 1), (16, 14, 11, 0)]

theorem tableRppW_16_6_1_pass :
    ∀ e ∈ tableRppW_16_6_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((6 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 7/1`, `M = 64`. -/
def tableRppW_16_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28), (16, 6, 1, 28), (16, 6, 2, 28),
   (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22), (16, 7, 0, 25), (16, 7, 1, 25), (16, 7, 2, 25),
   (16, 7, 3, 25), (16, 7, 4, 25), (16, 7, 5, 25), (16, 7, 6, 20), (16, 8, 0, 23), (16, 8, 1, 23),
   (16, 8, 2, 23), (16, 8, 3, 23), (16, 8, 4, 23), (16, 8, 5, 23), (16, 8, 6, 23), (16, 8, 7, 17),
   (16, 9, 0, 19), (16, 9, 1, 19), (16, 9, 2, 19), (16, 9, 3, 19), (16, 9, 4, 19), (16, 9, 5, 19),
   (16, 9, 6, 19), (16, 9, 7, 19), (16, 9, 8, 15), (16, 10, 0, 16), (16, 10, 1, 16),
   (16, 10, 2, 16), (16, 10, 3, 16), (16, 10, 4, 16), (16, 10, 5, 16), (16, 10, 6, 16),
   (16, 10, 7, 16), (16, 10, 8, 16), (16, 10, 9, 11), (16, 11, 0, 12), (16, 11, 1, 12),
   (16, 11, 2, 12), (16, 11, 3, 12), (16, 11, 4, 12), (16, 11, 5, 12), (16, 11, 6, 12),
   (16, 11, 7, 12), (16, 11, 8, 12), (16, 11, 9, 12), (16, 11, 10, 8), (16, 12, 0, 9),
   (16, 12, 1, 9), (16, 12, 2, 9), (16, 12, 3, 9), (16, 12, 4, 9), (16, 12, 5, 9), (16, 12, 6, 9),
   (16, 12, 7, 9), (16, 12, 8, 9), (16, 12, 9, 9), (16, 12, 10, 9), (16, 12, 11, 4),
   (16, 13, 0, 5), (16, 13, 1, 5), (16, 13, 2, 5), (16, 13, 3, 5), (16, 13, 4, 5), (16, 13, 5, 5),
   (16, 13, 6, 5), (16, 13, 7, 5), (16, 13, 8, 5), (16, 13, 9, 5), (16, 13, 10, 5),
   (16, 13, 11, 4), (16, 13, 12, 1), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 1), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 0), (16, 14, 11, 0)]

theorem tableRppW_16_7_1_pass :
    ∀ e ∈ tableRppW_16_7_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((7 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Maximal `RppAllOKW 2` shifts `(n, j, s, 8σ_max)` for `n = 16`, `W_hi = 8/1`, `M = 64`. -/
def tableRppW_16_8_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 30), (16, 2, 1, 19), (16, 3, 0, 31), (16, 3, 1, 31), (16, 3, 2, 22),
   (16, 4, 0, 31), (16, 4, 1, 31), (16, 4, 2, 31), (16, 4, 3, 23), (16, 5, 0, 30), (16, 5, 1, 30),
   (16, 5, 2, 30), (16, 5, 3, 30), (16, 5, 4, 23), (16, 6, 0, 28), (16, 6, 1, 28), (16, 6, 2, 28),
   (16, 6, 3, 28), (16, 6, 4, 28), (16, 6, 5, 22), (16, 7, 0, 25), (16, 7, 1, 25), (16, 7, 2, 25),
   (16, 7, 3, 25), (16, 7, 4, 25), (16, 7, 5, 25), (16, 7, 6, 20), (16, 8, 0, 23), (16, 8, 1, 23),
   (16, 8, 2, 23), (16, 8, 3, 23), (16, 8, 4, 23), (16, 8, 5, 23), (16, 8, 6, 23), (16, 8, 7, 17),
   (16, 9, 0, 19), (16, 9, 1, 19), (16, 9, 2, 19), (16, 9, 3, 19), (16, 9, 4, 19), (16, 9, 5, 19),
   (16, 9, 6, 19), (16, 9, 7, 19), (16, 9, 8, 15), (16, 10, 0, 16), (16, 10, 1, 16),
   (16, 10, 2, 16), (16, 10, 3, 16), (16, 10, 4, 16), (16, 10, 5, 16), (16, 10, 6, 16),
   (16, 10, 7, 16), (16, 10, 8, 16), (16, 10, 9, 11), (16, 11, 0, 12), (16, 11, 1, 12),
   (16, 11, 2, 12), (16, 11, 3, 12), (16, 11, 4, 12), (16, 11, 5, 12), (16, 11, 6, 12),
   (16, 11, 7, 12), (16, 11, 8, 12), (16, 11, 9, 12), (16, 11, 10, 8), (16, 12, 0, 9),
   (16, 12, 1, 9), (16, 12, 2, 9), (16, 12, 3, 9), (16, 12, 4, 9), (16, 12, 5, 9), (16, 12, 6, 9),
   (16, 12, 7, 9), (16, 12, 8, 9), (16, 12, 9, 9), (16, 12, 10, 9), (16, 12, 11, 4),
   (16, 13, 0, 5), (16, 13, 1, 5), (16, 13, 2, 5), (16, 13, 3, 5), (16, 13, 4, 5), (16, 13, 5, 5),
   (16, 13, 6, 5), (16, 13, 7, 5), (16, 13, 8, 5), (16, 13, 9, 5), (16, 13, 10, 5),
   (16, 13, 11, 4), (16, 13, 12, 1), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2),
   (16, 14, 3, 2), (16, 14, 4, 2), (16, 14, 5, 1), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 0), (16, 14, 11, 0)]

theorem tableRppW_16_8_1_pass :
    ∀ e ∈ tableRppW_16_8_1, RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 ((8 : ℚ)) := by
  refine checkSliceFromCert_sound (by norm_num) certTableW_16_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 6..16`, `M = 64`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (6, (5 : ℚ) / 8, tableRppW_6_5_8),
  (6, (3 : ℚ) / 4, tableRppW_6_3_4),
  (6, (7 : ℚ) / 8, tableRppW_6_7_8),
  (6, (1 : ℚ), tableRppW_6_1_1),
  (6, (9 : ℚ) / 8, tableRppW_6_9_8),
  (6, (5 : ℚ) / 4, tableRppW_6_5_4),
  (6, (11 : ℚ) / 8, tableRppW_6_11_8),
  (6, (3 : ℚ) / 2, tableRppW_6_3_2),
  (6, (13 : ℚ) / 8, tableRppW_6_13_8),
  (6, (7 : ℚ) / 4, tableRppW_6_7_4),
  (6, (15 : ℚ) / 8, tableRppW_6_15_8),
  (6, (2 : ℚ), tableRppW_6_2_1),
  (6, (17 : ℚ) / 8, tableRppW_6_17_8),
  (6, (9 : ℚ) / 4, tableRppW_6_9_4),
  (6, (19 : ℚ) / 8, tableRppW_6_19_8),
  (6, (5 : ℚ) / 2, tableRppW_6_5_2),
  (6, (21 : ℚ) / 8, tableRppW_6_21_8),
  (6, (11 : ℚ) / 4, tableRppW_6_11_4),
  (6, (23 : ℚ) / 8, tableRppW_6_23_8),
  (6, (3 : ℚ), tableRppW_6_3_1),
  (7, (5 : ℚ) / 8, tableRppW_7_5_8),
  (7, (3 : ℚ) / 4, tableRppW_7_3_4),
  (7, (7 : ℚ) / 8, tableRppW_7_7_8),
  (7, (1 : ℚ), tableRppW_7_1_1),
  (7, (9 : ℚ) / 8, tableRppW_7_9_8),
  (7, (5 : ℚ) / 4, tableRppW_7_5_4),
  (7, (11 : ℚ) / 8, tableRppW_7_11_8),
  (7, (3 : ℚ) / 2, tableRppW_7_3_2),
  (7, (13 : ℚ) / 8, tableRppW_7_13_8),
  (7, (7 : ℚ) / 4, tableRppW_7_7_4),
  (7, (15 : ℚ) / 8, tableRppW_7_15_8),
  (7, (2 : ℚ), tableRppW_7_2_1),
  (7, (17 : ℚ) / 8, tableRppW_7_17_8),
  (7, (9 : ℚ) / 4, tableRppW_7_9_4),
  (7, (19 : ℚ) / 8, tableRppW_7_19_8),
  (7, (5 : ℚ) / 2, tableRppW_7_5_2),
  (7, (21 : ℚ) / 8, tableRppW_7_21_8),
  (7, (11 : ℚ) / 4, tableRppW_7_11_4),
  (7, (23 : ℚ) / 8, tableRppW_7_23_8),
  (7, (3 : ℚ), tableRppW_7_3_1),
  (7, (13 : ℚ) / 4, tableRppW_7_13_4),
  (7, (7 : ℚ) / 2, tableRppW_7_7_2),
  (8, (5 : ℚ) / 8, tableRppW_8_5_8),
  (8, (3 : ℚ) / 4, tableRppW_8_3_4),
  (8, (7 : ℚ) / 8, tableRppW_8_7_8),
  (8, (1 : ℚ), tableRppW_8_1_1),
  (8, (9 : ℚ) / 8, tableRppW_8_9_8),
  (8, (5 : ℚ) / 4, tableRppW_8_5_4),
  (8, (11 : ℚ) / 8, tableRppW_8_11_8),
  (8, (3 : ℚ) / 2, tableRppW_8_3_2),
  (8, (13 : ℚ) / 8, tableRppW_8_13_8),
  (8, (7 : ℚ) / 4, tableRppW_8_7_4),
  (8, (15 : ℚ) / 8, tableRppW_8_15_8),
  (8, (2 : ℚ), tableRppW_8_2_1),
  (8, (17 : ℚ) / 8, tableRppW_8_17_8),
  (8, (9 : ℚ) / 4, tableRppW_8_9_4),
  (8, (19 : ℚ) / 8, tableRppW_8_19_8),
  (8, (5 : ℚ) / 2, tableRppW_8_5_2),
  (8, (21 : ℚ) / 8, tableRppW_8_21_8),
  (8, (11 : ℚ) / 4, tableRppW_8_11_4),
  (8, (23 : ℚ) / 8, tableRppW_8_23_8),
  (8, (3 : ℚ), tableRppW_8_3_1),
  (8, (13 : ℚ) / 4, tableRppW_8_13_4),
  (8, (7 : ℚ) / 2, tableRppW_8_7_2),
  (8, (15 : ℚ) / 4, tableRppW_8_15_4),
  (8, (4 : ℚ), tableRppW_8_4_1),
  (9, (5 : ℚ) / 8, tableRppW_9_5_8),
  (9, (3 : ℚ) / 4, tableRppW_9_3_4),
  (9, (7 : ℚ) / 8, tableRppW_9_7_8),
  (9, (1 : ℚ), tableRppW_9_1_1),
  (9, (9 : ℚ) / 8, tableRppW_9_9_8),
  (9, (5 : ℚ) / 4, tableRppW_9_5_4),
  (9, (11 : ℚ) / 8, tableRppW_9_11_8),
  (9, (3 : ℚ) / 2, tableRppW_9_3_2),
  (9, (13 : ℚ) / 8, tableRppW_9_13_8),
  (9, (7 : ℚ) / 4, tableRppW_9_7_4),
  (9, (15 : ℚ) / 8, tableRppW_9_15_8),
  (9, (2 : ℚ), tableRppW_9_2_1),
  (9, (17 : ℚ) / 8, tableRppW_9_17_8),
  (9, (9 : ℚ) / 4, tableRppW_9_9_4),
  (9, (19 : ℚ) / 8, tableRppW_9_19_8),
  (9, (5 : ℚ) / 2, tableRppW_9_5_2),
  (9, (21 : ℚ) / 8, tableRppW_9_21_8),
  (9, (11 : ℚ) / 4, tableRppW_9_11_4),
  (9, (23 : ℚ) / 8, tableRppW_9_23_8),
  (9, (3 : ℚ), tableRppW_9_3_1),
  (9, (13 : ℚ) / 4, tableRppW_9_13_4),
  (9, (7 : ℚ) / 2, tableRppW_9_7_2),
  (9, (15 : ℚ) / 4, tableRppW_9_15_4),
  (9, (4 : ℚ), tableRppW_9_4_1),
  (9, (9 : ℚ) / 2, tableRppW_9_9_2),
  (10, (5 : ℚ) / 8, tableRppW_10_5_8),
  (10, (3 : ℚ) / 4, tableRppW_10_3_4),
  (10, (7 : ℚ) / 8, tableRppW_10_7_8),
  (10, (1 : ℚ), tableRppW_10_1_1),
  (10, (9 : ℚ) / 8, tableRppW_10_9_8),
  (10, (5 : ℚ) / 4, tableRppW_10_5_4),
  (10, (11 : ℚ) / 8, tableRppW_10_11_8),
  (10, (3 : ℚ) / 2, tableRppW_10_3_2),
  (10, (13 : ℚ) / 8, tableRppW_10_13_8),
  (10, (7 : ℚ) / 4, tableRppW_10_7_4),
  (10, (15 : ℚ) / 8, tableRppW_10_15_8),
  (10, (2 : ℚ), tableRppW_10_2_1),
  (10, (17 : ℚ) / 8, tableRppW_10_17_8),
  (10, (9 : ℚ) / 4, tableRppW_10_9_4),
  (10, (19 : ℚ) / 8, tableRppW_10_19_8),
  (10, (5 : ℚ) / 2, tableRppW_10_5_2),
  (10, (21 : ℚ) / 8, tableRppW_10_21_8),
  (10, (11 : ℚ) / 4, tableRppW_10_11_4),
  (10, (23 : ℚ) / 8, tableRppW_10_23_8),
  (10, (3 : ℚ), tableRppW_10_3_1),
  (10, (13 : ℚ) / 4, tableRppW_10_13_4),
  (10, (7 : ℚ) / 2, tableRppW_10_7_2),
  (10, (15 : ℚ) / 4, tableRppW_10_15_4),
  (10, (4 : ℚ), tableRppW_10_4_1),
  (10, (9 : ℚ) / 2, tableRppW_10_9_2),
  (10, (5 : ℚ), tableRppW_10_5_1),
  (11, (5 : ℚ) / 8, tableRppW_11_5_8),
  (11, (3 : ℚ) / 4, tableRppW_11_3_4),
  (11, (7 : ℚ) / 8, tableRppW_11_7_8),
  (11, (1 : ℚ), tableRppW_11_1_1),
  (11, (9 : ℚ) / 8, tableRppW_11_9_8),
  (11, (5 : ℚ) / 4, tableRppW_11_5_4),
  (11, (11 : ℚ) / 8, tableRppW_11_11_8),
  (11, (3 : ℚ) / 2, tableRppW_11_3_2),
  (11, (13 : ℚ) / 8, tableRppW_11_13_8),
  (11, (7 : ℚ) / 4, tableRppW_11_7_4),
  (11, (15 : ℚ) / 8, tableRppW_11_15_8),
  (11, (2 : ℚ), tableRppW_11_2_1),
  (11, (17 : ℚ) / 8, tableRppW_11_17_8),
  (11, (9 : ℚ) / 4, tableRppW_11_9_4),
  (11, (19 : ℚ) / 8, tableRppW_11_19_8),
  (11, (5 : ℚ) / 2, tableRppW_11_5_2),
  (11, (21 : ℚ) / 8, tableRppW_11_21_8),
  (11, (11 : ℚ) / 4, tableRppW_11_11_4),
  (11, (23 : ℚ) / 8, tableRppW_11_23_8),
  (11, (3 : ℚ), tableRppW_11_3_1),
  (11, (13 : ℚ) / 4, tableRppW_11_13_4),
  (11, (7 : ℚ) / 2, tableRppW_11_7_2),
  (11, (15 : ℚ) / 4, tableRppW_11_15_4),
  (11, (4 : ℚ), tableRppW_11_4_1),
  (11, (9 : ℚ) / 2, tableRppW_11_9_2),
  (11, (5 : ℚ), tableRppW_11_5_1),
  (11, (11 : ℚ) / 2, tableRppW_11_11_2),
  (12, (5 : ℚ) / 8, tableRppW_12_5_8),
  (12, (3 : ℚ) / 4, tableRppW_12_3_4),
  (12, (7 : ℚ) / 8, tableRppW_12_7_8),
  (12, (1 : ℚ), tableRppW_12_1_1),
  (12, (9 : ℚ) / 8, tableRppW_12_9_8),
  (12, (5 : ℚ) / 4, tableRppW_12_5_4),
  (12, (11 : ℚ) / 8, tableRppW_12_11_8),
  (12, (3 : ℚ) / 2, tableRppW_12_3_2),
  (12, (13 : ℚ) / 8, tableRppW_12_13_8),
  (12, (7 : ℚ) / 4, tableRppW_12_7_4),
  (12, (15 : ℚ) / 8, tableRppW_12_15_8),
  (12, (2 : ℚ), tableRppW_12_2_1),
  (12, (17 : ℚ) / 8, tableRppW_12_17_8),
  (12, (9 : ℚ) / 4, tableRppW_12_9_4),
  (12, (19 : ℚ) / 8, tableRppW_12_19_8),
  (12, (5 : ℚ) / 2, tableRppW_12_5_2),
  (12, (21 : ℚ) / 8, tableRppW_12_21_8),
  (12, (11 : ℚ) / 4, tableRppW_12_11_4),
  (12, (23 : ℚ) / 8, tableRppW_12_23_8),
  (12, (3 : ℚ), tableRppW_12_3_1),
  (12, (13 : ℚ) / 4, tableRppW_12_13_4),
  (12, (7 : ℚ) / 2, tableRppW_12_7_2),
  (12, (15 : ℚ) / 4, tableRppW_12_15_4),
  (12, (4 : ℚ), tableRppW_12_4_1),
  (12, (9 : ℚ) / 2, tableRppW_12_9_2),
  (12, (5 : ℚ), tableRppW_12_5_1),
  (12, (11 : ℚ) / 2, tableRppW_12_11_2),
  (12, (6 : ℚ), tableRppW_12_6_1),
  (13, (5 : ℚ) / 8, tableRppW_13_5_8),
  (13, (3 : ℚ) / 4, tableRppW_13_3_4),
  (13, (7 : ℚ) / 8, tableRppW_13_7_8),
  (13, (1 : ℚ), tableRppW_13_1_1),
  (13, (9 : ℚ) / 8, tableRppW_13_9_8),
  (13, (5 : ℚ) / 4, tableRppW_13_5_4),
  (13, (11 : ℚ) / 8, tableRppW_13_11_8),
  (13, (3 : ℚ) / 2, tableRppW_13_3_2),
  (13, (13 : ℚ) / 8, tableRppW_13_13_8),
  (13, (7 : ℚ) / 4, tableRppW_13_7_4),
  (13, (15 : ℚ) / 8, tableRppW_13_15_8),
  (13, (2 : ℚ), tableRppW_13_2_1),
  (13, (17 : ℚ) / 8, tableRppW_13_17_8),
  (13, (9 : ℚ) / 4, tableRppW_13_9_4),
  (13, (19 : ℚ) / 8, tableRppW_13_19_8),
  (13, (5 : ℚ) / 2, tableRppW_13_5_2),
  (13, (21 : ℚ) / 8, tableRppW_13_21_8),
  (13, (11 : ℚ) / 4, tableRppW_13_11_4),
  (13, (23 : ℚ) / 8, tableRppW_13_23_8),
  (13, (3 : ℚ), tableRppW_13_3_1),
  (13, (13 : ℚ) / 4, tableRppW_13_13_4),
  (13, (7 : ℚ) / 2, tableRppW_13_7_2),
  (13, (15 : ℚ) / 4, tableRppW_13_15_4),
  (13, (4 : ℚ), tableRppW_13_4_1),
  (13, (9 : ℚ) / 2, tableRppW_13_9_2),
  (13, (5 : ℚ), tableRppW_13_5_1),
  (13, (11 : ℚ) / 2, tableRppW_13_11_2),
  (13, (6 : ℚ), tableRppW_13_6_1),
  (13, (13 : ℚ) / 2, tableRppW_13_13_2),
  (14, (5 : ℚ) / 8, tableRppW_14_5_8),
  (14, (3 : ℚ) / 4, tableRppW_14_3_4),
  (14, (7 : ℚ) / 8, tableRppW_14_7_8),
  (14, (1 : ℚ), tableRppW_14_1_1),
  (14, (9 : ℚ) / 8, tableRppW_14_9_8),
  (14, (5 : ℚ) / 4, tableRppW_14_5_4),
  (14, (11 : ℚ) / 8, tableRppW_14_11_8),
  (14, (3 : ℚ) / 2, tableRppW_14_3_2),
  (14, (13 : ℚ) / 8, tableRppW_14_13_8),
  (14, (7 : ℚ) / 4, tableRppW_14_7_4),
  (14, (15 : ℚ) / 8, tableRppW_14_15_8),
  (14, (2 : ℚ), tableRppW_14_2_1),
  (14, (17 : ℚ) / 8, tableRppW_14_17_8),
  (14, (9 : ℚ) / 4, tableRppW_14_9_4),
  (14, (19 : ℚ) / 8, tableRppW_14_19_8),
  (14, (5 : ℚ) / 2, tableRppW_14_5_2),
  (14, (21 : ℚ) / 8, tableRppW_14_21_8),
  (14, (11 : ℚ) / 4, tableRppW_14_11_4),
  (14, (23 : ℚ) / 8, tableRppW_14_23_8),
  (14, (3 : ℚ), tableRppW_14_3_1),
  (14, (13 : ℚ) / 4, tableRppW_14_13_4),
  (14, (7 : ℚ) / 2, tableRppW_14_7_2),
  (14, (15 : ℚ) / 4, tableRppW_14_15_4),
  (14, (4 : ℚ), tableRppW_14_4_1),
  (14, (9 : ℚ) / 2, tableRppW_14_9_2),
  (14, (5 : ℚ), tableRppW_14_5_1),
  (14, (11 : ℚ) / 2, tableRppW_14_11_2),
  (14, (6 : ℚ), tableRppW_14_6_1),
  (14, (7 : ℚ), tableRppW_14_7_1),
  (15, (5 : ℚ) / 8, tableRppW_15_5_8),
  (15, (3 : ℚ) / 4, tableRppW_15_3_4),
  (15, (7 : ℚ) / 8, tableRppW_15_7_8),
  (15, (1 : ℚ), tableRppW_15_1_1),
  (15, (9 : ℚ) / 8, tableRppW_15_9_8),
  (15, (5 : ℚ) / 4, tableRppW_15_5_4),
  (15, (11 : ℚ) / 8, tableRppW_15_11_8),
  (15, (3 : ℚ) / 2, tableRppW_15_3_2),
  (15, (13 : ℚ) / 8, tableRppW_15_13_8),
  (15, (7 : ℚ) / 4, tableRppW_15_7_4),
  (15, (15 : ℚ) / 8, tableRppW_15_15_8),
  (15, (2 : ℚ), tableRppW_15_2_1),
  (15, (17 : ℚ) / 8, tableRppW_15_17_8),
  (15, (9 : ℚ) / 4, tableRppW_15_9_4),
  (15, (19 : ℚ) / 8, tableRppW_15_19_8),
  (15, (5 : ℚ) / 2, tableRppW_15_5_2),
  (15, (21 : ℚ) / 8, tableRppW_15_21_8),
  (15, (11 : ℚ) / 4, tableRppW_15_11_4),
  (15, (23 : ℚ) / 8, tableRppW_15_23_8),
  (15, (3 : ℚ), tableRppW_15_3_1),
  (15, (13 : ℚ) / 4, tableRppW_15_13_4),
  (15, (7 : ℚ) / 2, tableRppW_15_7_2),
  (15, (15 : ℚ) / 4, tableRppW_15_15_4),
  (15, (4 : ℚ), tableRppW_15_4_1),
  (15, (9 : ℚ) / 2, tableRppW_15_9_2),
  (15, (5 : ℚ), tableRppW_15_5_1),
  (15, (11 : ℚ) / 2, tableRppW_15_11_2),
  (15, (6 : ℚ), tableRppW_15_6_1),
  (15, (7 : ℚ), tableRppW_15_7_1),
  (15, (15 : ℚ) / 2, tableRppW_15_15_2),
  (16, (5 : ℚ) / 8, tableRppW_16_5_8),
  (16, (3 : ℚ) / 4, tableRppW_16_3_4),
  (16, (7 : ℚ) / 8, tableRppW_16_7_8),
  (16, (1 : ℚ), tableRppW_16_1_1),
  (16, (9 : ℚ) / 8, tableRppW_16_9_8),
  (16, (5 : ℚ) / 4, tableRppW_16_5_4),
  (16, (11 : ℚ) / 8, tableRppW_16_11_8),
  (16, (3 : ℚ) / 2, tableRppW_16_3_2),
  (16, (13 : ℚ) / 8, tableRppW_16_13_8),
  (16, (7 : ℚ) / 4, tableRppW_16_7_4),
  (16, (15 : ℚ) / 8, tableRppW_16_15_8),
  (16, (2 : ℚ), tableRppW_16_2_1),
  (16, (17 : ℚ) / 8, tableRppW_16_17_8),
  (16, (9 : ℚ) / 4, tableRppW_16_9_4),
  (16, (19 : ℚ) / 8, tableRppW_16_19_8),
  (16, (5 : ℚ) / 2, tableRppW_16_5_2),
  (16, (21 : ℚ) / 8, tableRppW_16_21_8),
  (16, (11 : ℚ) / 4, tableRppW_16_11_4),
  (16, (23 : ℚ) / 8, tableRppW_16_23_8),
  (16, (3 : ℚ), tableRppW_16_3_1),
  (16, (13 : ℚ) / 4, tableRppW_16_13_4),
  (16, (7 : ℚ) / 2, tableRppW_16_7_2),
  (16, (15 : ℚ) / 4, tableRppW_16_15_4),
  (16, (4 : ℚ), tableRppW_16_4_1),
  (16, (9 : ℚ) / 2, tableRppW_16_9_2),
  (16, (5 : ℚ), tableRppW_16_5_1),
  (16, (11 : ℚ) / 2, tableRppW_16_11_2),
  (16, (6 : ℚ), tableRppW_16_6_1),
  (16, (7 : ℚ), tableRppW_16_7_1),
  (16, (8 : ℚ), tableRppW_16_8_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKW`. -/
theorem rppAllOKW_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKW 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 entry.2.1 := by
  intro entry hentry e he
  unfold rppWSliceTables at hentry
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_6_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_7_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_8_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_9_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_10_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_11_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_12_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_13_13_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_14_7_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_7_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_15_15_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_5_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_3_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_7_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_1_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_9_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_5_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_11_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_3_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_13_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_7_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_15_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_2_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_17_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_9_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_19_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_5_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_21_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_11_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_23_8_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_3_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_13_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_7_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_15_4_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_4_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_9_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_5_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_11_2_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_6_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_7_1_pass e he
  rcases List.mem_cons.mp hentry with rfl | hentry
  · exact tableRppW_16_8_1_pass e he
  cases hentry

/-- Lookup maximal shift `a` for `(n, j, s, W_hi)` in `rppWSliceTables`. -/
def lookupRppWShift (n j s : ℕ) (W_hi : ℚ) : Option ℕ :=
  match rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with
  | none => none
  | some entry =>
    match entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => none
    | some e => some e.2.2.2

/-- Soundness of `lookupRppWShift`: any `some a` yields `RppAllOKW 2 n j s a 64 W_hi`. -/
theorem rppAllOKW_of_lookup {n j s a : ℕ} {W_hi : ℚ}
    (h : lookupRppWShift n j s W_hi = some a) :
    RppAllOKW 2 n j s a 64 W_hi := by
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
    RppAllOKW 2 n j 0 a 64 W_hi :=
  rppAllOKW_of_lookup h

end LonelyRunner.BudgetTablesWLow
