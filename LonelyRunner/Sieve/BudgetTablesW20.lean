module

public import LonelyRunner.Sieve.RppWSlice

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 20..20`, `Q = 256`, `ρmin = 2`, `M = 2048`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated
deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).

Certifies maximal `RppAllOKWQ 256 2 n j s a 2048 W_hi` shifts across `n = 20..20` and the
adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastWQD` and `decide +kernel`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesW20

open LonelyRunner.RppWSlice

/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = 20`) -/

def certRowsW_20_39_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1299), (20, 3, 1, 1299)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c0_pass :
    ∀ e ∈ certRowsW_20_39_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c0 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1358), (20, 4, 1, 1358), (20, 4, 2, 1358), (20, 4, 3, 1043)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c1_pass :
    ∀ e ∈ certRowsW_20_39_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c1 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1382), (20, 5, 1, 1382), (20, 5, 2, 1382), (20, 5, 3, 1382), (20, 5, 4, 1102)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c2_pass :
    ∀ e ∈ certRowsW_20_39_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c2 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1372), (20, 6, 1, 1372), (20, 6, 2, 1372), (20, 6, 3, 1372), (20, 6, 4, 1372),
   (20, 6, 5, 1126)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c3_pass :
    ∀ e ∈ certRowsW_20_39_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c3 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1334), (20, 7, 1, 1334), (20, 7, 2, 1334), (20, 7, 3, 1334), (20, 7, 4, 1334),
   (20, 7, 5, 1334), (20, 7, 6, 1116)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c4_pass :
    ∀ e ∈ certRowsW_20_39_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c4 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1274), (20, 8, 1, 1274), (20, 8, 2, 1274), (20, 8, 3, 1274), (20, 8, 4, 1274),
   (20, 8, 5, 1274), (20, 8, 6, 1274), (20, 8, 7, 1078)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c5_pass :
    ∀ e ∈ certRowsW_20_39_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c5 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1195), (20, 9, 1, 1195), (20, 9, 2, 1195), (20, 9, 3, 1195), (20, 9, 4, 1195),
   (20, 9, 5, 1195), (20, 9, 6, 1195), (20, 9, 7, 1195), (20, 9, 8, 1018)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c6_pass :
    ∀ e ∈ certRowsW_20_39_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c6 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1100), (20, 10, 1, 1100), (20, 10, 2, 1100), (20, 10, 3, 1100), (20, 10, 4, 1100),
   (20, 10, 5, 1100), (20, 10, 6, 1100), (20, 10, 7, 1100), (20, 10, 8, 1100), (20, 10, 9, 939)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c7_pass :
    ∀ e ∈ certRowsW_20_39_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c7 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 993), (20, 11, 1, 993), (20, 11, 2, 993), (20, 11, 3, 993), (20, 11, 4, 993),
   (20, 11, 5, 993), (20, 11, 6, 993), (20, 11, 7, 993), (20, 11, 8, 993), (20, 11, 9, 993),
   (20, 11, 10, 844)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c8_pass :
    ∀ e ∈ certRowsW_20_39_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c8 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 877), (20, 12, 1, 877), (20, 12, 2, 877), (20, 12, 3, 877), (20, 12, 4, 877),
   (20, 12, 5, 877), (20, 12, 6, 877), (20, 12, 7, 877), (20, 12, 8, 877), (20, 12, 9, 877),
   (20, 12, 10, 877), (20, 12, 11, 737)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c9_pass :
    ∀ e ∈ certRowsW_20_39_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c9 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 752), (20, 13, 1, 752), (20, 13, 2, 752), (20, 13, 3, 752), (20, 13, 4, 752),
   (20, 13, 5, 752), (20, 13, 6, 752), (20, 13, 7, 752), (20, 13, 8, 752), (20, 13, 9, 752),
   (20, 13, 10, 752), (20, 13, 11, 752)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c10_pass :
    ∀ e ∈ certRowsW_20_39_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c10 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 621)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c11_pass :
    ∀ e ∈ certRowsW_20_39_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c11 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 622), (20, 14, 1, 622), (20, 14, 2, 622), (20, 14, 3, 622), (20, 14, 4, 622),
   (20, 14, 5, 622), (20, 14, 6, 622), (20, 14, 7, 622), (20, 14, 8, 622), (20, 14, 9, 622),
   (20, 14, 10, 622), (20, 14, 11, 622)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c12_pass :
    ∀ e ∈ certRowsW_20_39_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c12 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 622), (20, 14, 13, 496)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c13_pass :
    ∀ e ∈ certRowsW_20_39_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c13 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 489), (20, 15, 1, 489), (20, 15, 2, 489), (20, 15, 3, 489), (20, 15, 4, 489),
   (20, 15, 5, 489), (20, 15, 6, 489), (20, 15, 7, 489), (20, 15, 8, 489), (20, 15, 9, 489),
   (20, 15, 10, 489), (20, 15, 11, 489)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c14_pass :
    ∀ e ∈ certRowsW_20_39_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c14 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 489), (20, 15, 13, 489), (20, 15, 14, 366)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c15_pass :
    ∀ e ∈ certRowsW_20_39_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c15 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 357), (20, 16, 1, 357), (20, 16, 2, 357), (20, 16, 3, 357), (20, 16, 4, 357),
   (20, 16, 5, 357), (20, 16, 6, 357), (20, 16, 7, 357), (20, 16, 8, 357), (20, 16, 9, 357),
   (20, 16, 10, 357), (20, 16, 11, 357)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c16_pass :
    ∀ e ∈ certRowsW_20_39_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c16 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 357), (20, 16, 13, 357), (20, 16, 14, 357), (20, 16, 15, 233)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c17_pass :
    ∀ e ∈ certRowsW_20_39_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c17 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 230), (20, 17, 1, 230), (20, 17, 2, 230), (20, 17, 3, 230), (20, 17, 4, 230),
   (20, 17, 5, 230), (20, 17, 6, 230), (20, 17, 7, 230), (20, 17, 8, 230), (20, 17, 9, 230),
   (20, 17, 10, 230), (20, 17, 11, 230)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c18_pass :
    ∀ e ∈ certRowsW_20_39_16_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c18 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 230), (20, 17, 13, 230), (20, 17, 14, 230), (20, 17, 15, 186), (20, 17, 16, 101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c19_pass :
    ∀ e ∈ certRowsW_20_39_16_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c19 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_39_16_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 71), (20, 18, 13, 67), (20, 18, 14, 57), (20, 18, 15, 43), (20, 18, 16, 19)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_39_16_c20_pass :
    ∀ e ∈ certRowsW_20_39_16_c20, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_39_16_c20 (by decide +kernel)
  rwa [show (((39 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((39 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1344), (20, 4, 1, 1344), (20, 4, 2, 1344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c0_pass :
    ∀ e ∈ certRowsW_20_45_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c0 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1368), (20, 5, 1, 1368), (20, 5, 2, 1368), (20, 5, 3, 1368), (20, 5, 4, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c1_pass :
    ∀ e ∈ certRowsW_20_45_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c1 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1357), (20, 6, 1, 1357), (20, 6, 2, 1357), (20, 6, 3, 1357), (20, 6, 4, 1357),
   (20, 6, 5, 1112)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c2_pass :
    ∀ e ∈ certRowsW_20_45_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c2 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1320), (20, 7, 1, 1320), (20, 7, 2, 1320), (20, 7, 3, 1320), (20, 7, 4, 1320),
   (20, 7, 5, 1320), (20, 7, 6, 1101)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c3_pass :
    ∀ e ∈ certRowsW_20_45_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c3 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1259), (20, 8, 1, 1259), (20, 8, 2, 1259), (20, 8, 3, 1259), (20, 8, 4, 1259),
   (20, 8, 5, 1259), (20, 8, 6, 1259), (20, 8, 7, 1064)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c4_pass :
    ∀ e ∈ certRowsW_20_45_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c4 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1180), (20, 9, 1, 1180), (20, 9, 2, 1180), (20, 9, 3, 1180), (20, 9, 4, 1180),
   (20, 9, 5, 1180), (20, 9, 6, 1180), (20, 9, 7, 1180), (20, 9, 8, 1003)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c5_pass :
    ∀ e ∈ certRowsW_20_45_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c5 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1086), (20, 10, 1, 1086), (20, 10, 2, 1086), (20, 10, 3, 1086), (20, 10, 4, 1086),
   (20, 10, 5, 1086), (20, 10, 6, 1086), (20, 10, 7, 1086), (20, 10, 8, 1086), (20, 10, 9, 924)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c6_pass :
    ∀ e ∈ certRowsW_20_45_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c6 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 980), (20, 11, 1, 980), (20, 11, 2, 980), (20, 11, 3, 980), (20, 11, 4, 980),
   (20, 11, 5, 980), (20, 11, 6, 980), (20, 11, 7, 980), (20, 11, 8, 980), (20, 11, 9, 980),
   (20, 11, 10, 830)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c7_pass :
    ∀ e ∈ certRowsW_20_45_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c7 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 864), (20, 12, 1, 864), (20, 12, 2, 864), (20, 12, 3, 864), (20, 12, 4, 864),
   (20, 12, 5, 864), (20, 12, 6, 864), (20, 12, 7, 864), (20, 12, 8, 864), (20, 12, 9, 864),
   (20, 12, 10, 864), (20, 12, 11, 724)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c8_pass :
    ∀ e ∈ certRowsW_20_45_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c8 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 740), (20, 13, 1, 740), (20, 13, 2, 740), (20, 13, 3, 740), (20, 13, 4, 740),
   (20, 13, 5, 740), (20, 13, 6, 740), (20, 13, 7, 740), (20, 13, 8, 740), (20, 13, 9, 740),
   (20, 13, 10, 740), (20, 13, 11, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c9_pass :
    ∀ e ∈ certRowsW_20_45_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c9 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 608)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c10_pass :
    ∀ e ∈ certRowsW_20_45_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c10 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 611), (20, 14, 1, 611), (20, 14, 2, 611), (20, 14, 3, 611), (20, 14, 4, 611),
   (20, 14, 5, 611), (20, 14, 6, 611), (20, 14, 7, 611), (20, 14, 8, 611), (20, 14, 9, 611),
   (20, 14, 10, 611), (20, 14, 11, 611)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c11_pass :
    ∀ e ∈ certRowsW_20_45_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c11 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 611), (20, 14, 13, 484)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c12_pass :
    ∀ e ∈ certRowsW_20_45_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c12 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 479), (20, 15, 1, 479), (20, 15, 2, 479), (20, 15, 3, 479), (20, 15, 4, 479),
   (20, 15, 5, 479), (20, 15, 6, 479), (20, 15, 7, 479), (20, 15, 8, 479), (20, 15, 9, 479),
   (20, 15, 10, 479), (20, 15, 11, 479)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c13_pass :
    ∀ e ∈ certRowsW_20_45_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c13 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 479), (20, 15, 13, 479), (20, 15, 14, 355)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c14_pass :
    ∀ e ∈ certRowsW_20_45_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c14 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 348), (20, 16, 1, 348), (20, 16, 2, 348), (20, 16, 3, 348), (20, 16, 4, 348),
   (20, 16, 5, 348), (20, 16, 6, 348), (20, 16, 7, 348), (20, 16, 8, 348), (20, 16, 9, 348),
   (20, 16, 10, 348), (20, 16, 11, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c15_pass :
    ∀ e ∈ certRowsW_20_45_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c15 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 348), (20, 16, 13, 348), (20, 16, 14, 348), (20, 16, 15, 223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c16_pass :
    ∀ e ∈ certRowsW_20_45_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c16 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 223), (20, 17, 1, 223), (20, 17, 2, 223), (20, 17, 3, 223), (20, 17, 4, 223),
   (20, 17, 5, 223), (20, 17, 6, 223), (20, 17, 7, 223), (20, 17, 8, 223), (20, 17, 9, 223),
   (20, 17, 10, 223), (20, 17, 11, 223)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c17_pass :
    ∀ e ∈ certRowsW_20_45_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c17 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 223), (20, 17, 13, 223), (20, 17, 14, 223), (20, 17, 15, 179), (20, 17, 16, 92)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c18_pass :
    ∀ e ∈ certRowsW_20_45_16_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c18 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_45_16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 68), (20, 18, 13, 61), (20, 18, 14, 52), (20, 18, 15, 37), (20, 18, 16, 13)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_45_16_c19_pass :
    ∀ e ∈ certRowsW_20_45_16_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_45_16_c19 (by decide +kernel)
  rwa [show (((45 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((45 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1297), (20, 3, 1, 1297)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c0_pass :
    ∀ e ∈ certRowsW_20_49_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c0 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1338), (20, 4, 1, 1338), (20, 4, 2, 1338), (20, 4, 3, 1041)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c1_pass :
    ∀ e ∈ certRowsW_20_49_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c1 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1359), (20, 5, 1, 1359), (20, 5, 2, 1359), (20, 5, 3, 1359), (20, 5, 4, 1082)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c2_pass :
    ∀ e ∈ certRowsW_20_49_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c2 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1348), (20, 6, 1, 1348), (20, 6, 2, 1348), (20, 6, 3, 1348), (20, 6, 4, 1348),
   (20, 6, 5, 1103)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c3_pass :
    ∀ e ∈ certRowsW_20_49_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c3 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1310), (20, 7, 1, 1310), (20, 7, 2, 1310), (20, 7, 3, 1310), (20, 7, 4, 1310),
   (20, 7, 5, 1310), (20, 7, 6, 1092)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c4_pass :
    ∀ e ∈ certRowsW_20_49_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c4 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1250), (20, 8, 1, 1250), (20, 8, 2, 1250), (20, 8, 3, 1250), (20, 8, 4, 1250),
   (20, 8, 5, 1250), (20, 8, 6, 1250), (20, 8, 7, 1054)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c5_pass :
    ∀ e ∈ certRowsW_20_49_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c5 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1171), (20, 9, 1, 1171), (20, 9, 2, 1171), (20, 9, 3, 1171), (20, 9, 4, 1171),
   (20, 9, 5, 1171), (20, 9, 6, 1171), (20, 9, 7, 1171), (20, 9, 8, 994)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c6_pass :
    ∀ e ∈ certRowsW_20_49_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c6 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1078), (20, 10, 1, 1078), (20, 10, 2, 1078), (20, 10, 3, 1078), (20, 10, 4, 1078),
   (20, 10, 5, 1078), (20, 10, 6, 1078), (20, 10, 7, 1078), (20, 10, 8, 1078), (20, 10, 9, 915)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c7_pass :
    ∀ e ∈ certRowsW_20_49_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c7 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 972), (20, 11, 1, 972), (20, 11, 2, 972), (20, 11, 3, 972), (20, 11, 4, 972),
   (20, 11, 5, 972), (20, 11, 6, 972), (20, 11, 7, 972), (20, 11, 8, 972), (20, 11, 9, 972),
   (20, 11, 10, 822)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c8_pass :
    ∀ e ∈ certRowsW_20_49_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c8 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 856), (20, 12, 1, 856), (20, 12, 2, 856), (20, 12, 3, 856), (20, 12, 4, 856),
   (20, 12, 5, 856), (20, 12, 6, 856), (20, 12, 7, 856), (20, 12, 8, 856), (20, 12, 9, 856),
   (20, 12, 10, 856), (20, 12, 11, 716)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c9_pass :
    ∀ e ∈ certRowsW_20_49_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c9 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 733), (20, 13, 1, 733), (20, 13, 2, 733), (20, 13, 3, 733), (20, 13, 4, 733),
   (20, 13, 5, 733), (20, 13, 6, 733), (20, 13, 7, 733), (20, 13, 8, 733), (20, 13, 9, 733),
   (20, 13, 10, 733), (20, 13, 11, 733)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c10_pass :
    ∀ e ∈ certRowsW_20_49_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c10 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 600)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c11_pass :
    ∀ e ∈ certRowsW_20_49_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c11 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 604), (20, 14, 1, 604), (20, 14, 2, 604), (20, 14, 3, 604), (20, 14, 4, 604),
   (20, 14, 5, 604), (20, 14, 6, 604), (20, 14, 7, 604), (20, 14, 8, 604), (20, 14, 9, 604),
   (20, 14, 10, 604), (20, 14, 11, 604)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c12_pass :
    ∀ e ∈ certRowsW_20_49_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c12 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 604), (20, 14, 13, 477)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c13_pass :
    ∀ e ∈ certRowsW_20_49_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c13 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 474), (20, 15, 1, 474), (20, 15, 2, 474), (20, 15, 3, 474), (20, 15, 4, 474),
   (20, 15, 5, 474), (20, 15, 6, 474), (20, 15, 7, 474), (20, 15, 8, 474), (20, 15, 9, 474),
   (20, 15, 10, 474), (20, 15, 11, 474)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c14_pass :
    ∀ e ∈ certRowsW_20_49_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c14 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 474), (20, 15, 13, 474), (20, 15, 14, 348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c15_pass :
    ∀ e ∈ certRowsW_20_49_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c15 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 344), (20, 16, 1, 344), (20, 16, 2, 344), (20, 16, 3, 344), (20, 16, 4, 344),
   (20, 16, 5, 344), (20, 16, 6, 344), (20, 16, 7, 344), (20, 16, 8, 344), (20, 16, 9, 344),
   (20, 16, 10, 344), (20, 16, 11, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c16_pass :
    ∀ e ∈ certRowsW_20_49_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c16 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 344), (20, 16, 13, 344), (20, 16, 14, 344), (20, 16, 15, 218)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c17_pass :
    ∀ e ∈ certRowsW_20_49_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c17 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 219), (20, 17, 1, 219), (20, 17, 2, 219), (20, 17, 3, 219), (20, 17, 4, 219),
   (20, 17, 5, 219), (20, 17, 6, 219), (20, 17, 7, 219), (20, 17, 8, 219), (20, 17, 9, 219),
   (20, 17, 10, 219), (20, 17, 11, 219)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c18_pass :
    ∀ e ∈ certRowsW_20_49_16_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c18 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 219), (20, 17, 13, 219), (20, 17, 14, 219), (20, 17, 15, 174), (20, 17, 16, 88)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c19_pass :
    ∀ e ∈ certRowsW_20_49_16_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c19 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_49_16_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 11, 71), (20, 18, 12, 65), (20, 18, 13, 58), (20, 18, 14, 48), (20, 18, 15, 34),
   (20, 18, 16, 10)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_49_16_c20_pass :
    ∀ e ∈ certRowsW_20_49_16_c20, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_49_16_c20 (by decide +kernel)
  rwa [show (((49 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((49 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1354), (20, 5, 1, 1354), (20, 5, 2, 1354), (20, 5, 3, 1354)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c0_pass :
    ∀ e ∈ certRowsW_20_51_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c0 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1344), (20, 6, 1, 1344), (20, 6, 2, 1344), (20, 6, 3, 1344), (20, 6, 4, 1344),
   (20, 6, 5, 1098)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c1_pass :
    ∀ e ∈ certRowsW_20_51_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c1 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1306), (20, 7, 1, 1306), (20, 7, 2, 1306), (20, 7, 3, 1306), (20, 7, 4, 1306),
   (20, 7, 5, 1306), (20, 7, 6, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c2_pass :
    ∀ e ∈ certRowsW_20_51_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c2 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1246), (20, 8, 1, 1246), (20, 8, 2, 1246), (20, 8, 3, 1246), (20, 8, 4, 1246),
   (20, 8, 5, 1246), (20, 8, 6, 1246), (20, 8, 7, 1050)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c3_pass :
    ∀ e ∈ certRowsW_20_51_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c3 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1167), (20, 9, 1, 1167), (20, 9, 2, 1167), (20, 9, 3, 1167), (20, 9, 4, 1167),
   (20, 9, 5, 1167), (20, 9, 6, 1167), (20, 9, 7, 1167), (20, 9, 8, 990)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c4_pass :
    ∀ e ∈ certRowsW_20_51_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c4 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1074), (20, 10, 1, 1074), (20, 10, 2, 1074), (20, 10, 3, 1074), (20, 10, 4, 1074),
   (20, 10, 5, 1074), (20, 10, 6, 1074), (20, 10, 7, 1074), (20, 10, 8, 1074), (20, 10, 9, 911)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c5_pass :
    ∀ e ∈ certRowsW_20_51_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c5 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 968), (20, 11, 1, 968), (20, 11, 2, 968), (20, 11, 3, 968), (20, 11, 4, 968),
   (20, 11, 5, 968), (20, 11, 6, 968), (20, 11, 7, 968), (20, 11, 8, 968), (20, 11, 9, 968),
   (20, 11, 10, 818)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c6_pass :
    ∀ e ∈ certRowsW_20_51_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c6 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 852), (20, 12, 1, 852), (20, 12, 2, 852), (20, 12, 3, 852), (20, 12, 4, 852),
   (20, 12, 5, 852), (20, 12, 6, 852), (20, 12, 7, 852), (20, 12, 8, 852), (20, 12, 9, 852),
   (20, 12, 10, 852), (20, 12, 11, 712)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c7_pass :
    ∀ e ∈ certRowsW_20_51_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c7 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 729), (20, 13, 1, 729), (20, 13, 2, 729), (20, 13, 3, 729), (20, 13, 4, 729),
   (20, 13, 5, 729), (20, 13, 6, 729), (20, 13, 7, 729), (20, 13, 8, 729), (20, 13, 9, 729),
   (20, 13, 10, 729), (20, 13, 11, 729)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c8_pass :
    ∀ e ∈ certRowsW_20_51_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c8 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 596)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c9_pass :
    ∀ e ∈ certRowsW_20_51_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c9 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 601), (20, 14, 1, 601), (20, 14, 2, 601), (20, 14, 3, 601), (20, 14, 4, 601),
   (20, 14, 5, 601), (20, 14, 6, 601), (20, 14, 7, 601), (20, 14, 8, 601), (20, 14, 9, 601),
   (20, 14, 10, 601), (20, 14, 11, 601)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c10_pass :
    ∀ e ∈ certRowsW_20_51_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c10 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 601), (20, 14, 13, 473)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c11_pass :
    ∀ e ∈ certRowsW_20_51_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c11 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 471), (20, 15, 1, 471), (20, 15, 2, 471), (20, 15, 3, 471), (20, 15, 4, 471),
   (20, 15, 5, 471), (20, 15, 6, 471), (20, 15, 7, 471), (20, 15, 8, 471), (20, 15, 9, 471),
   (20, 15, 10, 471), (20, 15, 11, 471)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c12_pass :
    ∀ e ∈ certRowsW_20_51_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c12 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 471), (20, 15, 13, 471), (20, 15, 14, 345)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c13_pass :
    ∀ e ∈ certRowsW_20_51_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c13 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 341), (20, 16, 1, 341), (20, 16, 2, 341), (20, 16, 3, 341), (20, 16, 4, 341),
   (20, 16, 5, 341), (20, 16, 6, 341), (20, 16, 7, 341), (20, 16, 8, 341), (20, 16, 9, 341),
   (20, 16, 10, 341), (20, 16, 11, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c14_pass :
    ∀ e ∈ certRowsW_20_51_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c14 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 341), (20, 16, 13, 341), (20, 16, 14, 341), (20, 16, 15, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c15_pass :
    ∀ e ∈ certRowsW_20_51_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c15 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 15, 172), (20, 17, 16, 85)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c16_pass :
    ∀ e ∈ certRowsW_20_51_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c16 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_51_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 64), (20, 18, 13, 57), (20, 18, 14, 47), (20, 18, 15, 32), (20, 18, 16, 8)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_51_16_c17_pass :
    ∀ e ∈ certRowsW_20_51_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_51_16_c17 (by decide +kernel)
  rwa [show (((51 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((51 : ℚ) / 16) by norm_num] at h

def certRowsW_20_13_4_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1336), (20, 4, 1, 1336), (20, 4, 2, 1336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c0_pass :
    ∀ e ∈ certRowsW_20_13_4_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c0 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1352), (20, 5, 1, 1352), (20, 5, 2, 1352), (20, 5, 3, 1352), (20, 5, 4, 1080)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c1_pass :
    ∀ e ∈ certRowsW_20_13_4_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c1 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1342), (20, 6, 1, 1342), (20, 6, 2, 1342), (20, 6, 3, 1342), (20, 6, 4, 1342),
   (20, 6, 5, 1096)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c2_pass :
    ∀ e ∈ certRowsW_20_13_4_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c2 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1304), (20, 7, 1, 1304), (20, 7, 2, 1304), (20, 7, 3, 1304), (20, 7, 4, 1304),
   (20, 7, 5, 1304), (20, 7, 6, 1086)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c3_pass :
    ∀ e ∈ certRowsW_20_13_4_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c3 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1244), (20, 8, 1, 1244), (20, 8, 2, 1244), (20, 8, 3, 1244), (20, 8, 4, 1244),
   (20, 8, 5, 1244), (20, 8, 6, 1244), (20, 8, 7, 1048)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c4_pass :
    ∀ e ∈ certRowsW_20_13_4_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c4 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1165), (20, 9, 1, 1165), (20, 9, 2, 1165), (20, 9, 3, 1165), (20, 9, 4, 1165),
   (20, 9, 5, 1165), (20, 9, 6, 1165), (20, 9, 7, 1165), (20, 9, 8, 988)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c5_pass :
    ∀ e ∈ certRowsW_20_13_4_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c5 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1072), (20, 10, 1, 1072), (20, 10, 2, 1072), (20, 10, 3, 1072), (20, 10, 4, 1072),
   (20, 10, 5, 1072), (20, 10, 6, 1072), (20, 10, 7, 1072), (20, 10, 8, 1072), (20, 10, 9, 909)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c6_pass :
    ∀ e ∈ certRowsW_20_13_4_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c6 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 966), (20, 11, 1, 966), (20, 11, 2, 966), (20, 11, 3, 966), (20, 11, 4, 966),
   (20, 11, 5, 966), (20, 11, 6, 966), (20, 11, 7, 966), (20, 11, 8, 966), (20, 11, 9, 966),
   (20, 11, 10, 816)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c7_pass :
    ∀ e ∈ certRowsW_20_13_4_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c7 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 851), (20, 12, 1, 851), (20, 12, 2, 851), (20, 12, 3, 851), (20, 12, 4, 851),
   (20, 12, 5, 851), (20, 12, 6, 851), (20, 12, 7, 851), (20, 12, 8, 851), (20, 12, 9, 851),
   (20, 12, 10, 851), (20, 12, 11, 710)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c8_pass :
    ∀ e ∈ certRowsW_20_13_4_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c8 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 728), (20, 13, 1, 728), (20, 13, 2, 728), (20, 13, 3, 728), (20, 13, 4, 728),
   (20, 13, 5, 728), (20, 13, 6, 728), (20, 13, 7, 728), (20, 13, 8, 728), (20, 13, 9, 728),
   (20, 13, 10, 728), (20, 13, 11, 728)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c9_pass :
    ∀ e ∈ certRowsW_20_13_4_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c9 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 595)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c10_pass :
    ∀ e ∈ certRowsW_20_13_4_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c10 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 600), (20, 14, 1, 600), (20, 14, 2, 600), (20, 14, 3, 600), (20, 14, 4, 600),
   (20, 14, 5, 600), (20, 14, 6, 600), (20, 14, 7, 600), (20, 14, 8, 600), (20, 14, 9, 600),
   (20, 14, 10, 600), (20, 14, 11, 600)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c11_pass :
    ∀ e ∈ certRowsW_20_13_4_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c11 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 600), (20, 14, 13, 472)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c12_pass :
    ∀ e ∈ certRowsW_20_13_4_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c12 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 470), (20, 15, 1, 470), (20, 15, 2, 470), (20, 15, 3, 470), (20, 15, 4, 470),
   (20, 15, 5, 470), (20, 15, 6, 470), (20, 15, 7, 470), (20, 15, 8, 470), (20, 15, 9, 470),
   (20, 15, 10, 470), (20, 15, 11, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c13_pass :
    ∀ e ∈ certRowsW_20_13_4_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c13 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 470), (20, 15, 13, 470), (20, 15, 14, 344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c14_pass :
    ∀ e ∈ certRowsW_20_13_4_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c14 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 340), (20, 16, 1, 340), (20, 16, 2, 340), (20, 16, 3, 340), (20, 16, 4, 340),
   (20, 16, 5, 340), (20, 16, 6, 340), (20, 16, 7, 340), (20, 16, 8, 340), (20, 16, 9, 340),
   (20, 16, 10, 340), (20, 16, 11, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c15_pass :
    ∀ e ∈ certRowsW_20_13_4_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c15 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 340), (20, 16, 13, 340), (20, 16, 14, 340), (20, 16, 15, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c16_pass :
    ∀ e ∈ certRowsW_20_13_4_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c16 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 217), (20, 17, 1, 217), (20, 17, 2, 217), (20, 17, 3, 217), (20, 17, 4, 217),
   (20, 17, 5, 217), (20, 17, 6, 217), (20, 17, 7, 217), (20, 17, 8, 217), (20, 17, 9, 217),
   (20, 17, 10, 217), (20, 17, 11, 217)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c17_pass :
    ∀ e ∈ certRowsW_20_13_4_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c17 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 217), (20, 17, 13, 217), (20, 17, 14, 217), (20, 17, 15, 171), (20, 17, 16, 84)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c18_pass :
    ∀ e ∈ certRowsW_20_13_4_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c18 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_13_4_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 11, 69)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_13_4_c19_pass :
    ∀ e ∈ certRowsW_20_13_4_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_13_4_c19 (by decide +kernel)
  rwa [show (((13 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = ((13 : ℚ) / 4) by norm_num] at h

def certRowsW_20_53_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1335), (20, 4, 1, 1335), (20, 4, 2, 1335)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c0_pass :
    ∀ e ∈ certRowsW_20_53_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c0 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1350), (20, 5, 1, 1350), (20, 5, 2, 1350), (20, 5, 3, 1350), (20, 5, 4, 1079)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c1_pass :
    ∀ e ∈ certRowsW_20_53_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c1 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1340), (20, 6, 1, 1340), (20, 6, 2, 1340), (20, 6, 3, 1340), (20, 6, 4, 1340),
   (20, 6, 5, 1094)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c2_pass :
    ∀ e ∈ certRowsW_20_53_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c2 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1302), (20, 7, 1, 1302), (20, 7, 2, 1302), (20, 7, 3, 1302), (20, 7, 4, 1302),
   (20, 7, 5, 1302), (20, 7, 6, 1084)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c3_pass :
    ∀ e ∈ certRowsW_20_53_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c3 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1242), (20, 8, 1, 1242), (20, 8, 2, 1242), (20, 8, 3, 1242), (20, 8, 4, 1242),
   (20, 8, 5, 1242), (20, 8, 6, 1242), (20, 8, 7, 1046)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c4_pass :
    ∀ e ∈ certRowsW_20_53_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c4 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1163), (20, 9, 1, 1163), (20, 9, 2, 1163), (20, 9, 3, 1163), (20, 9, 4, 1163),
   (20, 9, 5, 1163), (20, 9, 6, 1163), (20, 9, 7, 1163), (20, 9, 8, 986)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c5_pass :
    ∀ e ∈ certRowsW_20_53_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c5 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1070), (20, 10, 1, 1070), (20, 10, 2, 1070), (20, 10, 3, 1070), (20, 10, 4, 1070),
   (20, 10, 5, 1070), (20, 10, 6, 1070), (20, 10, 7, 1070), (20, 10, 8, 1070), (20, 10, 9, 907)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c6_pass :
    ∀ e ∈ certRowsW_20_53_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c6 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 964), (20, 11, 1, 964), (20, 11, 2, 964), (20, 11, 3, 964), (20, 11, 4, 964),
   (20, 11, 5, 964), (20, 11, 6, 964), (20, 11, 7, 964), (20, 11, 8, 964), (20, 11, 9, 964),
   (20, 11, 10, 814)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c7_pass :
    ∀ e ∈ certRowsW_20_53_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c7 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 849), (20, 12, 1, 849), (20, 12, 2, 849), (20, 12, 3, 849), (20, 12, 4, 849),
   (20, 12, 5, 849), (20, 12, 6, 849), (20, 12, 7, 849), (20, 12, 8, 849), (20, 12, 9, 849),
   (20, 12, 10, 849), (20, 12, 11, 708)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c8_pass :
    ∀ e ∈ certRowsW_20_53_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c8 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 726), (20, 13, 1, 726), (20, 13, 2, 726), (20, 13, 3, 726), (20, 13, 4, 726),
   (20, 13, 5, 726), (20, 13, 6, 726), (20, 13, 7, 726), (20, 13, 8, 726), (20, 13, 9, 726),
   (20, 13, 10, 726), (20, 13, 11, 726)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c9_pass :
    ∀ e ∈ certRowsW_20_53_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c9 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 593)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c10_pass :
    ∀ e ∈ certRowsW_20_53_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c10 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 598), (20, 14, 1, 598), (20, 14, 2, 598), (20, 14, 3, 598), (20, 14, 4, 598),
   (20, 14, 5, 598), (20, 14, 6, 598), (20, 14, 7, 598), (20, 14, 8, 598), (20, 14, 9, 598),
   (20, 14, 10, 598), (20, 14, 11, 598)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c11_pass :
    ∀ e ∈ certRowsW_20_53_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c11 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 598), (20, 14, 13, 470)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c12_pass :
    ∀ e ∈ certRowsW_20_53_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c12 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 468), (20, 15, 1, 468), (20, 15, 2, 468), (20, 15, 3, 468), (20, 15, 4, 468),
   (20, 15, 5, 468), (20, 15, 6, 468), (20, 15, 7, 468), (20, 15, 8, 468), (20, 15, 9, 468),
   (20, 15, 10, 468), (20, 15, 11, 468)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c13_pass :
    ∀ e ∈ certRowsW_20_53_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c13 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 468), (20, 15, 13, 468), (20, 15, 14, 342)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c14_pass :
    ∀ e ∈ certRowsW_20_53_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c14 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 339), (20, 16, 1, 339), (20, 16, 2, 339), (20, 16, 3, 339), (20, 16, 4, 339),
   (20, 16, 5, 339), (20, 16, 6, 339), (20, 16, 7, 339), (20, 16, 8, 339), (20, 16, 9, 339),
   (20, 16, 10, 339), (20, 16, 11, 339)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c15_pass :
    ∀ e ∈ certRowsW_20_53_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c15 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 339), (20, 16, 13, 339), (20, 16, 14, 339), (20, 16, 15, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c16_pass :
    ∀ e ∈ certRowsW_20_53_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c16 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 216), (20, 17, 1, 216), (20, 17, 2, 216), (20, 17, 3, 216), (20, 17, 4, 216),
   (20, 17, 5, 216), (20, 17, 6, 216), (20, 17, 7, 216), (20, 17, 8, 216), (20, 17, 9, 216),
   (20, 17, 10, 216), (20, 17, 11, 216)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c17_pass :
    ∀ e ∈ certRowsW_20_53_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c17 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 216), (20, 17, 13, 216), (20, 17, 14, 216), (20, 17, 16, 83)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c18_pass :
    ∀ e ∈ certRowsW_20_53_16_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c18 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_53_16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 63), (20, 18, 13, 56), (20, 18, 14, 46), (20, 18, 15, 31), (20, 18, 16, 7)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_53_16_c19_pass :
    ∀ e ∈ certRowsW_20_53_16_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 53 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_53_16_c19 (by decide +kernel)
  rwa [show (((53 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((53 : ℚ) / 16) by norm_num] at h

def certRowsW_20_27_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1348), (20, 5, 1, 1348), (20, 5, 2, 1348), (20, 5, 3, 1348)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c0_pass :
    ∀ e ∈ certRowsW_20_27_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c0 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1338), (20, 6, 1, 1338), (20, 6, 2, 1338), (20, 6, 3, 1338), (20, 6, 4, 1338),
   (20, 6, 5, 1092)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c1_pass :
    ∀ e ∈ certRowsW_20_27_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c1 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1300), (20, 7, 1, 1300), (20, 7, 2, 1300), (20, 7, 3, 1300), (20, 7, 4, 1300),
   (20, 7, 5, 1300), (20, 7, 6, 1082)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c2_pass :
    ∀ e ∈ certRowsW_20_27_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c2 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1240), (20, 8, 1, 1240), (20, 8, 2, 1240), (20, 8, 3, 1240), (20, 8, 4, 1240),
   (20, 8, 5, 1240), (20, 8, 6, 1240), (20, 8, 7, 1044)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c3_pass :
    ∀ e ∈ certRowsW_20_27_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c3 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1161), (20, 9, 1, 1161), (20, 9, 2, 1161), (20, 9, 3, 1161), (20, 9, 4, 1161),
   (20, 9, 5, 1161), (20, 9, 6, 1161), (20, 9, 7, 1161), (20, 9, 8, 984)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c4_pass :
    ∀ e ∈ certRowsW_20_27_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c4 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1068), (20, 10, 1, 1068), (20, 10, 2, 1068), (20, 10, 3, 1068), (20, 10, 4, 1068),
   (20, 10, 5, 1068), (20, 10, 6, 1068), (20, 10, 7, 1068), (20, 10, 8, 1068), (20, 10, 9, 905)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c5_pass :
    ∀ e ∈ certRowsW_20_27_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c5 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 962), (20, 11, 1, 962), (20, 11, 2, 962), (20, 11, 3, 962), (20, 11, 4, 962),
   (20, 11, 5, 962), (20, 11, 6, 962), (20, 11, 7, 962), (20, 11, 8, 962), (20, 11, 9, 962),
   (20, 11, 10, 812)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c6_pass :
    ∀ e ∈ certRowsW_20_27_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c6 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 847), (20, 12, 1, 847), (20, 12, 2, 847), (20, 12, 3, 847), (20, 12, 4, 847),
   (20, 12, 5, 847), (20, 12, 6, 847), (20, 12, 7, 847), (20, 12, 8, 847), (20, 12, 9, 847),
   (20, 12, 10, 847), (20, 12, 11, 706)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c7_pass :
    ∀ e ∈ certRowsW_20_27_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c7 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 725), (20, 13, 1, 725), (20, 13, 2, 725), (20, 13, 3, 725), (20, 13, 4, 725),
   (20, 13, 5, 725), (20, 13, 6, 725), (20, 13, 7, 725), (20, 13, 8, 725), (20, 13, 9, 725),
   (20, 13, 10, 725), (20, 13, 11, 725)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c8_pass :
    ∀ e ∈ certRowsW_20_27_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c8 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 591)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c9_pass :
    ∀ e ∈ certRowsW_20_27_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c9 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 597), (20, 14, 1, 597), (20, 14, 2, 597), (20, 14, 3, 597), (20, 14, 4, 597),
   (20, 14, 5, 597), (20, 14, 6, 597), (20, 14, 7, 597), (20, 14, 8, 597), (20, 14, 9, 597),
   (20, 14, 10, 597), (20, 14, 11, 597)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c10_pass :
    ∀ e ∈ certRowsW_20_27_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c10 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 597), (20, 14, 13, 469)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c11_pass :
    ∀ e ∈ certRowsW_20_27_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c11 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 467), (20, 15, 1, 467), (20, 15, 2, 467), (20, 15, 3, 467), (20, 15, 4, 467),
   (20, 15, 5, 467), (20, 15, 6, 467), (20, 15, 7, 467), (20, 15, 8, 467), (20, 15, 9, 467),
   (20, 15, 10, 467), (20, 15, 11, 467)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c12_pass :
    ∀ e ∈ certRowsW_20_27_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c12 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 467), (20, 15, 13, 467), (20, 15, 14, 341)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c13_pass :
    ∀ e ∈ certRowsW_20_27_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c13 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 338), (20, 16, 1, 338), (20, 16, 2, 338), (20, 16, 3, 338), (20, 16, 4, 338),
   (20, 16, 5, 338), (20, 16, 6, 338), (20, 16, 7, 338), (20, 16, 8, 338), (20, 16, 9, 338),
   (20, 16, 10, 338), (20, 16, 11, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c14_pass :
    ∀ e ∈ certRowsW_20_27_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c14 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 338), (20, 16, 13, 338), (20, 16, 14, 338), (20, 16, 15, 211)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c15_pass :
    ∀ e ∈ certRowsW_20_27_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c15 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 215), (20, 17, 1, 215), (20, 17, 2, 215), (20, 17, 3, 215), (20, 17, 4, 215),
   (20, 17, 5, 215), (20, 17, 6, 215), (20, 17, 7, 215), (20, 17, 8, 215), (20, 17, 9, 215),
   (20, 17, 10, 215), (20, 17, 11, 215)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c16_pass :
    ∀ e ∈ certRowsW_20_27_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c16 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 215), (20, 17, 13, 215), (20, 17, 14, 215), (20, 17, 15, 170), (20, 17, 16, 82)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c17_pass :
    ∀ e ∈ certRowsW_20_27_8_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c17 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_27_8_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 11, 68), (20, 18, 13, 55), (20, 18, 14, 45), (20, 18, 15, 30), (20, 18, 16, 6)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_27_8_c18_pass :
    ∀ e ∈ certRowsW_20_27_8_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_27_8_c18 (by decide +kernel)
  rwa [show (((27 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((27 : ℚ) / 8) by norm_num] at h

def certRowsW_20_55_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1334), (20, 4, 1, 1334), (20, 4, 2, 1334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c0_pass :
    ∀ e ∈ certRowsW_20_55_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c0 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1346), (20, 5, 1, 1346), (20, 5, 2, 1346), (20, 5, 3, 1346), (20, 5, 4, 1078)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c1_pass :
    ∀ e ∈ certRowsW_20_55_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c1 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1336), (20, 6, 1, 1336), (20, 6, 2, 1336), (20, 6, 3, 1336), (20, 6, 4, 1336),
   (20, 6, 5, 1090)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c2_pass :
    ∀ e ∈ certRowsW_20_55_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c2 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1298), (20, 7, 1, 1298), (20, 7, 2, 1298), (20, 7, 3, 1298), (20, 7, 4, 1298),
   (20, 7, 5, 1298), (20, 7, 6, 1080)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c3_pass :
    ∀ e ∈ certRowsW_20_55_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c3 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1238), (20, 8, 1, 1238), (20, 8, 2, 1238), (20, 8, 3, 1238), (20, 8, 4, 1238),
   (20, 8, 5, 1238), (20, 8, 6, 1238), (20, 8, 7, 1042)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c4_pass :
    ∀ e ∈ certRowsW_20_55_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c4 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1159), (20, 9, 1, 1159), (20, 9, 2, 1159), (20, 9, 3, 1159), (20, 9, 4, 1159),
   (20, 9, 5, 1159), (20, 9, 6, 1159), (20, 9, 7, 1159), (20, 9, 8, 982)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c5_pass :
    ∀ e ∈ certRowsW_20_55_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c5 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1066), (20, 10, 1, 1066), (20, 10, 2, 1066), (20, 10, 3, 1066), (20, 10, 4, 1066),
   (20, 10, 5, 1066), (20, 10, 6, 1066), (20, 10, 7, 1066), (20, 10, 8, 1066), (20, 10, 9, 903)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c6_pass :
    ∀ e ∈ certRowsW_20_55_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c6 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 961), (20, 11, 1, 961), (20, 11, 2, 961), (20, 11, 3, 961), (20, 11, 4, 961),
   (20, 11, 5, 961), (20, 11, 6, 961), (20, 11, 7, 961), (20, 11, 8, 961), (20, 11, 9, 961),
   (20, 11, 10, 810)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c7_pass :
    ∀ e ∈ certRowsW_20_55_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c7 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 846), (20, 12, 1, 846), (20, 12, 2, 846), (20, 12, 3, 846), (20, 12, 4, 846),
   (20, 12, 5, 846), (20, 12, 6, 846), (20, 12, 7, 846), (20, 12, 8, 846), (20, 12, 9, 846),
   (20, 12, 10, 846), (20, 12, 11, 705)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c8_pass :
    ∀ e ∈ certRowsW_20_55_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c8 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 723), (20, 13, 1, 723), (20, 13, 2, 723), (20, 13, 3, 723), (20, 13, 4, 723),
   (20, 13, 5, 723), (20, 13, 6, 723), (20, 13, 7, 723), (20, 13, 8, 723), (20, 13, 9, 723),
   (20, 13, 10, 723), (20, 13, 11, 723)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c9_pass :
    ∀ e ∈ certRowsW_20_55_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c9 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 590)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c10_pass :
    ∀ e ∈ certRowsW_20_55_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c10 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 596), (20, 14, 1, 596), (20, 14, 2, 596), (20, 14, 3, 596), (20, 14, 4, 596),
   (20, 14, 5, 596), (20, 14, 6, 596), (20, 14, 7, 596), (20, 14, 8, 596), (20, 14, 9, 596),
   (20, 14, 10, 596), (20, 14, 11, 596)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c11_pass :
    ∀ e ∈ certRowsW_20_55_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c11 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 596), (20, 14, 13, 467)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c12_pass :
    ∀ e ∈ certRowsW_20_55_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c12 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 466), (20, 15, 1, 466), (20, 15, 2, 466), (20, 15, 3, 466), (20, 15, 4, 466),
   (20, 15, 5, 466), (20, 15, 6, 466), (20, 15, 7, 466), (20, 15, 8, 466), (20, 15, 9, 466),
   (20, 15, 10, 466), (20, 15, 11, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c13_pass :
    ∀ e ∈ certRowsW_20_55_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c13 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 466), (20, 15, 13, 466), (20, 15, 14, 340)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c14_pass :
    ∀ e ∈ certRowsW_20_55_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c14 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 337), (20, 16, 1, 337), (20, 16, 2, 337), (20, 16, 3, 337), (20, 16, 4, 337),
   (20, 16, 5, 337), (20, 16, 6, 337), (20, 16, 7, 337), (20, 16, 8, 337), (20, 16, 9, 337),
   (20, 16, 10, 337), (20, 16, 11, 337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c15_pass :
    ∀ e ∈ certRowsW_20_55_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c15 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 337), (20, 16, 13, 337), (20, 16, 14, 337), (20, 16, 15, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c16_pass :
    ∀ e ∈ certRowsW_20_55_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c16 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 214), (20, 17, 1, 214), (20, 17, 2, 214), (20, 17, 3, 214), (20, 17, 4, 214),
   (20, 17, 5, 214), (20, 17, 6, 214), (20, 17, 7, 214), (20, 17, 8, 214), (20, 17, 9, 214),
   (20, 17, 10, 214), (20, 17, 11, 214)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c17_pass :
    ∀ e ∈ certRowsW_20_55_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c17 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 214), (20, 17, 13, 214), (20, 17, 14, 214), (20, 17, 15, 169), (20, 17, 16, 81)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c18_pass :
    ∀ e ∈ certRowsW_20_55_16_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c18 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_55_16_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 11, 67), (20, 18, 12, 62), (20, 18, 16, 5)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_55_16_c19_pass :
    ∀ e ∈ certRowsW_20_55_16_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 55 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_55_16_c19 (by decide +kernel)
  rwa [show (((55 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((55 : ℚ) / 16) by norm_num] at h

def certRowsW_20_7_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1344), (20, 5, 1, 1344), (20, 5, 2, 1344), (20, 5, 3, 1344)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c0_pass :
    ∀ e ∈ certRowsW_20_7_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1334), (20, 6, 1, 1334), (20, 6, 2, 1334), (20, 6, 3, 1334), (20, 6, 4, 1334),
   (20, 6, 5, 1088)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c1_pass :
    ∀ e ∈ certRowsW_20_7_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1296), (20, 7, 1, 1296), (20, 7, 2, 1296), (20, 7, 3, 1296), (20, 7, 4, 1296),
   (20, 7, 5, 1296), (20, 7, 6, 1078)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c2_pass :
    ∀ e ∈ certRowsW_20_7_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1236), (20, 8, 1, 1236), (20, 8, 2, 1236), (20, 8, 3, 1236), (20, 8, 4, 1236),
   (20, 8, 5, 1236), (20, 8, 6, 1236), (20, 8, 7, 1040)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c3_pass :
    ∀ e ∈ certRowsW_20_7_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1157), (20, 9, 1, 1157), (20, 9, 2, 1157), (20, 9, 3, 1157), (20, 9, 4, 1157),
   (20, 9, 5, 1157), (20, 9, 6, 1157), (20, 9, 7, 1157), (20, 9, 8, 980)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c4_pass :
    ∀ e ∈ certRowsW_20_7_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1064), (20, 10, 1, 1064), (20, 10, 2, 1064), (20, 10, 3, 1064), (20, 10, 4, 1064),
   (20, 10, 5, 1064), (20, 10, 6, 1064), (20, 10, 7, 1064), (20, 10, 8, 1064), (20, 10, 9, 901)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c5_pass :
    ∀ e ∈ certRowsW_20_7_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 959), (20, 11, 1, 959), (20, 11, 2, 959), (20, 11, 3, 959), (20, 11, 4, 959),
   (20, 11, 5, 959), (20, 11, 6, 959), (20, 11, 7, 959), (20, 11, 8, 959), (20, 11, 9, 959),
   (20, 11, 10, 808)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c6_pass :
    ∀ e ∈ certRowsW_20_7_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 844), (20, 12, 1, 844), (20, 12, 2, 844), (20, 12, 3, 844), (20, 12, 4, 844),
   (20, 12, 5, 844), (20, 12, 6, 844), (20, 12, 7, 844), (20, 12, 8, 844), (20, 12, 9, 844),
   (20, 12, 10, 844), (20, 12, 11, 703)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c7_pass :
    ∀ e ∈ certRowsW_20_7_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 722), (20, 13, 1, 722), (20, 13, 2, 722), (20, 13, 3, 722), (20, 13, 4, 722),
   (20, 13, 5, 722), (20, 13, 6, 722), (20, 13, 7, 722), (20, 13, 8, 722), (20, 13, 9, 722),
   (20, 13, 10, 722), (20, 13, 11, 722)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c8_pass :
    ∀ e ∈ certRowsW_20_7_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 588)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c9_pass :
    ∀ e ∈ certRowsW_20_7_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 594), (20, 14, 1, 594), (20, 14, 2, 594), (20, 14, 3, 594), (20, 14, 4, 594),
   (20, 14, 5, 594), (20, 14, 6, 594), (20, 14, 7, 594), (20, 14, 8, 594), (20, 14, 9, 594),
   (20, 14, 10, 594), (20, 14, 11, 594)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c10_pass :
    ∀ e ∈ certRowsW_20_7_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 594), (20, 14, 13, 466)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c11_pass :
    ∀ e ∈ certRowsW_20_7_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 465), (20, 15, 1, 465), (20, 15, 2, 465), (20, 15, 3, 465), (20, 15, 4, 465),
   (20, 15, 5, 465), (20, 15, 6, 465), (20, 15, 7, 465), (20, 15, 8, 465), (20, 15, 9, 465),
   (20, 15, 10, 465), (20, 15, 11, 465)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c12_pass :
    ∀ e ∈ certRowsW_20_7_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 465), (20, 15, 13, 465), (20, 15, 14, 338)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c13_pass :
    ∀ e ∈ certRowsW_20_7_2_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 336), (20, 16, 1, 336), (20, 16, 2, 336), (20, 16, 3, 336), (20, 16, 4, 336),
   (20, 16, 5, 336), (20, 16, 6, 336), (20, 16, 7, 336), (20, 16, 8, 336), (20, 16, 9, 336),
   (20, 16, 10, 336), (20, 16, 11, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c14_pass :
    ∀ e ∈ certRowsW_20_7_2_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 336), (20, 16, 13, 336), (20, 16, 14, 336), (20, 16, 15, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c15_pass :
    ∀ e ∈ certRowsW_20_7_2_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c15 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 213), (20, 17, 1, 213), (20, 17, 2, 213), (20, 17, 3, 213), (20, 17, 4, 213),
   (20, 17, 5, 213), (20, 17, 6, 213), (20, 17, 7, 213), (20, 17, 8, 213), (20, 17, 9, 213),
   (20, 17, 10, 213), (20, 17, 11, 213)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c16_pass :
    ∀ e ∈ certRowsW_20_7_2_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c16 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 213), (20, 17, 13, 213), (20, 17, 14, 213), (20, 17, 15, 168), (20, 17, 16, 80)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c17_pass :
    ∀ e ∈ certRowsW_20_7_2_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c17 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_7_2_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 10, 71), (20, 18, 11, 66), (20, 18, 12, 61), (20, 18, 13, 54), (20, 18, 14, 44),
   (20, 18, 15, 29), (20, 18, 16, 4)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_2_c18_pass :
    ∀ e ∈ certRowsW_20_7_2_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_2_c18 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((7 : ℚ) / 2) by norm_num] at h

def certRowsW_20_29_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1333), (20, 4, 1, 1333), (20, 4, 2, 1333)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c0_pass :
    ∀ e ∈ certRowsW_20_29_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c0 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1341), (20, 5, 1, 1341), (20, 5, 2, 1341), (20, 5, 3, 1341), (20, 5, 4, 1077)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c1_pass :
    ∀ e ∈ certRowsW_20_29_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c1 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1330), (20, 6, 1, 1330), (20, 6, 2, 1330), (20, 6, 3, 1330), (20, 6, 4, 1330),
   (20, 6, 5, 1085)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c2_pass :
    ∀ e ∈ certRowsW_20_29_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c2 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1292), (20, 7, 1, 1292), (20, 7, 2, 1292), (20, 7, 3, 1292), (20, 7, 4, 1292),
   (20, 7, 5, 1292), (20, 7, 6, 1074)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c3_pass :
    ∀ e ∈ certRowsW_20_29_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c3 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1232), (20, 8, 1, 1232), (20, 8, 2, 1232), (20, 8, 3, 1232), (20, 8, 4, 1232),
   (20, 8, 5, 1232), (20, 8, 6, 1232), (20, 8, 7, 1036)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c4_pass :
    ∀ e ∈ certRowsW_20_29_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c4 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1154), (20, 9, 1, 1154), (20, 9, 2, 1154), (20, 9, 3, 1154), (20, 9, 4, 1154),
   (20, 9, 5, 1154), (20, 9, 6, 1154), (20, 9, 7, 1154), (20, 9, 8, 976)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c5_pass :
    ∀ e ∈ certRowsW_20_29_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c5 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1061), (20, 10, 1, 1061), (20, 10, 2, 1061), (20, 10, 3, 1061), (20, 10, 4, 1061),
   (20, 10, 5, 1061), (20, 10, 6, 1061), (20, 10, 7, 1061), (20, 10, 8, 1061), (20, 10, 9, 898)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c6_pass :
    ∀ e ∈ certRowsW_20_29_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c6 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 956), (20, 11, 1, 956), (20, 11, 2, 956), (20, 11, 3, 956), (20, 11, 4, 956),
   (20, 11, 5, 956), (20, 11, 6, 956), (20, 11, 7, 956), (20, 11, 8, 956), (20, 11, 9, 956),
   (20, 11, 10, 805)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c7_pass :
    ∀ e ∈ certRowsW_20_29_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c7 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 841), (20, 12, 1, 841), (20, 12, 2, 841), (20, 12, 3, 841), (20, 12, 4, 841),
   (20, 12, 5, 841), (20, 12, 6, 841), (20, 12, 7, 841), (20, 12, 8, 841), (20, 12, 9, 841),
   (20, 12, 10, 841), (20, 12, 11, 700)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c8_pass :
    ∀ e ∈ certRowsW_20_29_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c8 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 719), (20, 13, 1, 719), (20, 13, 2, 719), (20, 13, 3, 719), (20, 13, 4, 719),
   (20, 13, 5, 719), (20, 13, 6, 719), (20, 13, 7, 719), (20, 13, 8, 719), (20, 13, 9, 719),
   (20, 13, 10, 719), (20, 13, 11, 719)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c9_pass :
    ∀ e ∈ certRowsW_20_29_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c9 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 585)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c10_pass :
    ∀ e ∈ certRowsW_20_29_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c10 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 592), (20, 14, 1, 592), (20, 14, 2, 592), (20, 14, 3, 592), (20, 14, 4, 592),
   (20, 14, 5, 592), (20, 14, 6, 592), (20, 14, 7, 592), (20, 14, 8, 592), (20, 14, 9, 592),
   (20, 14, 10, 592), (20, 14, 11, 592)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c11_pass :
    ∀ e ∈ certRowsW_20_29_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c11 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 592), (20, 14, 13, 463)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c12_pass :
    ∀ e ∈ certRowsW_20_29_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c12 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 462), (20, 15, 1, 462), (20, 15, 2, 462), (20, 15, 3, 462), (20, 15, 4, 462),
   (20, 15, 5, 462), (20, 15, 6, 462), (20, 15, 7, 462), (20, 15, 8, 462), (20, 15, 9, 462),
   (20, 15, 10, 462), (20, 15, 11, 462)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c13_pass :
    ∀ e ∈ certRowsW_20_29_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c13 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 462), (20, 15, 13, 462), (20, 15, 14, 336)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c14_pass :
    ∀ e ∈ certRowsW_20_29_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c14 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 334), (20, 16, 1, 334), (20, 16, 2, 334), (20, 16, 3, 334), (20, 16, 4, 334),
   (20, 16, 5, 334), (20, 16, 6, 334), (20, 16, 7, 334), (20, 16, 8, 334), (20, 16, 9, 334),
   (20, 16, 10, 334), (20, 16, 11, 334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c15_pass :
    ∀ e ∈ certRowsW_20_29_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c15 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 334), (20, 16, 13, 334), (20, 16, 14, 334), (20, 16, 15, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c16_pass :
    ∀ e ∈ certRowsW_20_29_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c16 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 212), (20, 17, 1, 212), (20, 17, 2, 212), (20, 17, 3, 212), (20, 17, 4, 212),
   (20, 17, 5, 212), (20, 17, 6, 212), (20, 17, 7, 212), (20, 17, 8, 212), (20, 17, 9, 212),
   (20, 17, 10, 212), (20, 17, 11, 212)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c17_pass :
    ∀ e ∈ certRowsW_20_29_8_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c17 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 212), (20, 17, 13, 212), (20, 17, 14, 212), (20, 17, 15, 166), (20, 17, 16, 78)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c18_pass :
    ∀ e ∈ certRowsW_20_29_8_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c18 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_29_8_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 10, 70), (20, 18, 11, 65), (20, 18, 12, 60), (20, 18, 13, 53), (20, 18, 14, 42),
   (20, 18, 15, 28), (20, 18, 16, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_29_8_c19_pass :
    ∀ e ∈ certRowsW_20_29_8_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_29_8_c19 (by decide +kernel)
  rwa [show (((29 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((29 : ℚ) / 8) by norm_num] at h

def certRowsW_20_61_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1337), (20, 5, 1, 1337), (20, 5, 2, 1337), (20, 5, 3, 1337)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c0_pass :
    ∀ e ∈ certRowsW_20_61_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c0 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1324), (20, 6, 1, 1324), (20, 6, 2, 1324), (20, 6, 3, 1324), (20, 6, 4, 1324),
   (20, 6, 5, 1081)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c1_pass :
    ∀ e ∈ certRowsW_20_61_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c1 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1286), (20, 7, 1, 1286), (20, 7, 2, 1286), (20, 7, 3, 1286), (20, 7, 4, 1286),
   (20, 7, 5, 1286), (20, 7, 6, 1068)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c2_pass :
    ∀ e ∈ certRowsW_20_61_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c2 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1226), (20, 8, 1, 1226), (20, 8, 2, 1226), (20, 8, 3, 1226), (20, 8, 4, 1226),
   (20, 8, 5, 1226), (20, 8, 6, 1226), (20, 8, 7, 1030)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c3_pass :
    ∀ e ∈ certRowsW_20_61_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c3 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1148), (20, 9, 1, 1148), (20, 9, 2, 1148), (20, 9, 3, 1148), (20, 9, 4, 1148),
   (20, 9, 5, 1148), (20, 9, 6, 1148), (20, 9, 7, 1148), (20, 9, 8, 970)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c4_pass :
    ∀ e ∈ certRowsW_20_61_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c4 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1056), (20, 10, 1, 1056), (20, 10, 2, 1056), (20, 10, 3, 1056), (20, 10, 4, 1056),
   (20, 10, 5, 1056), (20, 10, 6, 1056), (20, 10, 7, 1056), (20, 10, 8, 1056), (20, 10, 9, 892)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c5_pass :
    ∀ e ∈ certRowsW_20_61_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c5 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 951), (20, 11, 1, 951), (20, 11, 2, 951), (20, 11, 3, 951), (20, 11, 4, 951),
   (20, 11, 5, 951), (20, 11, 6, 951), (20, 11, 7, 951), (20, 11, 8, 951), (20, 11, 9, 951),
   (20, 11, 10, 800)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c6_pass :
    ∀ e ∈ certRowsW_20_61_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c6 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 836), (20, 12, 1, 836), (20, 12, 2, 836), (20, 12, 3, 836), (20, 12, 4, 836),
   (20, 12, 5, 836), (20, 12, 6, 836), (20, 12, 7, 836), (20, 12, 8, 836), (20, 12, 9, 836),
   (20, 12, 10, 836), (20, 12, 11, 695)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c7_pass :
    ∀ e ∈ certRowsW_20_61_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c7 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 715), (20, 13, 1, 715), (20, 13, 2, 715), (20, 13, 3, 715), (20, 13, 4, 715),
   (20, 13, 5, 715), (20, 13, 6, 715), (20, 13, 7, 715), (20, 13, 8, 715), (20, 13, 9, 715),
   (20, 13, 10, 715), (20, 13, 11, 715)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c8_pass :
    ∀ e ∈ certRowsW_20_61_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c8 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 580)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c9_pass :
    ∀ e ∈ certRowsW_20_61_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c9 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 588), (20, 14, 1, 588), (20, 14, 2, 588), (20, 14, 3, 588), (20, 14, 4, 588),
   (20, 14, 5, 588), (20, 14, 6, 588), (20, 14, 7, 588), (20, 14, 8, 588), (20, 14, 9, 588),
   (20, 14, 10, 588), (20, 14, 11, 588)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c10_pass :
    ∀ e ∈ certRowsW_20_61_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c10 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 588), (20, 14, 13, 459)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c11_pass :
    ∀ e ∈ certRowsW_20_61_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c11 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 459), (20, 15, 1, 459), (20, 15, 2, 459), (20, 15, 3, 459), (20, 15, 4, 459),
   (20, 15, 5, 459), (20, 15, 6, 459), (20, 15, 7, 459), (20, 15, 8, 459), (20, 15, 9, 459),
   (20, 15, 10, 459), (20, 15, 11, 459)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c12_pass :
    ∀ e ∈ certRowsW_20_61_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c12 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 459), (20, 15, 13, 459), (20, 15, 14, 332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c13_pass :
    ∀ e ∈ certRowsW_20_61_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c13 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 15, 203)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c14_pass :
    ∀ e ∈ certRowsW_20_61_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c14 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 210), (20, 17, 1, 210), (20, 17, 2, 210), (20, 17, 3, 210), (20, 17, 4, 210),
   (20, 17, 5, 210), (20, 17, 6, 210), (20, 17, 7, 210), (20, 17, 8, 210), (20, 17, 9, 210),
   (20, 17, 10, 210), (20, 17, 11, 210)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c15_pass :
    ∀ e ∈ certRowsW_20_61_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c15 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 210), (20, 17, 13, 210), (20, 17, 14, 210), (20, 17, 15, 164)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c16_pass :
    ∀ e ∈ certRowsW_20_61_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c16 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_61_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 11, 64), (20, 18, 13, 51), (20, 18, 14, 41), (20, 18, 15, 26)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_61_16_c17_pass :
    ∀ e ∈ certRowsW_20_61_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_61_16_c17 (by decide +kernel)
  rwa [show (((61 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((61 : ℚ) / 16) by norm_num] at h

def certRowsW_20_31_8_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1332), (20, 4, 1, 1332), (20, 4, 2, 1332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c0_pass :
    ∀ e ∈ certRowsW_20_31_8_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c0 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1336), (20, 5, 1, 1336), (20, 5, 2, 1336), (20, 5, 3, 1336), (20, 5, 4, 1076)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c1_pass :
    ∀ e ∈ certRowsW_20_31_8_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c1 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1322), (20, 6, 1, 1322), (20, 6, 2, 1322), (20, 6, 3, 1322), (20, 6, 4, 1322),
   (20, 6, 5, 1080)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c2_pass :
    ∀ e ∈ certRowsW_20_31_8_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c2 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1285), (20, 7, 1, 1285), (20, 7, 2, 1285), (20, 7, 3, 1285), (20, 7, 4, 1285),
   (20, 7, 5, 1285), (20, 7, 6, 1066)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c3_pass :
    ∀ e ∈ certRowsW_20_31_8_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c3 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1225), (20, 8, 1, 1225), (20, 8, 2, 1225), (20, 8, 3, 1225), (20, 8, 4, 1225),
   (20, 8, 5, 1225), (20, 8, 6, 1225), (20, 8, 7, 1029)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c4_pass :
    ∀ e ∈ certRowsW_20_31_8_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c4 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1147), (20, 9, 1, 1147), (20, 9, 2, 1147), (20, 9, 3, 1147), (20, 9, 4, 1147),
   (20, 9, 5, 1147), (20, 9, 6, 1147), (20, 9, 7, 1147), (20, 9, 8, 969)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c5_pass :
    ∀ e ∈ certRowsW_20_31_8_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c5 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1054), (20, 10, 1, 1054), (20, 10, 2, 1054), (20, 10, 3, 1054), (20, 10, 4, 1054),
   (20, 10, 5, 1054), (20, 10, 6, 1054), (20, 10, 7, 1054), (20, 10, 8, 1054), (20, 10, 9, 891)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c6_pass :
    ∀ e ∈ certRowsW_20_31_8_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c6 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 949), (20, 11, 1, 949), (20, 11, 2, 949), (20, 11, 3, 949), (20, 11, 4, 949),
   (20, 11, 5, 949), (20, 11, 6, 949), (20, 11, 7, 949), (20, 11, 8, 949), (20, 11, 9, 949),
   (20, 11, 10, 798)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c7_pass :
    ∀ e ∈ certRowsW_20_31_8_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c7 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 835), (20, 12, 1, 835), (20, 12, 2, 835), (20, 12, 3, 835), (20, 12, 4, 835),
   (20, 12, 5, 835), (20, 12, 6, 835), (20, 12, 7, 835), (20, 12, 8, 835), (20, 12, 9, 835),
   (20, 12, 10, 835), (20, 12, 11, 693)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c8_pass :
    ∀ e ∈ certRowsW_20_31_8_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c8 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 713), (20, 13, 1, 713), (20, 13, 2, 713), (20, 13, 3, 713), (20, 13, 4, 713),
   (20, 13, 5, 713), (20, 13, 6, 713), (20, 13, 7, 713), (20, 13, 8, 713), (20, 13, 9, 713),
   (20, 13, 10, 713), (20, 13, 11, 713)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c9_pass :
    ∀ e ∈ certRowsW_20_31_8_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c9 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 579)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c10_pass :
    ∀ e ∈ certRowsW_20_31_8_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c10 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 587), (20, 14, 1, 587), (20, 14, 2, 587), (20, 14, 3, 587), (20, 14, 4, 587),
   (20, 14, 5, 587), (20, 14, 6, 587), (20, 14, 7, 587), (20, 14, 8, 587), (20, 14, 9, 587),
   (20, 14, 10, 587), (20, 14, 11, 587)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c11_pass :
    ∀ e ∈ certRowsW_20_31_8_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c11 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 587), (20, 14, 13, 457)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c12_pass :
    ∀ e ∈ certRowsW_20_31_8_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c12 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 458), (20, 15, 1, 458), (20, 15, 2, 458), (20, 15, 3, 458), (20, 15, 4, 458),
   (20, 15, 5, 458), (20, 15, 6, 458), (20, 15, 7, 458), (20, 15, 8, 458), (20, 15, 9, 458),
   (20, 15, 10, 458), (20, 15, 11, 458)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c13_pass :
    ∀ e ∈ certRowsW_20_31_8_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c13 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 458), (20, 15, 13, 458), (20, 15, 14, 331)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c14_pass :
    ∀ e ∈ certRowsW_20_31_8_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c14 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 331), (20, 16, 1, 331), (20, 16, 2, 331), (20, 16, 3, 331), (20, 16, 4, 331),
   (20, 16, 5, 331), (20, 16, 6, 331), (20, 16, 7, 331), (20, 16, 8, 331), (20, 16, 9, 331),
   (20, 16, 10, 331), (20, 16, 11, 331)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c15_pass :
    ∀ e ∈ certRowsW_20_31_8_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c15 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 331), (20, 16, 13, 331), (20, 16, 14, 331), (20, 16, 15, 202)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c16_pass :
    ∀ e ∈ certRowsW_20_31_8_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c16 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 209), (20, 17, 1, 209), (20, 17, 2, 209), (20, 17, 3, 209), (20, 17, 4, 209),
   (20, 17, 5, 209), (20, 17, 6, 209), (20, 17, 7, 209), (20, 17, 8, 209), (20, 17, 9, 209),
   (20, 17, 10, 209), (20, 17, 11, 209)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c17_pass :
    ∀ e ∈ certRowsW_20_31_8_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c17 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 209), (20, 17, 13, 209), (20, 17, 14, 209), (20, 17, 15, 163), (20, 17, 16, 75)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c18_pass :
    ∀ e ∈ certRowsW_20_31_8_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c18 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_31_8_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 9, 71), (20, 18, 10, 68), (20, 18, 11, 63), (20, 18, 12, 58), (20, 18, 13, 50),
   (20, 18, 14, 40), (20, 18, 15, 25), (20, 18, 16, 1)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_31_8_c19_pass :
    ∀ e ∈ certRowsW_20_31_8_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_31_8_c19 (by decide +kernel)
  rwa [show (((31 : ℕ) : ℚ) / ((8 : ℕ) : ℚ)) = ((31 : ℚ) / 8) by norm_num] at h

def certRowsW_20_4_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1334), (20, 5, 1, 1334), (20, 5, 2, 1334), (20, 5, 3, 1334)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c0_pass :
    ∀ e ∈ certRowsW_20_4_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c0 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1319), (20, 6, 1, 1319), (20, 6, 2, 1319), (20, 6, 3, 1319), (20, 6, 4, 1319),
   (20, 6, 5, 1078)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c1_pass :
    ∀ e ∈ certRowsW_20_4_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c1 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1281), (20, 7, 1, 1281), (20, 7, 2, 1281), (20, 7, 3, 1281), (20, 7, 4, 1281),
   (20, 7, 5, 1281), (20, 7, 6, 1063)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c2_pass :
    ∀ e ∈ certRowsW_20_4_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c2 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1221), (20, 8, 1, 1221), (20, 8, 2, 1221), (20, 8, 3, 1221), (20, 8, 4, 1221),
   (20, 8, 5, 1221), (20, 8, 6, 1221), (20, 8, 7, 1025)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c3_pass :
    ∀ e ∈ certRowsW_20_4_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c3 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1143), (20, 9, 1, 1143), (20, 9, 2, 1143), (20, 9, 3, 1143), (20, 9, 4, 1143),
   (20, 9, 5, 1143), (20, 9, 6, 1143), (20, 9, 7, 1143), (20, 9, 8, 965)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c4_pass :
    ∀ e ∈ certRowsW_20_4_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c4 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1051), (20, 10, 1, 1051), (20, 10, 2, 1051), (20, 10, 3, 1051), (20, 10, 4, 1051),
   (20, 10, 5, 1051), (20, 10, 6, 1051), (20, 10, 7, 1051), (20, 10, 8, 1051), (20, 10, 9, 887)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c5_pass :
    ∀ e ∈ certRowsW_20_4_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c5 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 946), (20, 11, 1, 946), (20, 11, 2, 946), (20, 11, 3, 946), (20, 11, 4, 946),
   (20, 11, 5, 946), (20, 11, 6, 946), (20, 11, 7, 946), (20, 11, 8, 946), (20, 11, 9, 946),
   (20, 11, 10, 795)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c6_pass :
    ∀ e ∈ certRowsW_20_4_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c6 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 832), (20, 12, 1, 832), (20, 12, 2, 832), (20, 12, 3, 832), (20, 12, 4, 832),
   (20, 12, 5, 832), (20, 12, 6, 832), (20, 12, 7, 832), (20, 12, 8, 832), (20, 12, 9, 832),
   (20, 12, 10, 832), (20, 12, 11, 690)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c7_pass :
    ∀ e ∈ certRowsW_20_4_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c7 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 711), (20, 13, 1, 711), (20, 13, 2, 711), (20, 13, 3, 711), (20, 13, 4, 711),
   (20, 13, 5, 711), (20, 13, 6, 711), (20, 13, 7, 711), (20, 13, 8, 711), (20, 13, 9, 711),
   (20, 13, 10, 711), (20, 13, 11, 711)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c8_pass :
    ∀ e ∈ certRowsW_20_4_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c8 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 576)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c9_pass :
    ∀ e ∈ certRowsW_20_4_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c9 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 584), (20, 14, 1, 584), (20, 14, 2, 584), (20, 14, 3, 584), (20, 14, 4, 584),
   (20, 14, 5, 584), (20, 14, 6, 584), (20, 14, 7, 584), (20, 14, 8, 584), (20, 14, 9, 584),
   (20, 14, 10, 584), (20, 14, 11, 584)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c10_pass :
    ∀ e ∈ certRowsW_20_4_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c10 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 584), (20, 14, 13, 455)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c11_pass :
    ∀ e ∈ certRowsW_20_4_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c11 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 456), (20, 15, 1, 456), (20, 15, 2, 456), (20, 15, 3, 456), (20, 15, 4, 456),
   (20, 15, 5, 456), (20, 15, 6, 456), (20, 15, 7, 456), (20, 15, 8, 456), (20, 15, 9, 456),
   (20, 15, 10, 456), (20, 15, 11, 456)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c12_pass :
    ∀ e ∈ certRowsW_20_4_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c12 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 456), (20, 15, 13, 456), (20, 15, 14, 328)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c13_pass :
    ∀ e ∈ certRowsW_20_4_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c13 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 329), (20, 16, 1, 329), (20, 16, 2, 329), (20, 16, 3, 329), (20, 16, 4, 329),
   (20, 16, 5, 329), (20, 16, 6, 329), (20, 16, 7, 329), (20, 16, 8, 329), (20, 16, 9, 329),
   (20, 16, 10, 329), (20, 16, 11, 329)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c14_pass :
    ∀ e ∈ certRowsW_20_4_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c14 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 329), (20, 16, 13, 329), (20, 16, 14, 329), (20, 16, 15, 200)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c15_pass :
    ∀ e ∈ certRowsW_20_4_1_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c15 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 208), (20, 17, 1, 208), (20, 17, 2, 208), (20, 17, 3, 208), (20, 17, 4, 208),
   (20, 17, 5, 208), (20, 17, 6, 208), (20, 17, 7, 208), (20, 17, 8, 208), (20, 17, 9, 208),
   (20, 17, 10, 208), (20, 17, 11, 208)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c16_pass :
    ∀ e ∈ certRowsW_20_4_1_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c16 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 208), (20, 17, 13, 208), (20, 17, 14, 208), (20, 17, 15, 162), (20, 17, 16, 73)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c17_pass :
    ∀ e ∈ certRowsW_20_4_1_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c17 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_4_1_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 9, 70), (20, 18, 10, 67), (20, 18, 11, 62), (20, 18, 12, 57), (20, 18, 13, 49),
   (20, 18, 14, 39), (20, 18, 15, 24), (20, 18, 16, 0)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_4_1_c18_pass :
    ∀ e ∈ certRowsW_20_4_1_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_4_1_c18 (by decide +kernel)
  rwa [show (((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((4 : ℚ)) by norm_num] at h

def certRowsW_20_67_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1332), (20, 5, 1, 1332), (20, 5, 2, 1332), (20, 5, 3, 1332)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c0_pass :
    ∀ e ∈ certRowsW_20_67_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c0 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1313), (20, 6, 1, 1313), (20, 6, 2, 1313), (20, 6, 3, 1313), (20, 6, 4, 1313),
   (20, 6, 5, 1076)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c1_pass :
    ∀ e ∈ certRowsW_20_67_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c1 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1276), (20, 7, 1, 1276), (20, 7, 2, 1276), (20, 7, 3, 1276), (20, 7, 4, 1276),
   (20, 7, 5, 1276), (20, 7, 6, 1057)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c2_pass :
    ∀ e ∈ certRowsW_20_67_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c2 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1216), (20, 8, 1, 1216), (20, 8, 2, 1216), (20, 8, 3, 1216), (20, 8, 4, 1216),
   (20, 8, 5, 1216), (20, 8, 6, 1216), (20, 8, 7, 1020)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c3_pass :
    ∀ e ∈ certRowsW_20_67_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c3 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1139), (20, 9, 1, 1139), (20, 9, 2, 1139), (20, 9, 3, 1139), (20, 9, 4, 1139),
   (20, 9, 5, 1139), (20, 9, 6, 1139), (20, 9, 7, 1139), (20, 9, 8, 960)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c4_pass :
    ∀ e ∈ certRowsW_20_67_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c4 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1046), (20, 10, 1, 1046), (20, 10, 2, 1046), (20, 10, 3, 1046), (20, 10, 4, 1046),
   (20, 10, 5, 1046), (20, 10, 6, 1046), (20, 10, 7, 1046), (20, 10, 8, 1046), (20, 10, 9, 883)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c5_pass :
    ∀ e ∈ certRowsW_20_67_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c5 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 942), (20, 11, 1, 942), (20, 11, 2, 942), (20, 11, 3, 942), (20, 11, 4, 942),
   (20, 11, 5, 942), (20, 11, 6, 942), (20, 11, 7, 942), (20, 11, 8, 942), (20, 11, 9, 942),
   (20, 11, 10, 790)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c6_pass :
    ∀ e ∈ certRowsW_20_67_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c6 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 828), (20, 12, 1, 828), (20, 12, 2, 828), (20, 12, 3, 828), (20, 12, 4, 828),
   (20, 12, 5, 828), (20, 12, 6, 828), (20, 12, 7, 828), (20, 12, 8, 828), (20, 12, 9, 828),
   (20, 12, 10, 828), (20, 12, 11, 686)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c7_pass :
    ∀ e ∈ certRowsW_20_67_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c7 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 707), (20, 13, 1, 707), (20, 13, 2, 707), (20, 13, 3, 707), (20, 13, 4, 707),
   (20, 13, 5, 707), (20, 13, 6, 707), (20, 13, 7, 707), (20, 13, 8, 707), (20, 13, 9, 707),
   (20, 13, 10, 707), (20, 13, 11, 707)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c8_pass :
    ∀ e ∈ certRowsW_20_67_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c8 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 572)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c9_pass :
    ∀ e ∈ certRowsW_20_67_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c9 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 581), (20, 14, 1, 581), (20, 14, 2, 581), (20, 14, 3, 581), (20, 14, 4, 581),
   (20, 14, 5, 581), (20, 14, 6, 581), (20, 14, 7, 581), (20, 14, 8, 581), (20, 14, 9, 581),
   (20, 14, 10, 581), (20, 14, 11, 581)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c10_pass :
    ∀ e ∈ certRowsW_20_67_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c10 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 581), (20, 14, 13, 451)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c11_pass :
    ∀ e ∈ certRowsW_20_67_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c11 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 453), (20, 15, 1, 453), (20, 15, 2, 453), (20, 15, 3, 453), (20, 15, 4, 453),
   (20, 15, 5, 453), (20, 15, 6, 453), (20, 15, 7, 453), (20, 15, 8, 453), (20, 15, 9, 453),
   (20, 15, 10, 453), (20, 15, 11, 453)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c12_pass :
    ∀ e ∈ certRowsW_20_67_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c12 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 453), (20, 15, 13, 453), (20, 15, 14, 325)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c13_pass :
    ∀ e ∈ certRowsW_20_67_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c13 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 327), (20, 16, 1, 327), (20, 16, 2, 327), (20, 16, 3, 327), (20, 16, 4, 327),
   (20, 16, 5, 327), (20, 16, 6, 327), (20, 16, 7, 327), (20, 16, 8, 327), (20, 16, 9, 327),
   (20, 16, 10, 327), (20, 16, 11, 327)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c14_pass :
    ∀ e ∈ certRowsW_20_67_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c14 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 327), (20, 16, 13, 327), (20, 16, 14, 327), (20, 16, 15, 197)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c15_pass :
    ∀ e ∈ certRowsW_20_67_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c15 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 206), (20, 17, 1, 206), (20, 17, 2, 206), (20, 17, 3, 206), (20, 17, 4, 206),
   (20, 17, 5, 206), (20, 17, 6, 206), (20, 17, 7, 206), (20, 17, 8, 206), (20, 17, 9, 206),
   (20, 17, 10, 206), (20, 17, 11, 206)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c16_pass :
    ∀ e ∈ certRowsW_20_67_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c16 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 206), (20, 17, 13, 206), (20, 17, 14, 206), (20, 17, 15, 160), (20, 17, 16, 71)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c17_pass :
    ∀ e ∈ certRowsW_20_67_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c17 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_67_16_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 69), (20, 18, 10, 65), (20, 18, 11, 61),
   (20, 18, 12, 55), (20, 18, 13, 48), (20, 18, 14, 38), (20, 18, 15, 23)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_67_16_c18_pass :
    ∀ e ∈ certRowsW_20_67_16_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_67_16_c18 (by decide +kernel)
  rwa [show (((67 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((67 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1301), (20, 6, 1, 1301), (20, 6, 2, 1301), (20, 6, 3, 1301), (20, 6, 4, 1301)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c0_pass :
    ∀ e ∈ certRowsW_20_79_16_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c0 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1257), (20, 7, 1, 1257), (20, 7, 2, 1257), (20, 7, 3, 1257), (20, 7, 4, 1257),
   (20, 7, 5, 1257), (20, 7, 6, 1045)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c1_pass :
    ∀ e ∈ certRowsW_20_79_16_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c1 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1198), (20, 8, 1, 1198), (20, 8, 2, 1198), (20, 8, 3, 1198), (20, 8, 4, 1198),
   (20, 8, 5, 1198), (20, 8, 6, 1198), (20, 8, 7, 1001)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c2_pass :
    ∀ e ∈ certRowsW_20_79_16_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c2 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1121), (20, 9, 1, 1121), (20, 9, 2, 1121), (20, 9, 3, 1121), (20, 9, 4, 1121),
   (20, 9, 5, 1121), (20, 9, 6, 1121), (20, 9, 7, 1121), (20, 9, 8, 942)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c3_pass :
    ∀ e ∈ certRowsW_20_79_16_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c3 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1030), (20, 10, 1, 1030), (20, 10, 2, 1030), (20, 10, 3, 1030), (20, 10, 4, 1030),
   (20, 10, 5, 1030), (20, 10, 6, 1030), (20, 10, 7, 1030), (20, 10, 8, 1030), (20, 10, 9, 865)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c4_pass :
    ∀ e ∈ certRowsW_20_79_16_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c4 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 926), (20, 11, 1, 926), (20, 11, 2, 926), (20, 11, 3, 926), (20, 11, 4, 926),
   (20, 11, 5, 926), (20, 11, 6, 926), (20, 11, 7, 926), (20, 11, 8, 926), (20, 11, 9, 926),
   (20, 11, 10, 774)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c5_pass :
    ∀ e ∈ certRowsW_20_79_16_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c5 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 814), (20, 12, 1, 814), (20, 12, 2, 814), (20, 12, 3, 814), (20, 12, 4, 814),
   (20, 12, 5, 814), (20, 12, 6, 814), (20, 12, 7, 814), (20, 12, 8, 814), (20, 12, 9, 814),
   (20, 12, 10, 814), (20, 12, 11, 670)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c6_pass :
    ∀ e ∈ certRowsW_20_79_16_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c6 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 694), (20, 13, 1, 694), (20, 13, 2, 694), (20, 13, 3, 694), (20, 13, 4, 694),
   (20, 13, 5, 694), (20, 13, 6, 694), (20, 13, 7, 694), (20, 13, 8, 694), (20, 13, 9, 694),
   (20, 13, 10, 694), (20, 13, 11, 694)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c7_pass :
    ∀ e ∈ certRowsW_20_79_16_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c7 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 558)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c8_pass :
    ∀ e ∈ certRowsW_20_79_16_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c8 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 570), (20, 14, 1, 570), (20, 14, 2, 570), (20, 14, 3, 570), (20, 14, 4, 570),
   (20, 14, 5, 570), (20, 14, 6, 570), (20, 14, 7, 570), (20, 14, 8, 570), (20, 14, 9, 570),
   (20, 14, 10, 570), (20, 14, 11, 570)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c9_pass :
    ∀ e ∈ certRowsW_20_79_16_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c9 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 570), (20, 14, 13, 438)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c10_pass :
    ∀ e ∈ certRowsW_20_79_16_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c10 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 443), (20, 15, 1, 443), (20, 15, 2, 443), (20, 15, 3, 443), (20, 15, 4, 443),
   (20, 15, 5, 443), (20, 15, 6, 443), (20, 15, 7, 443), (20, 15, 8, 443), (20, 15, 9, 443),
   (20, 15, 10, 443), (20, 15, 11, 443)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c11_pass :
    ∀ e ∈ certRowsW_20_79_16_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c11 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 443), (20, 15, 13, 443), (20, 15, 14, 314)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c12_pass :
    ∀ e ∈ certRowsW_20_79_16_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c12 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 318), (20, 16, 1, 318), (20, 16, 2, 318), (20, 16, 3, 318), (20, 16, 4, 318),
   (20, 16, 5, 318), (20, 16, 6, 318), (20, 16, 7, 318), (20, 16, 8, 318), (20, 16, 9, 318),
   (20, 16, 10, 318), (20, 16, 11, 318)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c13_pass :
    ∀ e ∈ certRowsW_20_79_16_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c13 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 318), (20, 16, 13, 318), (20, 16, 14, 318), (20, 16, 15, 187)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c14_pass :
    ∀ e ∈ certRowsW_20_79_16_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c14 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 200), (20, 17, 1, 200), (20, 17, 2, 200), (20, 17, 3, 200), (20, 17, 4, 200),
   (20, 17, 5, 200), (20, 17, 6, 200), (20, 17, 7, 200), (20, 17, 8, 200), (20, 17, 9, 200),
   (20, 17, 10, 200), (20, 17, 11, 200)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c15_pass :
    ∀ e ∈ certRowsW_20_79_16_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c15 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 200), (20, 17, 13, 200), (20, 17, 14, 200), (20, 17, 15, 153), (20, 17, 16, 62)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c16_pass :
    ∀ e ∈ certRowsW_20_79_16_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c16 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_79_16_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 6, 71), (20, 18, 7, 70), (20, 18, 8, 67), (20, 18, 9, 64), (20, 18, 10, 61),
   (20, 18, 11, 57), (20, 18, 12, 51), (20, 18, 13, 43), (20, 18, 14, 33), (20, 18, 15, 18)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_79_16_c17_pass :
    ∀ e ∈ certRowsW_20_79_16_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 79 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_79_16_c17 (by decide +kernel)
  rwa [show (((79 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)) = ((79 : ℚ) / 16) by norm_num] at h

def certRowsW_20_11_2_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1249), (20, 7, 1, 1249), (20, 7, 2, 1249), (20, 7, 3, 1249), (20, 7, 4, 1249),
   (20, 7, 5, 1249)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c0_pass :
    ∀ e ∈ certRowsW_20_11_2_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c0 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1186), (20, 8, 1, 1186), (20, 8, 2, 1186), (20, 8, 3, 1186), (20, 8, 4, 1186),
   (20, 8, 5, 1186), (20, 8, 6, 1186), (20, 8, 7, 993)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c1_pass :
    ∀ e ∈ certRowsW_20_11_2_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c1 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1110), (20, 9, 1, 1110), (20, 9, 2, 1110), (20, 9, 3, 1110), (20, 9, 4, 1110),
   (20, 9, 5, 1110), (20, 9, 6, 1110), (20, 9, 7, 1110), (20, 9, 8, 930)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c2_pass :
    ∀ e ∈ certRowsW_20_11_2_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c2 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1019), (20, 10, 1, 1019), (20, 10, 2, 1019), (20, 10, 3, 1019), (20, 10, 4, 1019),
   (20, 10, 5, 1019), (20, 10, 6, 1019), (20, 10, 7, 1019), (20, 10, 8, 1019), (20, 10, 9, 854)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c3_pass :
    ∀ e ∈ certRowsW_20_11_2_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c3 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 916), (20, 11, 1, 916), (20, 11, 2, 916), (20, 11, 3, 916), (20, 11, 4, 916),
   (20, 11, 5, 916), (20, 11, 6, 916), (20, 11, 7, 916), (20, 11, 8, 916), (20, 11, 9, 916),
   (20, 11, 10, 763)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c4_pass :
    ∀ e ∈ certRowsW_20_11_2_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c4 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 804), (20, 12, 1, 804), (20, 12, 2, 804), (20, 12, 3, 804), (20, 12, 4, 804),
   (20, 12, 5, 804), (20, 12, 6, 804), (20, 12, 7, 804), (20, 12, 8, 804), (20, 12, 9, 804),
   (20, 12, 10, 804), (20, 12, 11, 660)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c5_pass :
    ∀ e ∈ certRowsW_20_11_2_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c5 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 686), (20, 13, 1, 686), (20, 13, 2, 686), (20, 13, 3, 686), (20, 13, 4, 686),
   (20, 13, 5, 686), (20, 13, 6, 686), (20, 13, 7, 686), (20, 13, 8, 686), (20, 13, 9, 686),
   (20, 13, 10, 686), (20, 13, 11, 686)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c6_pass :
    ∀ e ∈ certRowsW_20_11_2_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c6 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 548)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c7_pass :
    ∀ e ∈ certRowsW_20_11_2_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c7 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 562), (20, 14, 1, 562), (20, 14, 2, 562), (20, 14, 3, 562), (20, 14, 4, 562),
   (20, 14, 5, 562), (20, 14, 6, 562), (20, 14, 7, 562), (20, 14, 8, 562), (20, 14, 9, 562),
   (20, 14, 10, 562), (20, 14, 11, 562)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c8_pass :
    ∀ e ∈ certRowsW_20_11_2_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c8 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 562), (20, 14, 13, 430)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c9_pass :
    ∀ e ∈ certRowsW_20_11_2_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c9 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 437), (20, 15, 1, 437), (20, 15, 2, 437), (20, 15, 3, 437), (20, 15, 4, 437),
   (20, 15, 5, 437), (20, 15, 6, 437), (20, 15, 7, 437), (20, 15, 8, 437), (20, 15, 9, 437),
   (20, 15, 10, 437), (20, 15, 11, 437)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c10_pass :
    ∀ e ∈ certRowsW_20_11_2_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c10 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 437), (20, 15, 13, 437), (20, 15, 14, 306)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c11_pass :
    ∀ e ∈ certRowsW_20_11_2_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c11 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 313), (20, 16, 1, 313), (20, 16, 2, 313), (20, 16, 3, 313), (20, 16, 4, 313),
   (20, 16, 5, 313), (20, 16, 6, 313), (20, 16, 7, 313), (20, 16, 8, 313), (20, 16, 9, 313),
   (20, 16, 10, 313), (20, 16, 11, 313)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c12_pass :
    ∀ e ∈ certRowsW_20_11_2_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c12 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 313), (20, 16, 13, 313), (20, 16, 14, 313), (20, 16, 15, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c13_pass :
    ∀ e ∈ certRowsW_20_11_2_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c13 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 196), (20, 17, 1, 196), (20, 17, 2, 196), (20, 17, 3, 196), (20, 17, 4, 196),
   (20, 17, 5, 196), (20, 17, 6, 196), (20, 17, 7, 196), (20, 17, 8, 196), (20, 17, 9, 196),
   (20, 17, 10, 196), (20, 17, 11, 196)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c14_pass :
    ∀ e ∈ certRowsW_20_11_2_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c14 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 196), (20, 17, 13, 196), (20, 17, 14, 196), (20, 17, 15, 149), (20, 17, 16, 57)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c15_pass :
    ∀ e ∈ certRowsW_20_11_2_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c15 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_11_2_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 5, 71), (20, 18, 6, 69), (20, 18, 7, 67), (20, 18, 8, 65), (20, 18, 9, 62),
   (20, 18, 10, 58), (20, 18, 11, 54), (20, 18, 12, 48), (20, 18, 13, 41), (20, 18, 14, 30),
   (20, 18, 15, 15)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_11_2_c16_pass :
    ∀ e ∈ certRowsW_20_11_2_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_11_2_c16 (by decide +kernel)
  rwa [show (((11 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = ((11 : ℚ) / 2) by norm_num] at h

def certRowsW_20_6_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1179), (20, 8, 1, 1179), (20, 8, 2, 1179), (20, 8, 3, 1179), (20, 8, 4, 1179),
   (20, 8, 5, 1179), (20, 8, 6, 1179)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c0_pass :
    ∀ e ∈ certRowsW_20_6_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c0 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1101), (20, 9, 1, 1101), (20, 9, 2, 1101), (20, 9, 3, 1101), (20, 9, 4, 1101),
   (20, 9, 5, 1101), (20, 9, 6, 1101), (20, 9, 7, 1101), (20, 9, 8, 923)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c1_pass :
    ∀ e ∈ certRowsW_20_6_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c1 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 1010), (20, 10, 1, 1010), (20, 10, 2, 1010), (20, 10, 3, 1010), (20, 10, 4, 1010),
   (20, 10, 5, 1010), (20, 10, 6, 1010), (20, 10, 7, 1010), (20, 10, 8, 1010), (20, 10, 9, 845)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c2_pass :
    ∀ e ∈ certRowsW_20_6_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c2 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 908), (20, 11, 1, 908), (20, 11, 2, 908), (20, 11, 3, 908), (20, 11, 4, 908),
   (20, 11, 5, 908), (20, 11, 6, 908), (20, 11, 7, 908), (20, 11, 8, 908), (20, 11, 9, 908),
   (20, 11, 10, 754)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c3_pass :
    ∀ e ∈ certRowsW_20_6_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c3 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 797), (20, 12, 1, 797), (20, 12, 2, 797), (20, 12, 3, 797), (20, 12, 4, 797),
   (20, 12, 5, 797), (20, 12, 6, 797), (20, 12, 7, 797), (20, 12, 8, 797), (20, 12, 9, 797),
   (20, 12, 10, 797), (20, 12, 11, 652)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c4_pass :
    ∀ e ∈ certRowsW_20_6_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c4 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 679), (20, 13, 1, 679), (20, 13, 2, 679), (20, 13, 3, 679), (20, 13, 4, 679),
   (20, 13, 5, 679), (20, 13, 6, 679), (20, 13, 7, 679), (20, 13, 8, 679), (20, 13, 9, 679),
   (20, 13, 10, 679), (20, 13, 11, 679)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c5_pass :
    ∀ e ∈ certRowsW_20_6_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c5 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 541)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c6_pass :
    ∀ e ∈ certRowsW_20_6_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c6 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 557), (20, 14, 1, 557), (20, 14, 2, 557), (20, 14, 3, 557), (20, 14, 4, 557),
   (20, 14, 5, 557), (20, 14, 6, 557), (20, 14, 7, 557), (20, 14, 8, 557), (20, 14, 9, 557),
   (20, 14, 10, 557), (20, 14, 11, 557)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c7_pass :
    ∀ e ∈ certRowsW_20_6_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c7 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 557), (20, 14, 13, 423)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c8_pass :
    ∀ e ∈ certRowsW_20_6_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c8 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 432), (20, 15, 1, 432), (20, 15, 2, 432), (20, 15, 3, 432), (20, 15, 4, 432),
   (20, 15, 5, 432), (20, 15, 6, 432), (20, 15, 7, 432), (20, 15, 8, 432), (20, 15, 9, 432),
   (20, 15, 10, 432), (20, 15, 11, 432)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c9_pass :
    ∀ e ∈ certRowsW_20_6_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c9 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 432), (20, 15, 13, 432), (20, 15, 14, 301)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c10_pass :
    ∀ e ∈ certRowsW_20_6_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c10 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 310), (20, 16, 1, 310), (20, 16, 2, 310), (20, 16, 3, 310), (20, 16, 4, 310),
   (20, 16, 5, 310), (20, 16, 6, 310), (20, 16, 7, 310), (20, 16, 8, 310), (20, 16, 9, 310),
   (20, 16, 10, 310), (20, 16, 11, 310)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c11_pass :
    ∀ e ∈ certRowsW_20_6_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c11 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 310), (20, 16, 13, 310), (20, 16, 14, 310), (20, 16, 15, 176)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c12_pass :
    ∀ e ∈ certRowsW_20_6_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c12 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 193), (20, 17, 1, 193), (20, 17, 2, 193), (20, 17, 3, 193), (20, 17, 4, 193),
   (20, 17, 5, 193), (20, 17, 6, 193), (20, 17, 7, 193), (20, 17, 8, 193), (20, 17, 9, 193),
   (20, 17, 10, 193), (20, 17, 11, 193)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c13_pass :
    ∀ e ∈ certRowsW_20_6_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c13 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 193), (20, 17, 13, 193), (20, 17, 14, 193), (20, 17, 15, 146), (20, 17, 16, 54)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c14_pass :
    ∀ e ∈ certRowsW_20_6_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c14 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 69), (20, 18, 6, 67),
   (20, 18, 7, 65), (20, 18, 8, 63), (20, 18, 9, 60), (20, 18, 10, 56), (20, 18, 11, 52),
   (20, 18, 12, 46), (20, 18, 13, 39)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c15_pass :
    ∀ e ∈ certRowsW_20_6_1_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c15 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_6_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 14, 28), (20, 18, 15, 12)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_6_1_c16_pass :
    ∀ e ∈ certRowsW_20_6_1_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_6_1_c16 (by decide +kernel)
  rwa [show (((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((6 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 996), (20, 10, 1, 996), (20, 10, 2, 996), (20, 10, 3, 996), (20, 10, 4, 996),
   (20, 10, 5, 996), (20, 10, 6, 996), (20, 10, 7, 996), (20, 10, 8, 996)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c0_pass :
    ∀ e ∈ certRowsW_20_7_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c0 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 895), (20, 11, 1, 895), (20, 11, 2, 895), (20, 11, 3, 895), (20, 11, 4, 895),
   (20, 11, 5, 895), (20, 11, 6, 895), (20, 11, 7, 895), (20, 11, 8, 895), (20, 11, 9, 895),
   (20, 11, 10, 740)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c1_pass :
    ∀ e ∈ certRowsW_20_7_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c1 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 785), (20, 12, 1, 785), (20, 12, 2, 785), (20, 12, 3, 785), (20, 12, 4, 785),
   (20, 12, 5, 785), (20, 12, 6, 785), (20, 12, 7, 785), (20, 12, 8, 785), (20, 12, 9, 785),
   (20, 12, 10, 785), (20, 12, 11, 639)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c2_pass :
    ∀ e ∈ certRowsW_20_7_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c2 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 668), (20, 13, 1, 668), (20, 13, 2, 668), (20, 13, 3, 668), (20, 13, 4, 668),
   (20, 13, 5, 668), (20, 13, 6, 668), (20, 13, 7, 668), (20, 13, 8, 668), (20, 13, 9, 668),
   (20, 13, 10, 668), (20, 13, 11, 668)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c3_pass :
    ∀ e ∈ certRowsW_20_7_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c3 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 529)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c4_pass :
    ∀ e ∈ certRowsW_20_7_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c4 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 547), (20, 14, 1, 547), (20, 14, 2, 547), (20, 14, 3, 547), (20, 14, 4, 547),
   (20, 14, 5, 547), (20, 14, 6, 547), (20, 14, 7, 547), (20, 14, 8, 547), (20, 14, 9, 547),
   (20, 14, 10, 547), (20, 14, 11, 547)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c5_pass :
    ∀ e ∈ certRowsW_20_7_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c5 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 547), (20, 14, 13, 412)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c6_pass :
    ∀ e ∈ certRowsW_20_7_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c6 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 425), (20, 15, 1, 425), (20, 15, 2, 425), (20, 15, 3, 425), (20, 15, 4, 425),
   (20, 15, 5, 425), (20, 15, 6, 425), (20, 15, 7, 425), (20, 15, 8, 425), (20, 15, 9, 425),
   (20, 15, 10, 425), (20, 15, 11, 425)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c7_pass :
    ∀ e ∈ certRowsW_20_7_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c7 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 425), (20, 15, 13, 425), (20, 15, 14, 291)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c8_pass :
    ∀ e ∈ certRowsW_20_7_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c8 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 303), (20, 16, 1, 303), (20, 16, 2, 303), (20, 16, 3, 303), (20, 16, 4, 303),
   (20, 16, 5, 303), (20, 16, 6, 303), (20, 16, 7, 303), (20, 16, 8, 303), (20, 16, 9, 303),
   (20, 16, 10, 303), (20, 16, 11, 303)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c9_pass :
    ∀ e ∈ certRowsW_20_7_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c9 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 303), (20, 16, 13, 303), (20, 16, 14, 303), (20, 16, 15, 169)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c10_pass :
    ∀ e ∈ certRowsW_20_7_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c10 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 189), (20, 17, 1, 189), (20, 17, 2, 189), (20, 17, 3, 189), (20, 17, 4, 189),
   (20, 17, 5, 189), (20, 17, 6, 189), (20, 17, 7, 189), (20, 17, 8, 189), (20, 17, 9, 189),
   (20, 17, 10, 189), (20, 17, 11, 189)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c11_pass :
    ∀ e ∈ certRowsW_20_7_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c11 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 189), (20, 17, 13, 189), (20, 17, 14, 189), (20, 17, 15, 141), (20, 17, 16, 47)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c12_pass :
    ∀ e ∈ certRowsW_20_7_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c12 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 1, 71), (20, 18, 2, 70), (20, 18, 3, 69), (20, 18, 4, 68), (20, 18, 5, 66),
   (20, 18, 6, 64), (20, 18, 7, 62), (20, 18, 8, 60), (20, 18, 9, 57), (20, 18, 10, 53),
   (20, 18, 11, 49), (20, 18, 12, 43)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c13_pass :
    ∀ e ∈ certRowsW_20_7_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c13 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_7_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 13, 35), (20, 18, 14, 24), (20, 18, 15, 9)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_7_1_c14_pass :
    ∀ e ∈ certRowsW_20_7_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_7_1_c14 (by decide +kernel)
  rwa [show (((7 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((7 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c0_pass :
    ∀ e ∈ certRowsW_20_10_1_c0, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c0 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 1209), (20, 2, 1, 777)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c1_pass :
    ∀ e ∈ certRowsW_20_10_1_c1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c1 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 3, 0, 1296), (20, 3, 1, 1296), (20, 3, 2, 953)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c2_pass :
    ∀ e ∈ certRowsW_20_10_1_c2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c2 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 4, 0, 1331), (20, 4, 1, 1331), (20, 4, 2, 1331), (20, 4, 3, 1040)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c3_pass :
    ∀ e ∈ certRowsW_20_10_1_c3, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c3 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 5, 0, 1330), (20, 5, 1, 1330), (20, 5, 2, 1330), (20, 5, 3, 1330), (20, 5, 4, 1075)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c4_pass :
    ∀ e ∈ certRowsW_20_10_1_c4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c4 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 6, 0, 1300), (20, 6, 1, 1300), (20, 6, 2, 1300), (20, 6, 3, 1300), (20, 6, 4, 1300),
   (20, 6, 5, 1074)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c5_pass :
    ∀ e ∈ certRowsW_20_10_1_c5, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c5 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 7, 0, 1248), (20, 7, 1, 1248), (20, 7, 2, 1248), (20, 7, 3, 1248), (20, 7, 4, 1248),
   (20, 7, 5, 1248), (20, 7, 6, 1044)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c6_pass :
    ∀ e ∈ certRowsW_20_10_1_c6, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c6 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 8, 0, 1177), (20, 8, 1, 1177), (20, 8, 2, 1177), (20, 8, 3, 1177), (20, 8, 4, 1177),
   (20, 8, 5, 1177), (20, 8, 6, 1177), (20, 8, 7, 992)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c7_pass :
    ∀ e ∈ certRowsW_20_10_1_c7, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c7 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 9, 0, 1092), (20, 9, 1, 1092), (20, 9, 2, 1092), (20, 9, 3, 1092), (20, 9, 4, 1092),
   (20, 9, 5, 1092), (20, 9, 6, 1092), (20, 9, 7, 1092), (20, 9, 8, 921)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c8_pass :
    ∀ e ∈ certRowsW_20_10_1_c8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c8 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 10, 0, 995), (20, 10, 1, 995), (20, 10, 2, 995), (20, 10, 3, 995), (20, 10, 4, 995),
   (20, 10, 5, 995), (20, 10, 6, 995), (20, 10, 7, 995), (20, 10, 8, 995), (20, 10, 9, 836)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c9_pass :
    ∀ e ∈ certRowsW_20_10_1_c9, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c9 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 11, 0, 888), (20, 11, 1, 888), (20, 11, 2, 888), (20, 11, 3, 888), (20, 11, 4, 888),
   (20, 11, 5, 888), (20, 11, 6, 888), (20, 11, 7, 888), (20, 11, 8, 888), (20, 11, 9, 888),
   (20, 11, 10, 739)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c10_pass :
    ∀ e ∈ certRowsW_20_10_1_c10, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c10 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 12, 0, 775), (20, 12, 1, 775), (20, 12, 2, 775), (20, 12, 3, 775), (20, 12, 4, 775),
   (20, 12, 5, 775), (20, 12, 6, 775), (20, 12, 7, 775), (20, 12, 8, 775), (20, 12, 9, 775),
   (20, 12, 10, 775), (20, 12, 11, 632)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c11_pass :
    ∀ e ∈ certRowsW_20_10_1_c11, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c11 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 0, 656), (20, 13, 1, 656), (20, 13, 2, 656), (20, 13, 3, 656), (20, 13, 4, 656),
   (20, 13, 5, 656), (20, 13, 6, 656), (20, 13, 7, 656), (20, 13, 8, 656), (20, 13, 9, 656),
   (20, 13, 10, 656), (20, 13, 11, 656)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c12_pass :
    ∀ e ∈ certRowsW_20_10_1_c12, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c12 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 13, 12, 519)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c13_pass :
    ∀ e ∈ certRowsW_20_10_1_c13, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c13 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 0, 535), (20, 14, 1, 535), (20, 14, 2, 535), (20, 14, 3, 535), (20, 14, 4, 535),
   (20, 14, 5, 535), (20, 14, 6, 535), (20, 14, 7, 535), (20, 14, 8, 535), (20, 14, 9, 535),
   (20, 14, 10, 535), (20, 14, 11, 535)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c14_pass :
    ∀ e ∈ certRowsW_20_10_1_c14, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c14 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 14, 12, 535), (20, 14, 13, 400)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c15_pass :
    ∀ e ∈ certRowsW_20_10_1_c15, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c15 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 0, 412), (20, 15, 1, 412), (20, 15, 2, 412), (20, 15, 3, 412), (20, 15, 4, 412),
   (20, 15, 5, 412), (20, 15, 6, 412), (20, 15, 7, 412), (20, 15, 8, 412), (20, 15, 9, 412),
   (20, 15, 10, 412), (20, 15, 11, 412)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c16_pass :
    ∀ e ∈ certRowsW_20_10_1_c16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c16 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 15, 12, 412), (20, 15, 13, 412), (20, 15, 14, 279)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c17_pass :
    ∀ e ∈ certRowsW_20_10_1_c17, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c17 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 293), (20, 16, 1, 293), (20, 16, 2, 293), (20, 16, 3, 293), (20, 16, 4, 293),
   (20, 16, 5, 293), (20, 16, 6, 293), (20, 16, 7, 293), (20, 16, 8, 293), (20, 16, 9, 293),
   (20, 16, 10, 293), (20, 16, 11, 293)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c18_pass :
    ∀ e ∈ certRowsW_20_10_1_c18, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c18 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 12, 293), (20, 16, 13, 293), (20, 16, 14, 293), (20, 16, 15, 156)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c19_pass :
    ∀ e ∈ certRowsW_20_10_1_c19, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c19 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 181), (20, 17, 1, 181), (20, 17, 2, 181), (20, 17, 3, 181), (20, 17, 4, 181),
   (20, 17, 5, 181), (20, 17, 6, 181), (20, 17, 7, 181), (20, 17, 8, 181), (20, 17, 9, 181),
   (20, 17, 10, 181), (20, 17, 11, 181)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c20_pass :
    ∀ e ∈ certRowsW_20_10_1_c20, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c20 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c21 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 12, 181), (20, 17, 13, 181), (20, 17, 14, 181), (20, 17, 15, 132), (20, 17, 16, 37)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c21_pass :
    ∀ e ∈ certRowsW_20_10_1_c21, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c21 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c22 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 0, 68), (20, 18, 1, 67), (20, 18, 2, 66), (20, 18, 3, 65), (20, 18, 4, 64),
   (20, 18, 5, 62), (20, 18, 6, 60), (20, 18, 7, 58), (20, 18, 8, 55), (20, 18, 9, 52),
   (20, 18, 10, 48), (20, 18, 11, 44)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c22_pass :
    ∀ e ∈ certRowsW_20_10_1_c22, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c22 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certRowsW_20_10_1_c23 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 12, 38), (20, 18, 13, 30), (20, 18, 14, 19), (20, 18, 15, 3)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
theorem certRowsW_20_10_1_c23_pass :
    ∀ e ∈ certRowsW_20_10_1_c23, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  have h := rppPassTableFastWQD_sound 256 2 2048 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) certRowsW_20_10_1_c23 (by decide +kernel)
  rwa [show (((10 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = ((10 : ℚ)) by norm_num] at h

def certTableW_20_g0 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((39 : ℚ) / 16, certRowsW_20_39_16_c0),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c1),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c2),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c3),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c4),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c5),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c6),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c7),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c8),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c9),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c10),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c11),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c12),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c13),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c14),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c15),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c16),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c17),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c18),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c19),
  ((39 : ℚ) / 16, certRowsW_20_39_16_c20),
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
  ((45 : ℚ) / 16, certRowsW_20_45_16_c10)
]

theorem certTableW_20_g0_pass :
    ∀ p ∈ certTableW_20_g0, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_39_16_c0_pass e he
  · exact certRowsW_20_39_16_c1_pass e he
  · exact certRowsW_20_39_16_c2_pass e he
  · exact certRowsW_20_39_16_c3_pass e he
  · exact certRowsW_20_39_16_c4_pass e he
  · exact certRowsW_20_39_16_c5_pass e he
  · exact certRowsW_20_39_16_c6_pass e he
  · exact certRowsW_20_39_16_c7_pass e he
  · exact certRowsW_20_39_16_c8_pass e he
  · exact certRowsW_20_39_16_c9_pass e he
  · exact certRowsW_20_39_16_c10_pass e he
  · exact certRowsW_20_39_16_c11_pass e he
  · exact certRowsW_20_39_16_c12_pass e he
  · exact certRowsW_20_39_16_c13_pass e he
  · exact certRowsW_20_39_16_c14_pass e he
  · exact certRowsW_20_39_16_c15_pass e he
  · exact certRowsW_20_39_16_c16_pass e he
  · exact certRowsW_20_39_16_c17_pass e he
  · exact certRowsW_20_39_16_c18_pass e he
  · exact certRowsW_20_39_16_c19_pass e he
  · exact certRowsW_20_39_16_c20_pass e he
  · exact certRowsW_20_45_16_c0_pass e he
  · exact certRowsW_20_45_16_c1_pass e he
  · exact certRowsW_20_45_16_c2_pass e he
  · exact certRowsW_20_45_16_c3_pass e he
  · exact certRowsW_20_45_16_c4_pass e he
  · exact certRowsW_20_45_16_c5_pass e he
  · exact certRowsW_20_45_16_c6_pass e he
  · exact certRowsW_20_45_16_c7_pass e he
  · exact certRowsW_20_45_16_c8_pass e he
  · exact certRowsW_20_45_16_c9_pass e he
  · exact certRowsW_20_45_16_c10_pass e he

def certTableW_20_g1 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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
  ((49 : ℚ) / 16, certRowsW_20_49_16_c20),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c0),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c1)
]

theorem certTableW_20_g1_pass :
    ∀ p ∈ certTableW_20_g1, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_45_16_c11_pass e he
  · exact certRowsW_20_45_16_c12_pass e he
  · exact certRowsW_20_45_16_c13_pass e he
  · exact certRowsW_20_45_16_c14_pass e he
  · exact certRowsW_20_45_16_c15_pass e he
  · exact certRowsW_20_45_16_c16_pass e he
  · exact certRowsW_20_45_16_c17_pass e he
  · exact certRowsW_20_45_16_c18_pass e he
  · exact certRowsW_20_45_16_c19_pass e he
  · exact certRowsW_20_49_16_c0_pass e he
  · exact certRowsW_20_49_16_c1_pass e he
  · exact certRowsW_20_49_16_c2_pass e he
  · exact certRowsW_20_49_16_c3_pass e he
  · exact certRowsW_20_49_16_c4_pass e he
  · exact certRowsW_20_49_16_c5_pass e he
  · exact certRowsW_20_49_16_c6_pass e he
  · exact certRowsW_20_49_16_c7_pass e he
  · exact certRowsW_20_49_16_c8_pass e he
  · exact certRowsW_20_49_16_c9_pass e he
  · exact certRowsW_20_49_16_c10_pass e he
  · exact certRowsW_20_49_16_c11_pass e he
  · exact certRowsW_20_49_16_c12_pass e he
  · exact certRowsW_20_49_16_c13_pass e he
  · exact certRowsW_20_49_16_c14_pass e he
  · exact certRowsW_20_49_16_c15_pass e he
  · exact certRowsW_20_49_16_c16_pass e he
  · exact certRowsW_20_49_16_c17_pass e he
  · exact certRowsW_20_49_16_c18_pass e he
  · exact certRowsW_20_49_16_c19_pass e he
  · exact certRowsW_20_49_16_c20_pass e he
  · exact certRowsW_20_51_16_c0_pass e he
  · exact certRowsW_20_51_16_c1_pass e he

def certTableW_20_g2 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((51 : ℚ) / 16, certRowsW_20_51_16_c2),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c3),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c4),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c5),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c6),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c7),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c8),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c9),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c10),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c11),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c12),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c13),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c14),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c15),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c16),
  ((51 : ℚ) / 16, certRowsW_20_51_16_c17),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c0),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c1),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c2),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c3),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c4),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c5),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c6),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c7),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c8),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c9),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c10),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c11),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c12),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c13),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c14),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c15)
]

theorem certTableW_20_g2_pass :
    ∀ p ∈ certTableW_20_g2, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_51_16_c2_pass e he
  · exact certRowsW_20_51_16_c3_pass e he
  · exact certRowsW_20_51_16_c4_pass e he
  · exact certRowsW_20_51_16_c5_pass e he
  · exact certRowsW_20_51_16_c6_pass e he
  · exact certRowsW_20_51_16_c7_pass e he
  · exact certRowsW_20_51_16_c8_pass e he
  · exact certRowsW_20_51_16_c9_pass e he
  · exact certRowsW_20_51_16_c10_pass e he
  · exact certRowsW_20_51_16_c11_pass e he
  · exact certRowsW_20_51_16_c12_pass e he
  · exact certRowsW_20_51_16_c13_pass e he
  · exact certRowsW_20_51_16_c14_pass e he
  · exact certRowsW_20_51_16_c15_pass e he
  · exact certRowsW_20_51_16_c16_pass e he
  · exact certRowsW_20_51_16_c17_pass e he
  · exact certRowsW_20_13_4_c0_pass e he
  · exact certRowsW_20_13_4_c1_pass e he
  · exact certRowsW_20_13_4_c2_pass e he
  · exact certRowsW_20_13_4_c3_pass e he
  · exact certRowsW_20_13_4_c4_pass e he
  · exact certRowsW_20_13_4_c5_pass e he
  · exact certRowsW_20_13_4_c6_pass e he
  · exact certRowsW_20_13_4_c7_pass e he
  · exact certRowsW_20_13_4_c8_pass e he
  · exact certRowsW_20_13_4_c9_pass e he
  · exact certRowsW_20_13_4_c10_pass e he
  · exact certRowsW_20_13_4_c11_pass e he
  · exact certRowsW_20_13_4_c12_pass e he
  · exact certRowsW_20_13_4_c13_pass e he
  · exact certRowsW_20_13_4_c14_pass e he
  · exact certRowsW_20_13_4_c15_pass e he

def certTableW_20_g3 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((13 : ℚ) / 4, certRowsW_20_13_4_c16),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c17),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c18),
  ((13 : ℚ) / 4, certRowsW_20_13_4_c19),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c0),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c1),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c2),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c3),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c4),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c5),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c6),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c7),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c8),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c9),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c10),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c11),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c12),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c13),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c14),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c15),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c16),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c17),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c18),
  ((53 : ℚ) / 16, certRowsW_20_53_16_c19),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c0),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c1),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c2),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c3),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c4),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c5),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c6),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c7)
]

theorem certTableW_20_g3_pass :
    ∀ p ∈ certTableW_20_g3, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_13_4_c16_pass e he
  · exact certRowsW_20_13_4_c17_pass e he
  · exact certRowsW_20_13_4_c18_pass e he
  · exact certRowsW_20_13_4_c19_pass e he
  · exact certRowsW_20_53_16_c0_pass e he
  · exact certRowsW_20_53_16_c1_pass e he
  · exact certRowsW_20_53_16_c2_pass e he
  · exact certRowsW_20_53_16_c3_pass e he
  · exact certRowsW_20_53_16_c4_pass e he
  · exact certRowsW_20_53_16_c5_pass e he
  · exact certRowsW_20_53_16_c6_pass e he
  · exact certRowsW_20_53_16_c7_pass e he
  · exact certRowsW_20_53_16_c8_pass e he
  · exact certRowsW_20_53_16_c9_pass e he
  · exact certRowsW_20_53_16_c10_pass e he
  · exact certRowsW_20_53_16_c11_pass e he
  · exact certRowsW_20_53_16_c12_pass e he
  · exact certRowsW_20_53_16_c13_pass e he
  · exact certRowsW_20_53_16_c14_pass e he
  · exact certRowsW_20_53_16_c15_pass e he
  · exact certRowsW_20_53_16_c16_pass e he
  · exact certRowsW_20_53_16_c17_pass e he
  · exact certRowsW_20_53_16_c18_pass e he
  · exact certRowsW_20_53_16_c19_pass e he
  · exact certRowsW_20_27_8_c0_pass e he
  · exact certRowsW_20_27_8_c1_pass e he
  · exact certRowsW_20_27_8_c2_pass e he
  · exact certRowsW_20_27_8_c3_pass e he
  · exact certRowsW_20_27_8_c4_pass e he
  · exact certRowsW_20_27_8_c5_pass e he
  · exact certRowsW_20_27_8_c6_pass e he
  · exact certRowsW_20_27_8_c7_pass e he

def certTableW_20_g4 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((27 : ℚ) / 8, certRowsW_20_27_8_c8),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c9),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c10),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c11),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c12),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c13),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c14),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c15),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c16),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c17),
  ((27 : ℚ) / 8, certRowsW_20_27_8_c18),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c0),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c1),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c2),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c3),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c4),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c5),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c6),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c7),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c8),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c9),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c10),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c11),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c12),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c13),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c14),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c15),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c16),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c17),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c18),
  ((55 : ℚ) / 16, certRowsW_20_55_16_c19),
  ((7 : ℚ) / 2, certRowsW_20_7_2_c0)
]

theorem certTableW_20_g4_pass :
    ∀ p ∈ certTableW_20_g4, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_27_8_c8_pass e he
  · exact certRowsW_20_27_8_c9_pass e he
  · exact certRowsW_20_27_8_c10_pass e he
  · exact certRowsW_20_27_8_c11_pass e he
  · exact certRowsW_20_27_8_c12_pass e he
  · exact certRowsW_20_27_8_c13_pass e he
  · exact certRowsW_20_27_8_c14_pass e he
  · exact certRowsW_20_27_8_c15_pass e he
  · exact certRowsW_20_27_8_c16_pass e he
  · exact certRowsW_20_27_8_c17_pass e he
  · exact certRowsW_20_27_8_c18_pass e he
  · exact certRowsW_20_55_16_c0_pass e he
  · exact certRowsW_20_55_16_c1_pass e he
  · exact certRowsW_20_55_16_c2_pass e he
  · exact certRowsW_20_55_16_c3_pass e he
  · exact certRowsW_20_55_16_c4_pass e he
  · exact certRowsW_20_55_16_c5_pass e he
  · exact certRowsW_20_55_16_c6_pass e he
  · exact certRowsW_20_55_16_c7_pass e he
  · exact certRowsW_20_55_16_c8_pass e he
  · exact certRowsW_20_55_16_c9_pass e he
  · exact certRowsW_20_55_16_c10_pass e he
  · exact certRowsW_20_55_16_c11_pass e he
  · exact certRowsW_20_55_16_c12_pass e he
  · exact certRowsW_20_55_16_c13_pass e he
  · exact certRowsW_20_55_16_c14_pass e he
  · exact certRowsW_20_55_16_c15_pass e he
  · exact certRowsW_20_55_16_c16_pass e he
  · exact certRowsW_20_55_16_c17_pass e he
  · exact certRowsW_20_55_16_c18_pass e he
  · exact certRowsW_20_55_16_c19_pass e he
  · exact certRowsW_20_7_2_c0_pass e he

def certTableW_20_g5 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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
  ((29 : ℚ) / 8, certRowsW_20_29_8_c0),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c1),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c2),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c3),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c4),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c5),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c6),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c7),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c8),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c9),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c10),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c11),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c12),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c13)
]

theorem certTableW_20_g5_pass :
    ∀ p ∈ certTableW_20_g5, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_7_2_c1_pass e he
  · exact certRowsW_20_7_2_c2_pass e he
  · exact certRowsW_20_7_2_c3_pass e he
  · exact certRowsW_20_7_2_c4_pass e he
  · exact certRowsW_20_7_2_c5_pass e he
  · exact certRowsW_20_7_2_c6_pass e he
  · exact certRowsW_20_7_2_c7_pass e he
  · exact certRowsW_20_7_2_c8_pass e he
  · exact certRowsW_20_7_2_c9_pass e he
  · exact certRowsW_20_7_2_c10_pass e he
  · exact certRowsW_20_7_2_c11_pass e he
  · exact certRowsW_20_7_2_c12_pass e he
  · exact certRowsW_20_7_2_c13_pass e he
  · exact certRowsW_20_7_2_c14_pass e he
  · exact certRowsW_20_7_2_c15_pass e he
  · exact certRowsW_20_7_2_c16_pass e he
  · exact certRowsW_20_7_2_c17_pass e he
  · exact certRowsW_20_7_2_c18_pass e he
  · exact certRowsW_20_29_8_c0_pass e he
  · exact certRowsW_20_29_8_c1_pass e he
  · exact certRowsW_20_29_8_c2_pass e he
  · exact certRowsW_20_29_8_c3_pass e he
  · exact certRowsW_20_29_8_c4_pass e he
  · exact certRowsW_20_29_8_c5_pass e he
  · exact certRowsW_20_29_8_c6_pass e he
  · exact certRowsW_20_29_8_c7_pass e he
  · exact certRowsW_20_29_8_c8_pass e he
  · exact certRowsW_20_29_8_c9_pass e he
  · exact certRowsW_20_29_8_c10_pass e he
  · exact certRowsW_20_29_8_c11_pass e he
  · exact certRowsW_20_29_8_c12_pass e he
  · exact certRowsW_20_29_8_c13_pass e he

def certTableW_20_g6 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((29 : ℚ) / 8, certRowsW_20_29_8_c14),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c15),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c16),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c17),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c18),
  ((29 : ℚ) / 8, certRowsW_20_29_8_c19),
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
  ((31 : ℚ) / 8, certRowsW_20_31_8_c0),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c1),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c2),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c3),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c4),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c5),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c6),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c7)
]

theorem certTableW_20_g6_pass :
    ∀ p ∈ certTableW_20_g6, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_29_8_c14_pass e he
  · exact certRowsW_20_29_8_c15_pass e he
  · exact certRowsW_20_29_8_c16_pass e he
  · exact certRowsW_20_29_8_c17_pass e he
  · exact certRowsW_20_29_8_c18_pass e he
  · exact certRowsW_20_29_8_c19_pass e he
  · exact certRowsW_20_61_16_c0_pass e he
  · exact certRowsW_20_61_16_c1_pass e he
  · exact certRowsW_20_61_16_c2_pass e he
  · exact certRowsW_20_61_16_c3_pass e he
  · exact certRowsW_20_61_16_c4_pass e he
  · exact certRowsW_20_61_16_c5_pass e he
  · exact certRowsW_20_61_16_c6_pass e he
  · exact certRowsW_20_61_16_c7_pass e he
  · exact certRowsW_20_61_16_c8_pass e he
  · exact certRowsW_20_61_16_c9_pass e he
  · exact certRowsW_20_61_16_c10_pass e he
  · exact certRowsW_20_61_16_c11_pass e he
  · exact certRowsW_20_61_16_c12_pass e he
  · exact certRowsW_20_61_16_c13_pass e he
  · exact certRowsW_20_61_16_c14_pass e he
  · exact certRowsW_20_61_16_c15_pass e he
  · exact certRowsW_20_61_16_c16_pass e he
  · exact certRowsW_20_61_16_c17_pass e he
  · exact certRowsW_20_31_8_c0_pass e he
  · exact certRowsW_20_31_8_c1_pass e he
  · exact certRowsW_20_31_8_c2_pass e he
  · exact certRowsW_20_31_8_c3_pass e he
  · exact certRowsW_20_31_8_c4_pass e he
  · exact certRowsW_20_31_8_c5_pass e he
  · exact certRowsW_20_31_8_c6_pass e he
  · exact certRowsW_20_31_8_c7_pass e he

def certTableW_20_g7 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((31 : ℚ) / 8, certRowsW_20_31_8_c8),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c9),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c10),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c11),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c12),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c13),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c14),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c15),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c16),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c17),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c18),
  ((31 : ℚ) / 8, certRowsW_20_31_8_c19),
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
  ((4 : ℚ), certRowsW_20_4_1_c18),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c0)
]

theorem certTableW_20_g7_pass :
    ∀ p ∈ certTableW_20_g7, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_31_8_c8_pass e he
  · exact certRowsW_20_31_8_c9_pass e he
  · exact certRowsW_20_31_8_c10_pass e he
  · exact certRowsW_20_31_8_c11_pass e he
  · exact certRowsW_20_31_8_c12_pass e he
  · exact certRowsW_20_31_8_c13_pass e he
  · exact certRowsW_20_31_8_c14_pass e he
  · exact certRowsW_20_31_8_c15_pass e he
  · exact certRowsW_20_31_8_c16_pass e he
  · exact certRowsW_20_31_8_c17_pass e he
  · exact certRowsW_20_31_8_c18_pass e he
  · exact certRowsW_20_31_8_c19_pass e he
  · exact certRowsW_20_4_1_c0_pass e he
  · exact certRowsW_20_4_1_c1_pass e he
  · exact certRowsW_20_4_1_c2_pass e he
  · exact certRowsW_20_4_1_c3_pass e he
  · exact certRowsW_20_4_1_c4_pass e he
  · exact certRowsW_20_4_1_c5_pass e he
  · exact certRowsW_20_4_1_c6_pass e he
  · exact certRowsW_20_4_1_c7_pass e he
  · exact certRowsW_20_4_1_c8_pass e he
  · exact certRowsW_20_4_1_c9_pass e he
  · exact certRowsW_20_4_1_c10_pass e he
  · exact certRowsW_20_4_1_c11_pass e he
  · exact certRowsW_20_4_1_c12_pass e he
  · exact certRowsW_20_4_1_c13_pass e he
  · exact certRowsW_20_4_1_c14_pass e he
  · exact certRowsW_20_4_1_c15_pass e he
  · exact certRowsW_20_4_1_c16_pass e he
  · exact certRowsW_20_4_1_c17_pass e he
  · exact certRowsW_20_4_1_c18_pass e he
  · exact certRowsW_20_67_16_c0_pass e he

def certTableW_20_g8 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((67 : ℚ) / 16, certRowsW_20_67_16_c1),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c2),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c3),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c4),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c5),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c6),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c7),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c8),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c9),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c10),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c11),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c12),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c13),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c14),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c15),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c16),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c17),
  ((67 : ℚ) / 16, certRowsW_20_67_16_c18),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c0),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c1),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c2),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c3),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c4),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c5),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c6),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c7),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c8),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c9),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c10),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c11),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c12),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c13)
]

theorem certTableW_20_g8_pass :
    ∀ p ∈ certTableW_20_g8, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_67_16_c1_pass e he
  · exact certRowsW_20_67_16_c2_pass e he
  · exact certRowsW_20_67_16_c3_pass e he
  · exact certRowsW_20_67_16_c4_pass e he
  · exact certRowsW_20_67_16_c5_pass e he
  · exact certRowsW_20_67_16_c6_pass e he
  · exact certRowsW_20_67_16_c7_pass e he
  · exact certRowsW_20_67_16_c8_pass e he
  · exact certRowsW_20_67_16_c9_pass e he
  · exact certRowsW_20_67_16_c10_pass e he
  · exact certRowsW_20_67_16_c11_pass e he
  · exact certRowsW_20_67_16_c12_pass e he
  · exact certRowsW_20_67_16_c13_pass e he
  · exact certRowsW_20_67_16_c14_pass e he
  · exact certRowsW_20_67_16_c15_pass e he
  · exact certRowsW_20_67_16_c16_pass e he
  · exact certRowsW_20_67_16_c17_pass e he
  · exact certRowsW_20_67_16_c18_pass e he
  · exact certRowsW_20_79_16_c0_pass e he
  · exact certRowsW_20_79_16_c1_pass e he
  · exact certRowsW_20_79_16_c2_pass e he
  · exact certRowsW_20_79_16_c3_pass e he
  · exact certRowsW_20_79_16_c4_pass e he
  · exact certRowsW_20_79_16_c5_pass e he
  · exact certRowsW_20_79_16_c6_pass e he
  · exact certRowsW_20_79_16_c7_pass e he
  · exact certRowsW_20_79_16_c8_pass e he
  · exact certRowsW_20_79_16_c9_pass e he
  · exact certRowsW_20_79_16_c10_pass e he
  · exact certRowsW_20_79_16_c11_pass e he
  · exact certRowsW_20_79_16_c12_pass e he
  · exact certRowsW_20_79_16_c13_pass e he

def certTableW_20_g9 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((79 : ℚ) / 16, certRowsW_20_79_16_c14),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c15),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c16),
  ((79 : ℚ) / 16, certRowsW_20_79_16_c17),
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
  ((6 : ℚ), certRowsW_20_6_1_c10)
]

theorem certTableW_20_g9_pass :
    ∀ p ∈ certTableW_20_g9, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_79_16_c14_pass e he
  · exact certRowsW_20_79_16_c15_pass e he
  · exact certRowsW_20_79_16_c16_pass e he
  · exact certRowsW_20_79_16_c17_pass e he
  · exact certRowsW_20_11_2_c0_pass e he
  · exact certRowsW_20_11_2_c1_pass e he
  · exact certRowsW_20_11_2_c2_pass e he
  · exact certRowsW_20_11_2_c3_pass e he
  · exact certRowsW_20_11_2_c4_pass e he
  · exact certRowsW_20_11_2_c5_pass e he
  · exact certRowsW_20_11_2_c6_pass e he
  · exact certRowsW_20_11_2_c7_pass e he
  · exact certRowsW_20_11_2_c8_pass e he
  · exact certRowsW_20_11_2_c9_pass e he
  · exact certRowsW_20_11_2_c10_pass e he
  · exact certRowsW_20_11_2_c11_pass e he
  · exact certRowsW_20_11_2_c12_pass e he
  · exact certRowsW_20_11_2_c13_pass e he
  · exact certRowsW_20_11_2_c14_pass e he
  · exact certRowsW_20_11_2_c15_pass e he
  · exact certRowsW_20_11_2_c16_pass e he
  · exact certRowsW_20_6_1_c0_pass e he
  · exact certRowsW_20_6_1_c1_pass e he
  · exact certRowsW_20_6_1_c2_pass e he
  · exact certRowsW_20_6_1_c3_pass e he
  · exact certRowsW_20_6_1_c4_pass e he
  · exact certRowsW_20_6_1_c5_pass e he
  · exact certRowsW_20_6_1_c6_pass e he
  · exact certRowsW_20_6_1_c7_pass e he
  · exact certRowsW_20_6_1_c8_pass e he
  · exact certRowsW_20_6_1_c9_pass e he
  · exact certRowsW_20_6_1_c10_pass e he

def certTableW_20_g10 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  ((6 : ℚ), certRowsW_20_6_1_c11),
  ((6 : ℚ), certRowsW_20_6_1_c12),
  ((6 : ℚ), certRowsW_20_6_1_c13),
  ((6 : ℚ), certRowsW_20_6_1_c14),
  ((6 : ℚ), certRowsW_20_6_1_c15),
  ((6 : ℚ), certRowsW_20_6_1_c16),
  ((7 : ℚ), certRowsW_20_7_1_c0),
  ((7 : ℚ), certRowsW_20_7_1_c1),
  ((7 : ℚ), certRowsW_20_7_1_c2),
  ((7 : ℚ), certRowsW_20_7_1_c3),
  ((7 : ℚ), certRowsW_20_7_1_c4),
  ((7 : ℚ), certRowsW_20_7_1_c5),
  ((7 : ℚ), certRowsW_20_7_1_c6),
  ((7 : ℚ), certRowsW_20_7_1_c7),
  ((7 : ℚ), certRowsW_20_7_1_c8),
  ((7 : ℚ), certRowsW_20_7_1_c9),
  ((7 : ℚ), certRowsW_20_7_1_c10),
  ((7 : ℚ), certRowsW_20_7_1_c11),
  ((7 : ℚ), certRowsW_20_7_1_c12),
  ((7 : ℚ), certRowsW_20_7_1_c13),
  ((7 : ℚ), certRowsW_20_7_1_c14),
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
  ((10 : ℚ), certRowsW_20_10_1_c10)
]

theorem certTableW_20_g10_pass :
    ∀ p ∈ certTableW_20_g10, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_6_1_c11_pass e he
  · exact certRowsW_20_6_1_c12_pass e he
  · exact certRowsW_20_6_1_c13_pass e he
  · exact certRowsW_20_6_1_c14_pass e he
  · exact certRowsW_20_6_1_c15_pass e he
  · exact certRowsW_20_6_1_c16_pass e he
  · exact certRowsW_20_7_1_c0_pass e he
  · exact certRowsW_20_7_1_c1_pass e he
  · exact certRowsW_20_7_1_c2_pass e he
  · exact certRowsW_20_7_1_c3_pass e he
  · exact certRowsW_20_7_1_c4_pass e he
  · exact certRowsW_20_7_1_c5_pass e he
  · exact certRowsW_20_7_1_c6_pass e he
  · exact certRowsW_20_7_1_c7_pass e he
  · exact certRowsW_20_7_1_c8_pass e he
  · exact certRowsW_20_7_1_c9_pass e he
  · exact certRowsW_20_7_1_c10_pass e he
  · exact certRowsW_20_7_1_c11_pass e he
  · exact certRowsW_20_7_1_c12_pass e he
  · exact certRowsW_20_7_1_c13_pass e he
  · exact certRowsW_20_7_1_c14_pass e he
  · exact certRowsW_20_10_1_c0_pass e he
  · exact certRowsW_20_10_1_c1_pass e he
  · exact certRowsW_20_10_1_c2_pass e he
  · exact certRowsW_20_10_1_c3_pass e he
  · exact certRowsW_20_10_1_c4_pass e he
  · exact certRowsW_20_10_1_c5_pass e he
  · exact certRowsW_20_10_1_c6_pass e he
  · exact certRowsW_20_10_1_c7_pass e he
  · exact certRowsW_20_10_1_c8_pass e he
  · exact certRowsW_20_10_1_c9_pass e he
  · exact certRowsW_20_10_1_c10_pass e he

def certTableW_20_g11 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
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

theorem certTableW_20_g11_pass :
    ∀ p ∈ certTableW_20_g11, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  simp only [certTableW_20_g11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certRowsW_20_10_1_c11_pass e he
  · exact certRowsW_20_10_1_c12_pass e he
  · exact certRowsW_20_10_1_c13_pass e he
  · exact certRowsW_20_10_1_c14_pass e he
  · exact certRowsW_20_10_1_c15_pass e he
  · exact certRowsW_20_10_1_c16_pass e he
  · exact certRowsW_20_10_1_c17_pass e he
  · exact certRowsW_20_10_1_c18_pass e he
  · exact certRowsW_20_10_1_c19_pass e he
  · exact certRowsW_20_10_1_c20_pass e he
  · exact certRowsW_20_10_1_c21_pass e he
  · exact certRowsW_20_10_1_c22_pass e he
  · exact certRowsW_20_10_1_c23_pass e he

def certTableW_20 : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) :=
  certTableW_20_g0 ++ (certTableW_20_g1 ++ (certTableW_20_g2 ++ (certTableW_20_g3 ++ (certTableW_20_g4 ++ (certTableW_20_g5 ++ (certTableW_20_g6 ++ (certTableW_20_g7 ++ (certTableW_20_g8 ++ (certTableW_20_g9 ++ (certTableW_20_g10 ++ (certTableW_20_g11)))))))))))

theorem certTableW_20_pass :
    ∀ p ∈ certTableW_20, ∀ e ∈ p.2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 p.1 := by
  intro p hp e he
  unfold certTableW_20 at hp
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g0_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g1_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g2_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g3_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g4_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g5_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g6_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g7_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g8_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g9_pass p hp_g e he
  rcases List.mem_append.mp hp with hp_g | hp
  · exact certTableW_20_g10_pass p hp_g e he
  exact certTableW_20_g11_pass p hp e he

/-! ## Per-Slice Tables (`n = 20`) -/

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 39/16`, `M = 2048`. -/
def tableRppW_20_39_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1299), (20, 3, 1, 1299),
   (20, 3, 2, 953), (20, 4, 0, 1358), (20, 4, 1, 1358), (20, 4, 2, 1358), (20, 4, 3, 1043),
   (20, 5, 0, 1382), (20, 5, 1, 1382), (20, 5, 2, 1382), (20, 5, 3, 1382), (20, 5, 4, 1102),
   (20, 6, 0, 1372), (20, 6, 1, 1372), (20, 6, 2, 1372), (20, 6, 3, 1372), (20, 6, 4, 1372),
   (20, 6, 5, 1126), (20, 7, 0, 1334), (20, 7, 1, 1334), (20, 7, 2, 1334), (20, 7, 3, 1334),
   (20, 7, 4, 1334), (20, 7, 5, 1334), (20, 7, 6, 1116), (20, 8, 0, 1274), (20, 8, 1, 1274),
   (20, 8, 2, 1274), (20, 8, 3, 1274), (20, 8, 4, 1274), (20, 8, 5, 1274), (20, 8, 6, 1274),
   (20, 8, 7, 1078), (20, 9, 0, 1195), (20, 9, 1, 1195), (20, 9, 2, 1195), (20, 9, 3, 1195),
   (20, 9, 4, 1195), (20, 9, 5, 1195), (20, 9, 6, 1195), (20, 9, 7, 1195), (20, 9, 8, 1018),
   (20, 10, 0, 1100), (20, 10, 1, 1100), (20, 10, 2, 1100), (20, 10, 3, 1100), (20, 10, 4, 1100),
   (20, 10, 5, 1100), (20, 10, 6, 1100), (20, 10, 7, 1100), (20, 10, 8, 1100), (20, 10, 9, 939),
   (20, 11, 0, 993), (20, 11, 1, 993), (20, 11, 2, 993), (20, 11, 3, 993), (20, 11, 4, 993),
   (20, 11, 5, 993), (20, 11, 6, 993), (20, 11, 7, 993), (20, 11, 8, 993), (20, 11, 9, 993),
   (20, 11, 10, 844), (20, 12, 0, 877), (20, 12, 1, 877), (20, 12, 2, 877), (20, 12, 3, 877),
   (20, 12, 4, 877), (20, 12, 5, 877), (20, 12, 6, 877), (20, 12, 7, 877), (20, 12, 8, 877),
   (20, 12, 9, 877), (20, 12, 10, 877), (20, 12, 11, 737), (20, 13, 0, 752), (20, 13, 1, 752),
   (20, 13, 2, 752), (20, 13, 3, 752), (20, 13, 4, 752), (20, 13, 5, 752), (20, 13, 6, 752),
   (20, 13, 7, 752), (20, 13, 8, 752), (20, 13, 9, 752), (20, 13, 10, 752), (20, 13, 11, 752),
   (20, 13, 12, 621), (20, 14, 0, 622), (20, 14, 1, 622), (20, 14, 2, 622), (20, 14, 3, 622),
   (20, 14, 4, 622), (20, 14, 5, 622), (20, 14, 6, 622), (20, 14, 7, 622), (20, 14, 8, 622),
   (20, 14, 9, 622), (20, 14, 10, 622), (20, 14, 11, 622), (20, 14, 12, 622), (20, 14, 13, 496),
   (20, 15, 0, 489), (20, 15, 1, 489), (20, 15, 2, 489), (20, 15, 3, 489), (20, 15, 4, 489),
   (20, 15, 5, 489), (20, 15, 6, 489), (20, 15, 7, 489), (20, 15, 8, 489), (20, 15, 9, 489),
   (20, 15, 10, 489), (20, 15, 11, 489), (20, 15, 12, 489), (20, 15, 13, 489), (20, 15, 14, 366),
   (20, 16, 0, 357), (20, 16, 1, 357), (20, 16, 2, 357), (20, 16, 3, 357), (20, 16, 4, 357),
   (20, 16, 5, 357), (20, 16, 6, 357), (20, 16, 7, 357), (20, 16, 8, 357), (20, 16, 9, 357),
   (20, 16, 10, 357), (20, 16, 11, 357), (20, 16, 12, 357), (20, 16, 13, 357), (20, 16, 14, 357),
   (20, 16, 15, 233), (20, 17, 0, 230), (20, 17, 1, 230), (20, 17, 2, 230), (20, 17, 3, 230),
   (20, 17, 4, 230), (20, 17, 5, 230), (20, 17, 6, 230), (20, 17, 7, 230), (20, 17, 8, 230),
   (20, 17, 9, 230), (20, 17, 10, 230), (20, 17, 11, 230), (20, 17, 12, 230), (20, 17, 13, 230),
   (20, 17, 14, 230), (20, 17, 15, 186), (20, 17, 16, 101), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 71),
   (20, 18, 12, 71), (20, 18, 13, 67), (20, 18, 14, 57), (20, 18, 15, 43), (20, 18, 16, 19)]

theorem tableRppW_20_39_16_pass :
    ∀ e ∈ tableRppW_20_39_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((39 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 45/16`, `M = 2048`. -/
def tableRppW_20_45_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1297), (20, 3, 1, 1297),
   (20, 3, 2, 953), (20, 4, 0, 1344), (20, 4, 1, 1344), (20, 4, 2, 1344), (20, 4, 3, 1041),
   (20, 5, 0, 1368), (20, 5, 1, 1368), (20, 5, 2, 1368), (20, 5, 3, 1368), (20, 5, 4, 1088),
   (20, 6, 0, 1357), (20, 6, 1, 1357), (20, 6, 2, 1357), (20, 6, 3, 1357), (20, 6, 4, 1357),
   (20, 6, 5, 1112), (20, 7, 0, 1320), (20, 7, 1, 1320), (20, 7, 2, 1320), (20, 7, 3, 1320),
   (20, 7, 4, 1320), (20, 7, 5, 1320), (20, 7, 6, 1101), (20, 8, 0, 1259), (20, 8, 1, 1259),
   (20, 8, 2, 1259), (20, 8, 3, 1259), (20, 8, 4, 1259), (20, 8, 5, 1259), (20, 8, 6, 1259),
   (20, 8, 7, 1064), (20, 9, 0, 1180), (20, 9, 1, 1180), (20, 9, 2, 1180), (20, 9, 3, 1180),
   (20, 9, 4, 1180), (20, 9, 5, 1180), (20, 9, 6, 1180), (20, 9, 7, 1180), (20, 9, 8, 1003),
   (20, 10, 0, 1086), (20, 10, 1, 1086), (20, 10, 2, 1086), (20, 10, 3, 1086), (20, 10, 4, 1086),
   (20, 10, 5, 1086), (20, 10, 6, 1086), (20, 10, 7, 1086), (20, 10, 8, 1086), (20, 10, 9, 924),
   (20, 11, 0, 980), (20, 11, 1, 980), (20, 11, 2, 980), (20, 11, 3, 980), (20, 11, 4, 980),
   (20, 11, 5, 980), (20, 11, 6, 980), (20, 11, 7, 980), (20, 11, 8, 980), (20, 11, 9, 980),
   (20, 11, 10, 830), (20, 12, 0, 864), (20, 12, 1, 864), (20, 12, 2, 864), (20, 12, 3, 864),
   (20, 12, 4, 864), (20, 12, 5, 864), (20, 12, 6, 864), (20, 12, 7, 864), (20, 12, 8, 864),
   (20, 12, 9, 864), (20, 12, 10, 864), (20, 12, 11, 724), (20, 13, 0, 740), (20, 13, 1, 740),
   (20, 13, 2, 740), (20, 13, 3, 740), (20, 13, 4, 740), (20, 13, 5, 740), (20, 13, 6, 740),
   (20, 13, 7, 740), (20, 13, 8, 740), (20, 13, 9, 740), (20, 13, 10, 740), (20, 13, 11, 740),
   (20, 13, 12, 608), (20, 14, 0, 611), (20, 14, 1, 611), (20, 14, 2, 611), (20, 14, 3, 611),
   (20, 14, 4, 611), (20, 14, 5, 611), (20, 14, 6, 611), (20, 14, 7, 611), (20, 14, 8, 611),
   (20, 14, 9, 611), (20, 14, 10, 611), (20, 14, 11, 611), (20, 14, 12, 611), (20, 14, 13, 484),
   (20, 15, 0, 479), (20, 15, 1, 479), (20, 15, 2, 479), (20, 15, 3, 479), (20, 15, 4, 479),
   (20, 15, 5, 479), (20, 15, 6, 479), (20, 15, 7, 479), (20, 15, 8, 479), (20, 15, 9, 479),
   (20, 15, 10, 479), (20, 15, 11, 479), (20, 15, 12, 479), (20, 15, 13, 479), (20, 15, 14, 355),
   (20, 16, 0, 348), (20, 16, 1, 348), (20, 16, 2, 348), (20, 16, 3, 348), (20, 16, 4, 348),
   (20, 16, 5, 348), (20, 16, 6, 348), (20, 16, 7, 348), (20, 16, 8, 348), (20, 16, 9, 348),
   (20, 16, 10, 348), (20, 16, 11, 348), (20, 16, 12, 348), (20, 16, 13, 348), (20, 16, 14, 348),
   (20, 16, 15, 223), (20, 17, 0, 223), (20, 17, 1, 223), (20, 17, 2, 223), (20, 17, 3, 223),
   (20, 17, 4, 223), (20, 17, 5, 223), (20, 17, 6, 223), (20, 17, 7, 223), (20, 17, 8, 223),
   (20, 17, 9, 223), (20, 17, 10, 223), (20, 17, 11, 223), (20, 17, 12, 223), (20, 17, 13, 223),
   (20, 17, 14, 223), (20, 17, 15, 179), (20, 17, 16, 92), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 71),
   (20, 18, 12, 68), (20, 18, 13, 61), (20, 18, 14, 52), (20, 18, 15, 37), (20, 18, 16, 13)]

theorem tableRppW_20_45_16_pass :
    ∀ e ∈ tableRppW_20_45_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((45 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 49/16`, `M = 2048`. -/
def tableRppW_20_49_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1297), (20, 3, 1, 1297),
   (20, 3, 2, 953), (20, 4, 0, 1338), (20, 4, 1, 1338), (20, 4, 2, 1338), (20, 4, 3, 1041),
   (20, 5, 0, 1359), (20, 5, 1, 1359), (20, 5, 2, 1359), (20, 5, 3, 1359), (20, 5, 4, 1082),
   (20, 6, 0, 1348), (20, 6, 1, 1348), (20, 6, 2, 1348), (20, 6, 3, 1348), (20, 6, 4, 1348),
   (20, 6, 5, 1103), (20, 7, 0, 1310), (20, 7, 1, 1310), (20, 7, 2, 1310), (20, 7, 3, 1310),
   (20, 7, 4, 1310), (20, 7, 5, 1310), (20, 7, 6, 1092), (20, 8, 0, 1250), (20, 8, 1, 1250),
   (20, 8, 2, 1250), (20, 8, 3, 1250), (20, 8, 4, 1250), (20, 8, 5, 1250), (20, 8, 6, 1250),
   (20, 8, 7, 1054), (20, 9, 0, 1171), (20, 9, 1, 1171), (20, 9, 2, 1171), (20, 9, 3, 1171),
   (20, 9, 4, 1171), (20, 9, 5, 1171), (20, 9, 6, 1171), (20, 9, 7, 1171), (20, 9, 8, 994),
   (20, 10, 0, 1078), (20, 10, 1, 1078), (20, 10, 2, 1078), (20, 10, 3, 1078), (20, 10, 4, 1078),
   (20, 10, 5, 1078), (20, 10, 6, 1078), (20, 10, 7, 1078), (20, 10, 8, 1078), (20, 10, 9, 915),
   (20, 11, 0, 972), (20, 11, 1, 972), (20, 11, 2, 972), (20, 11, 3, 972), (20, 11, 4, 972),
   (20, 11, 5, 972), (20, 11, 6, 972), (20, 11, 7, 972), (20, 11, 8, 972), (20, 11, 9, 972),
   (20, 11, 10, 822), (20, 12, 0, 856), (20, 12, 1, 856), (20, 12, 2, 856), (20, 12, 3, 856),
   (20, 12, 4, 856), (20, 12, 5, 856), (20, 12, 6, 856), (20, 12, 7, 856), (20, 12, 8, 856),
   (20, 12, 9, 856), (20, 12, 10, 856), (20, 12, 11, 716), (20, 13, 0, 733), (20, 13, 1, 733),
   (20, 13, 2, 733), (20, 13, 3, 733), (20, 13, 4, 733), (20, 13, 5, 733), (20, 13, 6, 733),
   (20, 13, 7, 733), (20, 13, 8, 733), (20, 13, 9, 733), (20, 13, 10, 733), (20, 13, 11, 733),
   (20, 13, 12, 600), (20, 14, 0, 604), (20, 14, 1, 604), (20, 14, 2, 604), (20, 14, 3, 604),
   (20, 14, 4, 604), (20, 14, 5, 604), (20, 14, 6, 604), (20, 14, 7, 604), (20, 14, 8, 604),
   (20, 14, 9, 604), (20, 14, 10, 604), (20, 14, 11, 604), (20, 14, 12, 604), (20, 14, 13, 477),
   (20, 15, 0, 474), (20, 15, 1, 474), (20, 15, 2, 474), (20, 15, 3, 474), (20, 15, 4, 474),
   (20, 15, 5, 474), (20, 15, 6, 474), (20, 15, 7, 474), (20, 15, 8, 474), (20, 15, 9, 474),
   (20, 15, 10, 474), (20, 15, 11, 474), (20, 15, 12, 474), (20, 15, 13, 474), (20, 15, 14, 348),
   (20, 16, 0, 344), (20, 16, 1, 344), (20, 16, 2, 344), (20, 16, 3, 344), (20, 16, 4, 344),
   (20, 16, 5, 344), (20, 16, 6, 344), (20, 16, 7, 344), (20, 16, 8, 344), (20, 16, 9, 344),
   (20, 16, 10, 344), (20, 16, 11, 344), (20, 16, 12, 344), (20, 16, 13, 344), (20, 16, 14, 344),
   (20, 16, 15, 218), (20, 17, 0, 219), (20, 17, 1, 219), (20, 17, 2, 219), (20, 17, 3, 219),
   (20, 17, 4, 219), (20, 17, 5, 219), (20, 17, 6, 219), (20, 17, 7, 219), (20, 17, 8, 219),
   (20, 17, 9, 219), (20, 17, 10, 219), (20, 17, 11, 219), (20, 17, 12, 219), (20, 17, 13, 219),
   (20, 17, 14, 219), (20, 17, 15, 174), (20, 17, 16, 88), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 71),
   (20, 18, 12, 65), (20, 18, 13, 58), (20, 18, 14, 48), (20, 18, 15, 34), (20, 18, 16, 10)]

theorem tableRppW_20_49_16_pass :
    ∀ e ∈ tableRppW_20_49_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((49 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 51/16`, `M = 2048`. -/
def tableRppW_20_51_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1336), (20, 4, 1, 1336), (20, 4, 2, 1336), (20, 4, 3, 1040),
   (20, 5, 0, 1354), (20, 5, 1, 1354), (20, 5, 2, 1354), (20, 5, 3, 1354), (20, 5, 4, 1080),
   (20, 6, 0, 1344), (20, 6, 1, 1344), (20, 6, 2, 1344), (20, 6, 3, 1344), (20, 6, 4, 1344),
   (20, 6, 5, 1098), (20, 7, 0, 1306), (20, 7, 1, 1306), (20, 7, 2, 1306), (20, 7, 3, 1306),
   (20, 7, 4, 1306), (20, 7, 5, 1306), (20, 7, 6, 1088), (20, 8, 0, 1246), (20, 8, 1, 1246),
   (20, 8, 2, 1246), (20, 8, 3, 1246), (20, 8, 4, 1246), (20, 8, 5, 1246), (20, 8, 6, 1246),
   (20, 8, 7, 1050), (20, 9, 0, 1167), (20, 9, 1, 1167), (20, 9, 2, 1167), (20, 9, 3, 1167),
   (20, 9, 4, 1167), (20, 9, 5, 1167), (20, 9, 6, 1167), (20, 9, 7, 1167), (20, 9, 8, 990),
   (20, 10, 0, 1074), (20, 10, 1, 1074), (20, 10, 2, 1074), (20, 10, 3, 1074), (20, 10, 4, 1074),
   (20, 10, 5, 1074), (20, 10, 6, 1074), (20, 10, 7, 1074), (20, 10, 8, 1074), (20, 10, 9, 911),
   (20, 11, 0, 968), (20, 11, 1, 968), (20, 11, 2, 968), (20, 11, 3, 968), (20, 11, 4, 968),
   (20, 11, 5, 968), (20, 11, 6, 968), (20, 11, 7, 968), (20, 11, 8, 968), (20, 11, 9, 968),
   (20, 11, 10, 818), (20, 12, 0, 852), (20, 12, 1, 852), (20, 12, 2, 852), (20, 12, 3, 852),
   (20, 12, 4, 852), (20, 12, 5, 852), (20, 12, 6, 852), (20, 12, 7, 852), (20, 12, 8, 852),
   (20, 12, 9, 852), (20, 12, 10, 852), (20, 12, 11, 712), (20, 13, 0, 729), (20, 13, 1, 729),
   (20, 13, 2, 729), (20, 13, 3, 729), (20, 13, 4, 729), (20, 13, 5, 729), (20, 13, 6, 729),
   (20, 13, 7, 729), (20, 13, 8, 729), (20, 13, 9, 729), (20, 13, 10, 729), (20, 13, 11, 729),
   (20, 13, 12, 596), (20, 14, 0, 601), (20, 14, 1, 601), (20, 14, 2, 601), (20, 14, 3, 601),
   (20, 14, 4, 601), (20, 14, 5, 601), (20, 14, 6, 601), (20, 14, 7, 601), (20, 14, 8, 601),
   (20, 14, 9, 601), (20, 14, 10, 601), (20, 14, 11, 601), (20, 14, 12, 601), (20, 14, 13, 473),
   (20, 15, 0, 471), (20, 15, 1, 471), (20, 15, 2, 471), (20, 15, 3, 471), (20, 15, 4, 471),
   (20, 15, 5, 471), (20, 15, 6, 471), (20, 15, 7, 471), (20, 15, 8, 471), (20, 15, 9, 471),
   (20, 15, 10, 471), (20, 15, 11, 471), (20, 15, 12, 471), (20, 15, 13, 471), (20, 15, 14, 345),
   (20, 16, 0, 341), (20, 16, 1, 341), (20, 16, 2, 341), (20, 16, 3, 341), (20, 16, 4, 341),
   (20, 16, 5, 341), (20, 16, 6, 341), (20, 16, 7, 341), (20, 16, 8, 341), (20, 16, 9, 341),
   (20, 16, 10, 341), (20, 16, 11, 341), (20, 16, 12, 341), (20, 16, 13, 341), (20, 16, 14, 341),
   (20, 16, 15, 215), (20, 17, 0, 217), (20, 17, 1, 217), (20, 17, 2, 217), (20, 17, 3, 217),
   (20, 17, 4, 217), (20, 17, 5, 217), (20, 17, 6, 217), (20, 17, 7, 217), (20, 17, 8, 217),
   (20, 17, 9, 217), (20, 17, 10, 217), (20, 17, 11, 217), (20, 17, 12, 217), (20, 17, 13, 217),
   (20, 17, 14, 217), (20, 17, 15, 172), (20, 17, 16, 85), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 69),
   (20, 18, 12, 64), (20, 18, 13, 57), (20, 18, 14, 47), (20, 18, 15, 32), (20, 18, 16, 8)]

theorem tableRppW_20_51_16_pass :
    ∀ e ∈ tableRppW_20_51_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((51 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 13/4`, `M = 2048`. -/
def tableRppW_20_13_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1336), (20, 4, 1, 1336), (20, 4, 2, 1336), (20, 4, 3, 1040),
   (20, 5, 0, 1352), (20, 5, 1, 1352), (20, 5, 2, 1352), (20, 5, 3, 1352), (20, 5, 4, 1080),
   (20, 6, 0, 1342), (20, 6, 1, 1342), (20, 6, 2, 1342), (20, 6, 3, 1342), (20, 6, 4, 1342),
   (20, 6, 5, 1096), (20, 7, 0, 1304), (20, 7, 1, 1304), (20, 7, 2, 1304), (20, 7, 3, 1304),
   (20, 7, 4, 1304), (20, 7, 5, 1304), (20, 7, 6, 1086), (20, 8, 0, 1244), (20, 8, 1, 1244),
   (20, 8, 2, 1244), (20, 8, 3, 1244), (20, 8, 4, 1244), (20, 8, 5, 1244), (20, 8, 6, 1244),
   (20, 8, 7, 1048), (20, 9, 0, 1165), (20, 9, 1, 1165), (20, 9, 2, 1165), (20, 9, 3, 1165),
   (20, 9, 4, 1165), (20, 9, 5, 1165), (20, 9, 6, 1165), (20, 9, 7, 1165), (20, 9, 8, 988),
   (20, 10, 0, 1072), (20, 10, 1, 1072), (20, 10, 2, 1072), (20, 10, 3, 1072), (20, 10, 4, 1072),
   (20, 10, 5, 1072), (20, 10, 6, 1072), (20, 10, 7, 1072), (20, 10, 8, 1072), (20, 10, 9, 909),
   (20, 11, 0, 966), (20, 11, 1, 966), (20, 11, 2, 966), (20, 11, 3, 966), (20, 11, 4, 966),
   (20, 11, 5, 966), (20, 11, 6, 966), (20, 11, 7, 966), (20, 11, 8, 966), (20, 11, 9, 966),
   (20, 11, 10, 816), (20, 12, 0, 851), (20, 12, 1, 851), (20, 12, 2, 851), (20, 12, 3, 851),
   (20, 12, 4, 851), (20, 12, 5, 851), (20, 12, 6, 851), (20, 12, 7, 851), (20, 12, 8, 851),
   (20, 12, 9, 851), (20, 12, 10, 851), (20, 12, 11, 710), (20, 13, 0, 728), (20, 13, 1, 728),
   (20, 13, 2, 728), (20, 13, 3, 728), (20, 13, 4, 728), (20, 13, 5, 728), (20, 13, 6, 728),
   (20, 13, 7, 728), (20, 13, 8, 728), (20, 13, 9, 728), (20, 13, 10, 728), (20, 13, 11, 728),
   (20, 13, 12, 595), (20, 14, 0, 600), (20, 14, 1, 600), (20, 14, 2, 600), (20, 14, 3, 600),
   (20, 14, 4, 600), (20, 14, 5, 600), (20, 14, 6, 600), (20, 14, 7, 600), (20, 14, 8, 600),
   (20, 14, 9, 600), (20, 14, 10, 600), (20, 14, 11, 600), (20, 14, 12, 600), (20, 14, 13, 472),
   (20, 15, 0, 470), (20, 15, 1, 470), (20, 15, 2, 470), (20, 15, 3, 470), (20, 15, 4, 470),
   (20, 15, 5, 470), (20, 15, 6, 470), (20, 15, 7, 470), (20, 15, 8, 470), (20, 15, 9, 470),
   (20, 15, 10, 470), (20, 15, 11, 470), (20, 15, 12, 470), (20, 15, 13, 470), (20, 15, 14, 344),
   (20, 16, 0, 340), (20, 16, 1, 340), (20, 16, 2, 340), (20, 16, 3, 340), (20, 16, 4, 340),
   (20, 16, 5, 340), (20, 16, 6, 340), (20, 16, 7, 340), (20, 16, 8, 340), (20, 16, 9, 340),
   (20, 16, 10, 340), (20, 16, 11, 340), (20, 16, 12, 340), (20, 16, 13, 340), (20, 16, 14, 340),
   (20, 16, 15, 214), (20, 17, 0, 217), (20, 17, 1, 217), (20, 17, 2, 217), (20, 17, 3, 217),
   (20, 17, 4, 217), (20, 17, 5, 217), (20, 17, 6, 217), (20, 17, 7, 217), (20, 17, 8, 217),
   (20, 17, 9, 217), (20, 17, 10, 217), (20, 17, 11, 217), (20, 17, 12, 217), (20, 17, 13, 217),
   (20, 17, 14, 217), (20, 17, 15, 171), (20, 17, 16, 84), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 69),
   (20, 18, 12, 63), (20, 18, 13, 56), (20, 18, 14, 46), (20, 18, 15, 31), (20, 18, 16, 7)]

theorem tableRppW_20_13_4_pass :
    ∀ e ∈ tableRppW_20_13_4, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((13 : ℚ) / 4) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 53/16`, `M = 2048`. -/
def tableRppW_20_53_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1335), (20, 4, 1, 1335), (20, 4, 2, 1335), (20, 4, 3, 1040),
   (20, 5, 0, 1350), (20, 5, 1, 1350), (20, 5, 2, 1350), (20, 5, 3, 1350), (20, 5, 4, 1079),
   (20, 6, 0, 1340), (20, 6, 1, 1340), (20, 6, 2, 1340), (20, 6, 3, 1340), (20, 6, 4, 1340),
   (20, 6, 5, 1094), (20, 7, 0, 1302), (20, 7, 1, 1302), (20, 7, 2, 1302), (20, 7, 3, 1302),
   (20, 7, 4, 1302), (20, 7, 5, 1302), (20, 7, 6, 1084), (20, 8, 0, 1242), (20, 8, 1, 1242),
   (20, 8, 2, 1242), (20, 8, 3, 1242), (20, 8, 4, 1242), (20, 8, 5, 1242), (20, 8, 6, 1242),
   (20, 8, 7, 1046), (20, 9, 0, 1163), (20, 9, 1, 1163), (20, 9, 2, 1163), (20, 9, 3, 1163),
   (20, 9, 4, 1163), (20, 9, 5, 1163), (20, 9, 6, 1163), (20, 9, 7, 1163), (20, 9, 8, 986),
   (20, 10, 0, 1070), (20, 10, 1, 1070), (20, 10, 2, 1070), (20, 10, 3, 1070), (20, 10, 4, 1070),
   (20, 10, 5, 1070), (20, 10, 6, 1070), (20, 10, 7, 1070), (20, 10, 8, 1070), (20, 10, 9, 907),
   (20, 11, 0, 964), (20, 11, 1, 964), (20, 11, 2, 964), (20, 11, 3, 964), (20, 11, 4, 964),
   (20, 11, 5, 964), (20, 11, 6, 964), (20, 11, 7, 964), (20, 11, 8, 964), (20, 11, 9, 964),
   (20, 11, 10, 814), (20, 12, 0, 849), (20, 12, 1, 849), (20, 12, 2, 849), (20, 12, 3, 849),
   (20, 12, 4, 849), (20, 12, 5, 849), (20, 12, 6, 849), (20, 12, 7, 849), (20, 12, 8, 849),
   (20, 12, 9, 849), (20, 12, 10, 849), (20, 12, 11, 708), (20, 13, 0, 726), (20, 13, 1, 726),
   (20, 13, 2, 726), (20, 13, 3, 726), (20, 13, 4, 726), (20, 13, 5, 726), (20, 13, 6, 726),
   (20, 13, 7, 726), (20, 13, 8, 726), (20, 13, 9, 726), (20, 13, 10, 726), (20, 13, 11, 726),
   (20, 13, 12, 593), (20, 14, 0, 598), (20, 14, 1, 598), (20, 14, 2, 598), (20, 14, 3, 598),
   (20, 14, 4, 598), (20, 14, 5, 598), (20, 14, 6, 598), (20, 14, 7, 598), (20, 14, 8, 598),
   (20, 14, 9, 598), (20, 14, 10, 598), (20, 14, 11, 598), (20, 14, 12, 598), (20, 14, 13, 470),
   (20, 15, 0, 468), (20, 15, 1, 468), (20, 15, 2, 468), (20, 15, 3, 468), (20, 15, 4, 468),
   (20, 15, 5, 468), (20, 15, 6, 468), (20, 15, 7, 468), (20, 15, 8, 468), (20, 15, 9, 468),
   (20, 15, 10, 468), (20, 15, 11, 468), (20, 15, 12, 468), (20, 15, 13, 468), (20, 15, 14, 342),
   (20, 16, 0, 339), (20, 16, 1, 339), (20, 16, 2, 339), (20, 16, 3, 339), (20, 16, 4, 339),
   (20, 16, 5, 339), (20, 16, 6, 339), (20, 16, 7, 339), (20, 16, 8, 339), (20, 16, 9, 339),
   (20, 16, 10, 339), (20, 16, 11, 339), (20, 16, 12, 339), (20, 16, 13, 339), (20, 16, 14, 339),
   (20, 16, 15, 212), (20, 17, 0, 216), (20, 17, 1, 216), (20, 17, 2, 216), (20, 17, 3, 216),
   (20, 17, 4, 216), (20, 17, 5, 216), (20, 17, 6, 216), (20, 17, 7, 216), (20, 17, 8, 216),
   (20, 17, 9, 216), (20, 17, 10, 216), (20, 17, 11, 216), (20, 17, 12, 216), (20, 17, 13, 216),
   (20, 17, 14, 216), (20, 17, 15, 170), (20, 17, 16, 83), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 68),
   (20, 18, 12, 63), (20, 18, 13, 56), (20, 18, 14, 46), (20, 18, 15, 31), (20, 18, 16, 7)]

theorem tableRppW_20_53_16_pass :
    ∀ e ∈ tableRppW_20_53_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((53 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 27/8`, `M = 2048`. -/
def tableRppW_20_27_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1334), (20, 4, 1, 1334), (20, 4, 2, 1334), (20, 4, 3, 1040),
   (20, 5, 0, 1348), (20, 5, 1, 1348), (20, 5, 2, 1348), (20, 5, 3, 1348), (20, 5, 4, 1078),
   (20, 6, 0, 1338), (20, 6, 1, 1338), (20, 6, 2, 1338), (20, 6, 3, 1338), (20, 6, 4, 1338),
   (20, 6, 5, 1092), (20, 7, 0, 1300), (20, 7, 1, 1300), (20, 7, 2, 1300), (20, 7, 3, 1300),
   (20, 7, 4, 1300), (20, 7, 5, 1300), (20, 7, 6, 1082), (20, 8, 0, 1240), (20, 8, 1, 1240),
   (20, 8, 2, 1240), (20, 8, 3, 1240), (20, 8, 4, 1240), (20, 8, 5, 1240), (20, 8, 6, 1240),
   (20, 8, 7, 1044), (20, 9, 0, 1161), (20, 9, 1, 1161), (20, 9, 2, 1161), (20, 9, 3, 1161),
   (20, 9, 4, 1161), (20, 9, 5, 1161), (20, 9, 6, 1161), (20, 9, 7, 1161), (20, 9, 8, 984),
   (20, 10, 0, 1068), (20, 10, 1, 1068), (20, 10, 2, 1068), (20, 10, 3, 1068), (20, 10, 4, 1068),
   (20, 10, 5, 1068), (20, 10, 6, 1068), (20, 10, 7, 1068), (20, 10, 8, 1068), (20, 10, 9, 905),
   (20, 11, 0, 962), (20, 11, 1, 962), (20, 11, 2, 962), (20, 11, 3, 962), (20, 11, 4, 962),
   (20, 11, 5, 962), (20, 11, 6, 962), (20, 11, 7, 962), (20, 11, 8, 962), (20, 11, 9, 962),
   (20, 11, 10, 812), (20, 12, 0, 847), (20, 12, 1, 847), (20, 12, 2, 847), (20, 12, 3, 847),
   (20, 12, 4, 847), (20, 12, 5, 847), (20, 12, 6, 847), (20, 12, 7, 847), (20, 12, 8, 847),
   (20, 12, 9, 847), (20, 12, 10, 847), (20, 12, 11, 706), (20, 13, 0, 725), (20, 13, 1, 725),
   (20, 13, 2, 725), (20, 13, 3, 725), (20, 13, 4, 725), (20, 13, 5, 725), (20, 13, 6, 725),
   (20, 13, 7, 725), (20, 13, 8, 725), (20, 13, 9, 725), (20, 13, 10, 725), (20, 13, 11, 725),
   (20, 13, 12, 591), (20, 14, 0, 597), (20, 14, 1, 597), (20, 14, 2, 597), (20, 14, 3, 597),
   (20, 14, 4, 597), (20, 14, 5, 597), (20, 14, 6, 597), (20, 14, 7, 597), (20, 14, 8, 597),
   (20, 14, 9, 597), (20, 14, 10, 597), (20, 14, 11, 597), (20, 14, 12, 597), (20, 14, 13, 469),
   (20, 15, 0, 467), (20, 15, 1, 467), (20, 15, 2, 467), (20, 15, 3, 467), (20, 15, 4, 467),
   (20, 15, 5, 467), (20, 15, 6, 467), (20, 15, 7, 467), (20, 15, 8, 467), (20, 15, 9, 467),
   (20, 15, 10, 467), (20, 15, 11, 467), (20, 15, 12, 467), (20, 15, 13, 467), (20, 15, 14, 341),
   (20, 16, 0, 338), (20, 16, 1, 338), (20, 16, 2, 338), (20, 16, 3, 338), (20, 16, 4, 338),
   (20, 16, 5, 338), (20, 16, 6, 338), (20, 16, 7, 338), (20, 16, 8, 338), (20, 16, 9, 338),
   (20, 16, 10, 338), (20, 16, 11, 338), (20, 16, 12, 338), (20, 16, 13, 338), (20, 16, 14, 338),
   (20, 16, 15, 211), (20, 17, 0, 215), (20, 17, 1, 215), (20, 17, 2, 215), (20, 17, 3, 215),
   (20, 17, 4, 215), (20, 17, 5, 215), (20, 17, 6, 215), (20, 17, 7, 215), (20, 17, 8, 215),
   (20, 17, 9, 215), (20, 17, 10, 215), (20, 17, 11, 215), (20, 17, 12, 215), (20, 17, 13, 215),
   (20, 17, 14, 215), (20, 17, 15, 170), (20, 17, 16, 82), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 68),
   (20, 18, 12, 62), (20, 18, 13, 55), (20, 18, 14, 45), (20, 18, 15, 30), (20, 18, 16, 6)]

theorem tableRppW_20_27_8_pass :
    ∀ e ∈ tableRppW_20_27_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((27 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 55/16`, `M = 2048`. -/
def tableRppW_20_55_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1334), (20, 4, 1, 1334), (20, 4, 2, 1334), (20, 4, 3, 1040),
   (20, 5, 0, 1346), (20, 5, 1, 1346), (20, 5, 2, 1346), (20, 5, 3, 1346), (20, 5, 4, 1078),
   (20, 6, 0, 1336), (20, 6, 1, 1336), (20, 6, 2, 1336), (20, 6, 3, 1336), (20, 6, 4, 1336),
   (20, 6, 5, 1090), (20, 7, 0, 1298), (20, 7, 1, 1298), (20, 7, 2, 1298), (20, 7, 3, 1298),
   (20, 7, 4, 1298), (20, 7, 5, 1298), (20, 7, 6, 1080), (20, 8, 0, 1238), (20, 8, 1, 1238),
   (20, 8, 2, 1238), (20, 8, 3, 1238), (20, 8, 4, 1238), (20, 8, 5, 1238), (20, 8, 6, 1238),
   (20, 8, 7, 1042), (20, 9, 0, 1159), (20, 9, 1, 1159), (20, 9, 2, 1159), (20, 9, 3, 1159),
   (20, 9, 4, 1159), (20, 9, 5, 1159), (20, 9, 6, 1159), (20, 9, 7, 1159), (20, 9, 8, 982),
   (20, 10, 0, 1066), (20, 10, 1, 1066), (20, 10, 2, 1066), (20, 10, 3, 1066), (20, 10, 4, 1066),
   (20, 10, 5, 1066), (20, 10, 6, 1066), (20, 10, 7, 1066), (20, 10, 8, 1066), (20, 10, 9, 903),
   (20, 11, 0, 961), (20, 11, 1, 961), (20, 11, 2, 961), (20, 11, 3, 961), (20, 11, 4, 961),
   (20, 11, 5, 961), (20, 11, 6, 961), (20, 11, 7, 961), (20, 11, 8, 961), (20, 11, 9, 961),
   (20, 11, 10, 810), (20, 12, 0, 846), (20, 12, 1, 846), (20, 12, 2, 846), (20, 12, 3, 846),
   (20, 12, 4, 846), (20, 12, 5, 846), (20, 12, 6, 846), (20, 12, 7, 846), (20, 12, 8, 846),
   (20, 12, 9, 846), (20, 12, 10, 846), (20, 12, 11, 705), (20, 13, 0, 723), (20, 13, 1, 723),
   (20, 13, 2, 723), (20, 13, 3, 723), (20, 13, 4, 723), (20, 13, 5, 723), (20, 13, 6, 723),
   (20, 13, 7, 723), (20, 13, 8, 723), (20, 13, 9, 723), (20, 13, 10, 723), (20, 13, 11, 723),
   (20, 13, 12, 590), (20, 14, 0, 596), (20, 14, 1, 596), (20, 14, 2, 596), (20, 14, 3, 596),
   (20, 14, 4, 596), (20, 14, 5, 596), (20, 14, 6, 596), (20, 14, 7, 596), (20, 14, 8, 596),
   (20, 14, 9, 596), (20, 14, 10, 596), (20, 14, 11, 596), (20, 14, 12, 596), (20, 14, 13, 467),
   (20, 15, 0, 466), (20, 15, 1, 466), (20, 15, 2, 466), (20, 15, 3, 466), (20, 15, 4, 466),
   (20, 15, 5, 466), (20, 15, 6, 466), (20, 15, 7, 466), (20, 15, 8, 466), (20, 15, 9, 466),
   (20, 15, 10, 466), (20, 15, 11, 466), (20, 15, 12, 466), (20, 15, 13, 466), (20, 15, 14, 340),
   (20, 16, 0, 337), (20, 16, 1, 337), (20, 16, 2, 337), (20, 16, 3, 337), (20, 16, 4, 337),
   (20, 16, 5, 337), (20, 16, 6, 337), (20, 16, 7, 337), (20, 16, 8, 337), (20, 16, 9, 337),
   (20, 16, 10, 337), (20, 16, 11, 337), (20, 16, 12, 337), (20, 16, 13, 337), (20, 16, 14, 337),
   (20, 16, 15, 210), (20, 17, 0, 214), (20, 17, 1, 214), (20, 17, 2, 214), (20, 17, 3, 214),
   (20, 17, 4, 214), (20, 17, 5, 214), (20, 17, 6, 214), (20, 17, 7, 214), (20, 17, 8, 214),
   (20, 17, 9, 214), (20, 17, 10, 214), (20, 17, 11, 214), (20, 17, 12, 214), (20, 17, 13, 214),
   (20, 17, 14, 214), (20, 17, 15, 169), (20, 17, 16, 81), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 67),
   (20, 18, 12, 62), (20, 18, 13, 54), (20, 18, 14, 44), (20, 18, 15, 29), (20, 18, 16, 5)]

theorem tableRppW_20_55_16_pass :
    ∀ e ∈ tableRppW_20_55_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((55 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 7/2`, `M = 2048`. -/
def tableRppW_20_7_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1333), (20, 4, 1, 1333), (20, 4, 2, 1333), (20, 4, 3, 1040),
   (20, 5, 0, 1344), (20, 5, 1, 1344), (20, 5, 2, 1344), (20, 5, 3, 1344), (20, 5, 4, 1077),
   (20, 6, 0, 1334), (20, 6, 1, 1334), (20, 6, 2, 1334), (20, 6, 3, 1334), (20, 6, 4, 1334),
   (20, 6, 5, 1088), (20, 7, 0, 1296), (20, 7, 1, 1296), (20, 7, 2, 1296), (20, 7, 3, 1296),
   (20, 7, 4, 1296), (20, 7, 5, 1296), (20, 7, 6, 1078), (20, 8, 0, 1236), (20, 8, 1, 1236),
   (20, 8, 2, 1236), (20, 8, 3, 1236), (20, 8, 4, 1236), (20, 8, 5, 1236), (20, 8, 6, 1236),
   (20, 8, 7, 1040), (20, 9, 0, 1157), (20, 9, 1, 1157), (20, 9, 2, 1157), (20, 9, 3, 1157),
   (20, 9, 4, 1157), (20, 9, 5, 1157), (20, 9, 6, 1157), (20, 9, 7, 1157), (20, 9, 8, 980),
   (20, 10, 0, 1064), (20, 10, 1, 1064), (20, 10, 2, 1064), (20, 10, 3, 1064), (20, 10, 4, 1064),
   (20, 10, 5, 1064), (20, 10, 6, 1064), (20, 10, 7, 1064), (20, 10, 8, 1064), (20, 10, 9, 901),
   (20, 11, 0, 959), (20, 11, 1, 959), (20, 11, 2, 959), (20, 11, 3, 959), (20, 11, 4, 959),
   (20, 11, 5, 959), (20, 11, 6, 959), (20, 11, 7, 959), (20, 11, 8, 959), (20, 11, 9, 959),
   (20, 11, 10, 808), (20, 12, 0, 844), (20, 12, 1, 844), (20, 12, 2, 844), (20, 12, 3, 844),
   (20, 12, 4, 844), (20, 12, 5, 844), (20, 12, 6, 844), (20, 12, 7, 844), (20, 12, 8, 844),
   (20, 12, 9, 844), (20, 12, 10, 844), (20, 12, 11, 703), (20, 13, 0, 722), (20, 13, 1, 722),
   (20, 13, 2, 722), (20, 13, 3, 722), (20, 13, 4, 722), (20, 13, 5, 722), (20, 13, 6, 722),
   (20, 13, 7, 722), (20, 13, 8, 722), (20, 13, 9, 722), (20, 13, 10, 722), (20, 13, 11, 722),
   (20, 13, 12, 588), (20, 14, 0, 594), (20, 14, 1, 594), (20, 14, 2, 594), (20, 14, 3, 594),
   (20, 14, 4, 594), (20, 14, 5, 594), (20, 14, 6, 594), (20, 14, 7, 594), (20, 14, 8, 594),
   (20, 14, 9, 594), (20, 14, 10, 594), (20, 14, 11, 594), (20, 14, 12, 594), (20, 14, 13, 466),
   (20, 15, 0, 465), (20, 15, 1, 465), (20, 15, 2, 465), (20, 15, 3, 465), (20, 15, 4, 465),
   (20, 15, 5, 465), (20, 15, 6, 465), (20, 15, 7, 465), (20, 15, 8, 465), (20, 15, 9, 465),
   (20, 15, 10, 465), (20, 15, 11, 465), (20, 15, 12, 465), (20, 15, 13, 465), (20, 15, 14, 338),
   (20, 16, 0, 336), (20, 16, 1, 336), (20, 16, 2, 336), (20, 16, 3, 336), (20, 16, 4, 336),
   (20, 16, 5, 336), (20, 16, 6, 336), (20, 16, 7, 336), (20, 16, 8, 336), (20, 16, 9, 336),
   (20, 16, 10, 336), (20, 16, 11, 336), (20, 16, 12, 336), (20, 16, 13, 336), (20, 16, 14, 336),
   (20, 16, 15, 209), (20, 17, 0, 213), (20, 17, 1, 213), (20, 17, 2, 213), (20, 17, 3, 213),
   (20, 17, 4, 213), (20, 17, 5, 213), (20, 17, 6, 213), (20, 17, 7, 213), (20, 17, 8, 213),
   (20, 17, 9, 213), (20, 17, 10, 213), (20, 17, 11, 213), (20, 17, 12, 213), (20, 17, 13, 213),
   (20, 17, 14, 213), (20, 17, 15, 168), (20, 17, 16, 80), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 71), (20, 18, 11, 66),
   (20, 18, 12, 61), (20, 18, 13, 54), (20, 18, 14, 44), (20, 18, 15, 29), (20, 18, 16, 4)]

theorem tableRppW_20_7_2_pass :
    ∀ e ∈ tableRppW_20_7_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 29/8`, `M = 2048`. -/
def tableRppW_20_29_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1333), (20, 4, 1, 1333), (20, 4, 2, 1333), (20, 4, 3, 1040),
   (20, 5, 0, 1341), (20, 5, 1, 1341), (20, 5, 2, 1341), (20, 5, 3, 1341), (20, 5, 4, 1077),
   (20, 6, 0, 1330), (20, 6, 1, 1330), (20, 6, 2, 1330), (20, 6, 3, 1330), (20, 6, 4, 1330),
   (20, 6, 5, 1085), (20, 7, 0, 1292), (20, 7, 1, 1292), (20, 7, 2, 1292), (20, 7, 3, 1292),
   (20, 7, 4, 1292), (20, 7, 5, 1292), (20, 7, 6, 1074), (20, 8, 0, 1232), (20, 8, 1, 1232),
   (20, 8, 2, 1232), (20, 8, 3, 1232), (20, 8, 4, 1232), (20, 8, 5, 1232), (20, 8, 6, 1232),
   (20, 8, 7, 1036), (20, 9, 0, 1154), (20, 9, 1, 1154), (20, 9, 2, 1154), (20, 9, 3, 1154),
   (20, 9, 4, 1154), (20, 9, 5, 1154), (20, 9, 6, 1154), (20, 9, 7, 1154), (20, 9, 8, 976),
   (20, 10, 0, 1061), (20, 10, 1, 1061), (20, 10, 2, 1061), (20, 10, 3, 1061), (20, 10, 4, 1061),
   (20, 10, 5, 1061), (20, 10, 6, 1061), (20, 10, 7, 1061), (20, 10, 8, 1061), (20, 10, 9, 898),
   (20, 11, 0, 956), (20, 11, 1, 956), (20, 11, 2, 956), (20, 11, 3, 956), (20, 11, 4, 956),
   (20, 11, 5, 956), (20, 11, 6, 956), (20, 11, 7, 956), (20, 11, 8, 956), (20, 11, 9, 956),
   (20, 11, 10, 805), (20, 12, 0, 841), (20, 12, 1, 841), (20, 12, 2, 841), (20, 12, 3, 841),
   (20, 12, 4, 841), (20, 12, 5, 841), (20, 12, 6, 841), (20, 12, 7, 841), (20, 12, 8, 841),
   (20, 12, 9, 841), (20, 12, 10, 841), (20, 12, 11, 700), (20, 13, 0, 719), (20, 13, 1, 719),
   (20, 13, 2, 719), (20, 13, 3, 719), (20, 13, 4, 719), (20, 13, 5, 719), (20, 13, 6, 719),
   (20, 13, 7, 719), (20, 13, 8, 719), (20, 13, 9, 719), (20, 13, 10, 719), (20, 13, 11, 719),
   (20, 13, 12, 585), (20, 14, 0, 592), (20, 14, 1, 592), (20, 14, 2, 592), (20, 14, 3, 592),
   (20, 14, 4, 592), (20, 14, 5, 592), (20, 14, 6, 592), (20, 14, 7, 592), (20, 14, 8, 592),
   (20, 14, 9, 592), (20, 14, 10, 592), (20, 14, 11, 592), (20, 14, 12, 592), (20, 14, 13, 463),
   (20, 15, 0, 462), (20, 15, 1, 462), (20, 15, 2, 462), (20, 15, 3, 462), (20, 15, 4, 462),
   (20, 15, 5, 462), (20, 15, 6, 462), (20, 15, 7, 462), (20, 15, 8, 462), (20, 15, 9, 462),
   (20, 15, 10, 462), (20, 15, 11, 462), (20, 15, 12, 462), (20, 15, 13, 462), (20, 15, 14, 336),
   (20, 16, 0, 334), (20, 16, 1, 334), (20, 16, 2, 334), (20, 16, 3, 334), (20, 16, 4, 334),
   (20, 16, 5, 334), (20, 16, 6, 334), (20, 16, 7, 334), (20, 16, 8, 334), (20, 16, 9, 334),
   (20, 16, 10, 334), (20, 16, 11, 334), (20, 16, 12, 334), (20, 16, 13, 334), (20, 16, 14, 334),
   (20, 16, 15, 206), (20, 17, 0, 212), (20, 17, 1, 212), (20, 17, 2, 212), (20, 17, 3, 212),
   (20, 17, 4, 212), (20, 17, 5, 212), (20, 17, 6, 212), (20, 17, 7, 212), (20, 17, 8, 212),
   (20, 17, 9, 212), (20, 17, 10, 212), (20, 17, 11, 212), (20, 17, 12, 212), (20, 17, 13, 212),
   (20, 17, 14, 212), (20, 17, 15, 166), (20, 17, 16, 78), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 70), (20, 18, 11, 65),
   (20, 18, 12, 60), (20, 18, 13, 53), (20, 18, 14, 42), (20, 18, 15, 28), (20, 18, 16, 3)]

theorem tableRppW_20_29_8_pass :
    ∀ e ∈ tableRppW_20_29_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((29 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 61/16`, `M = 2048`. -/
def tableRppW_20_61_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1332), (20, 4, 1, 1332), (20, 4, 2, 1332), (20, 4, 3, 1040),
   (20, 5, 0, 1337), (20, 5, 1, 1337), (20, 5, 2, 1337), (20, 5, 3, 1337), (20, 5, 4, 1076),
   (20, 6, 0, 1324), (20, 6, 1, 1324), (20, 6, 2, 1324), (20, 6, 3, 1324), (20, 6, 4, 1324),
   (20, 6, 5, 1081), (20, 7, 0, 1286), (20, 7, 1, 1286), (20, 7, 2, 1286), (20, 7, 3, 1286),
   (20, 7, 4, 1286), (20, 7, 5, 1286), (20, 7, 6, 1068), (20, 8, 0, 1226), (20, 8, 1, 1226),
   (20, 8, 2, 1226), (20, 8, 3, 1226), (20, 8, 4, 1226), (20, 8, 5, 1226), (20, 8, 6, 1226),
   (20, 8, 7, 1030), (20, 9, 0, 1148), (20, 9, 1, 1148), (20, 9, 2, 1148), (20, 9, 3, 1148),
   (20, 9, 4, 1148), (20, 9, 5, 1148), (20, 9, 6, 1148), (20, 9, 7, 1148), (20, 9, 8, 970),
   (20, 10, 0, 1056), (20, 10, 1, 1056), (20, 10, 2, 1056), (20, 10, 3, 1056), (20, 10, 4, 1056),
   (20, 10, 5, 1056), (20, 10, 6, 1056), (20, 10, 7, 1056), (20, 10, 8, 1056), (20, 10, 9, 892),
   (20, 11, 0, 951), (20, 11, 1, 951), (20, 11, 2, 951), (20, 11, 3, 951), (20, 11, 4, 951),
   (20, 11, 5, 951), (20, 11, 6, 951), (20, 11, 7, 951), (20, 11, 8, 951), (20, 11, 9, 951),
   (20, 11, 10, 800), (20, 12, 0, 836), (20, 12, 1, 836), (20, 12, 2, 836), (20, 12, 3, 836),
   (20, 12, 4, 836), (20, 12, 5, 836), (20, 12, 6, 836), (20, 12, 7, 836), (20, 12, 8, 836),
   (20, 12, 9, 836), (20, 12, 10, 836), (20, 12, 11, 695), (20, 13, 0, 715), (20, 13, 1, 715),
   (20, 13, 2, 715), (20, 13, 3, 715), (20, 13, 4, 715), (20, 13, 5, 715), (20, 13, 6, 715),
   (20, 13, 7, 715), (20, 13, 8, 715), (20, 13, 9, 715), (20, 13, 10, 715), (20, 13, 11, 715),
   (20, 13, 12, 580), (20, 14, 0, 588), (20, 14, 1, 588), (20, 14, 2, 588), (20, 14, 3, 588),
   (20, 14, 4, 588), (20, 14, 5, 588), (20, 14, 6, 588), (20, 14, 7, 588), (20, 14, 8, 588),
   (20, 14, 9, 588), (20, 14, 10, 588), (20, 14, 11, 588), (20, 14, 12, 588), (20, 14, 13, 459),
   (20, 15, 0, 459), (20, 15, 1, 459), (20, 15, 2, 459), (20, 15, 3, 459), (20, 15, 4, 459),
   (20, 15, 5, 459), (20, 15, 6, 459), (20, 15, 7, 459), (20, 15, 8, 459), (20, 15, 9, 459),
   (20, 15, 10, 459), (20, 15, 11, 459), (20, 15, 12, 459), (20, 15, 13, 459), (20, 15, 14, 332),
   (20, 16, 0, 331), (20, 16, 1, 331), (20, 16, 2, 331), (20, 16, 3, 331), (20, 16, 4, 331),
   (20, 16, 5, 331), (20, 16, 6, 331), (20, 16, 7, 331), (20, 16, 8, 331), (20, 16, 9, 331),
   (20, 16, 10, 331), (20, 16, 11, 331), (20, 16, 12, 331), (20, 16, 13, 331), (20, 16, 14, 331),
   (20, 16, 15, 203), (20, 17, 0, 210), (20, 17, 1, 210), (20, 17, 2, 210), (20, 17, 3, 210),
   (20, 17, 4, 210), (20, 17, 5, 210), (20, 17, 6, 210), (20, 17, 7, 210), (20, 17, 8, 210),
   (20, 17, 9, 210), (20, 17, 10, 210), (20, 17, 11, 210), (20, 17, 12, 210), (20, 17, 13, 210),
   (20, 17, 14, 210), (20, 17, 15, 164), (20, 17, 16, 75), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 68), (20, 18, 11, 64),
   (20, 18, 12, 58), (20, 18, 13, 51), (20, 18, 14, 41), (20, 18, 15, 26), (20, 18, 16, 1)]

theorem tableRppW_20_61_16_pass :
    ∀ e ∈ tableRppW_20_61_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((61 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 31/8`, `M = 2048`. -/
def tableRppW_20_31_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1332), (20, 4, 1, 1332), (20, 4, 2, 1332), (20, 4, 3, 1040),
   (20, 5, 0, 1336), (20, 5, 1, 1336), (20, 5, 2, 1336), (20, 5, 3, 1336), (20, 5, 4, 1076),
   (20, 6, 0, 1322), (20, 6, 1, 1322), (20, 6, 2, 1322), (20, 6, 3, 1322), (20, 6, 4, 1322),
   (20, 6, 5, 1080), (20, 7, 0, 1285), (20, 7, 1, 1285), (20, 7, 2, 1285), (20, 7, 3, 1285),
   (20, 7, 4, 1285), (20, 7, 5, 1285), (20, 7, 6, 1066), (20, 8, 0, 1225), (20, 8, 1, 1225),
   (20, 8, 2, 1225), (20, 8, 3, 1225), (20, 8, 4, 1225), (20, 8, 5, 1225), (20, 8, 6, 1225),
   (20, 8, 7, 1029), (20, 9, 0, 1147), (20, 9, 1, 1147), (20, 9, 2, 1147), (20, 9, 3, 1147),
   (20, 9, 4, 1147), (20, 9, 5, 1147), (20, 9, 6, 1147), (20, 9, 7, 1147), (20, 9, 8, 969),
   (20, 10, 0, 1054), (20, 10, 1, 1054), (20, 10, 2, 1054), (20, 10, 3, 1054), (20, 10, 4, 1054),
   (20, 10, 5, 1054), (20, 10, 6, 1054), (20, 10, 7, 1054), (20, 10, 8, 1054), (20, 10, 9, 891),
   (20, 11, 0, 949), (20, 11, 1, 949), (20, 11, 2, 949), (20, 11, 3, 949), (20, 11, 4, 949),
   (20, 11, 5, 949), (20, 11, 6, 949), (20, 11, 7, 949), (20, 11, 8, 949), (20, 11, 9, 949),
   (20, 11, 10, 798), (20, 12, 0, 835), (20, 12, 1, 835), (20, 12, 2, 835), (20, 12, 3, 835),
   (20, 12, 4, 835), (20, 12, 5, 835), (20, 12, 6, 835), (20, 12, 7, 835), (20, 12, 8, 835),
   (20, 12, 9, 835), (20, 12, 10, 835), (20, 12, 11, 693), (20, 13, 0, 713), (20, 13, 1, 713),
   (20, 13, 2, 713), (20, 13, 3, 713), (20, 13, 4, 713), (20, 13, 5, 713), (20, 13, 6, 713),
   (20, 13, 7, 713), (20, 13, 8, 713), (20, 13, 9, 713), (20, 13, 10, 713), (20, 13, 11, 713),
   (20, 13, 12, 579), (20, 14, 0, 587), (20, 14, 1, 587), (20, 14, 2, 587), (20, 14, 3, 587),
   (20, 14, 4, 587), (20, 14, 5, 587), (20, 14, 6, 587), (20, 14, 7, 587), (20, 14, 8, 587),
   (20, 14, 9, 587), (20, 14, 10, 587), (20, 14, 11, 587), (20, 14, 12, 587), (20, 14, 13, 457),
   (20, 15, 0, 458), (20, 15, 1, 458), (20, 15, 2, 458), (20, 15, 3, 458), (20, 15, 4, 458),
   (20, 15, 5, 458), (20, 15, 6, 458), (20, 15, 7, 458), (20, 15, 8, 458), (20, 15, 9, 458),
   (20, 15, 10, 458), (20, 15, 11, 458), (20, 15, 12, 458), (20, 15, 13, 458), (20, 15, 14, 331),
   (20, 16, 0, 331), (20, 16, 1, 331), (20, 16, 2, 331), (20, 16, 3, 331), (20, 16, 4, 331),
   (20, 16, 5, 331), (20, 16, 6, 331), (20, 16, 7, 331), (20, 16, 8, 331), (20, 16, 9, 331),
   (20, 16, 10, 331), (20, 16, 11, 331), (20, 16, 12, 331), (20, 16, 13, 331), (20, 16, 14, 331),
   (20, 16, 15, 202), (20, 17, 0, 209), (20, 17, 1, 209), (20, 17, 2, 209), (20, 17, 3, 209),
   (20, 17, 4, 209), (20, 17, 5, 209), (20, 17, 6, 209), (20, 17, 7, 209), (20, 17, 8, 209),
   (20, 17, 9, 209), (20, 17, 10, 209), (20, 17, 11, 209), (20, 17, 12, 209), (20, 17, 13, 209),
   (20, 17, 14, 209), (20, 17, 15, 163), (20, 17, 16, 75), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 71), (20, 18, 10, 68), (20, 18, 11, 63),
   (20, 18, 12, 58), (20, 18, 13, 50), (20, 18, 14, 40), (20, 18, 15, 25), (20, 18, 16, 1)]

theorem tableRppW_20_31_8_pass :
    ∀ e ∈ tableRppW_20_31_8, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((31 : ℚ) / 8) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 4/1`, `M = 2048`. -/
def tableRppW_20_4_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1331), (20, 4, 1, 1331), (20, 4, 2, 1331), (20, 4, 3, 1040),
   (20, 5, 0, 1334), (20, 5, 1, 1334), (20, 5, 2, 1334), (20, 5, 3, 1334), (20, 5, 4, 1075),
   (20, 6, 0, 1319), (20, 6, 1, 1319), (20, 6, 2, 1319), (20, 6, 3, 1319), (20, 6, 4, 1319),
   (20, 6, 5, 1078), (20, 7, 0, 1281), (20, 7, 1, 1281), (20, 7, 2, 1281), (20, 7, 3, 1281),
   (20, 7, 4, 1281), (20, 7, 5, 1281), (20, 7, 6, 1063), (20, 8, 0, 1221), (20, 8, 1, 1221),
   (20, 8, 2, 1221), (20, 8, 3, 1221), (20, 8, 4, 1221), (20, 8, 5, 1221), (20, 8, 6, 1221),
   (20, 8, 7, 1025), (20, 9, 0, 1143), (20, 9, 1, 1143), (20, 9, 2, 1143), (20, 9, 3, 1143),
   (20, 9, 4, 1143), (20, 9, 5, 1143), (20, 9, 6, 1143), (20, 9, 7, 1143), (20, 9, 8, 965),
   (20, 10, 0, 1051), (20, 10, 1, 1051), (20, 10, 2, 1051), (20, 10, 3, 1051), (20, 10, 4, 1051),
   (20, 10, 5, 1051), (20, 10, 6, 1051), (20, 10, 7, 1051), (20, 10, 8, 1051), (20, 10, 9, 887),
   (20, 11, 0, 946), (20, 11, 1, 946), (20, 11, 2, 946), (20, 11, 3, 946), (20, 11, 4, 946),
   (20, 11, 5, 946), (20, 11, 6, 946), (20, 11, 7, 946), (20, 11, 8, 946), (20, 11, 9, 946),
   (20, 11, 10, 795), (20, 12, 0, 832), (20, 12, 1, 832), (20, 12, 2, 832), (20, 12, 3, 832),
   (20, 12, 4, 832), (20, 12, 5, 832), (20, 12, 6, 832), (20, 12, 7, 832), (20, 12, 8, 832),
   (20, 12, 9, 832), (20, 12, 10, 832), (20, 12, 11, 690), (20, 13, 0, 711), (20, 13, 1, 711),
   (20, 13, 2, 711), (20, 13, 3, 711), (20, 13, 4, 711), (20, 13, 5, 711), (20, 13, 6, 711),
   (20, 13, 7, 711), (20, 13, 8, 711), (20, 13, 9, 711), (20, 13, 10, 711), (20, 13, 11, 711),
   (20, 13, 12, 576), (20, 14, 0, 584), (20, 14, 1, 584), (20, 14, 2, 584), (20, 14, 3, 584),
   (20, 14, 4, 584), (20, 14, 5, 584), (20, 14, 6, 584), (20, 14, 7, 584), (20, 14, 8, 584),
   (20, 14, 9, 584), (20, 14, 10, 584), (20, 14, 11, 584), (20, 14, 12, 584), (20, 14, 13, 455),
   (20, 15, 0, 456), (20, 15, 1, 456), (20, 15, 2, 456), (20, 15, 3, 456), (20, 15, 4, 456),
   (20, 15, 5, 456), (20, 15, 6, 456), (20, 15, 7, 456), (20, 15, 8, 456), (20, 15, 9, 456),
   (20, 15, 10, 456), (20, 15, 11, 456), (20, 15, 12, 456), (20, 15, 13, 456), (20, 15, 14, 328),
   (20, 16, 0, 329), (20, 16, 1, 329), (20, 16, 2, 329), (20, 16, 3, 329), (20, 16, 4, 329),
   (20, 16, 5, 329), (20, 16, 6, 329), (20, 16, 7, 329), (20, 16, 8, 329), (20, 16, 9, 329),
   (20, 16, 10, 329), (20, 16, 11, 329), (20, 16, 12, 329), (20, 16, 13, 329), (20, 16, 14, 329),
   (20, 16, 15, 200), (20, 17, 0, 208), (20, 17, 1, 208), (20, 17, 2, 208), (20, 17, 3, 208),
   (20, 17, 4, 208), (20, 17, 5, 208), (20, 17, 6, 208), (20, 17, 7, 208), (20, 17, 8, 208),
   (20, 17, 9, 208), (20, 17, 10, 208), (20, 17, 11, 208), (20, 17, 12, 208), (20, 17, 13, 208),
   (20, 17, 14, 208), (20, 17, 15, 162), (20, 17, 16, 73), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 70), (20, 18, 10, 67), (20, 18, 11, 62),
   (20, 18, 12, 57), (20, 18, 13, 49), (20, 18, 14, 39), (20, 18, 15, 24), (20, 18, 16, 0)]

theorem tableRppW_20_4_1_pass :
    ∀ e ∈ tableRppW_20_4_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((4 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 67/16`, `M = 2048`. -/
def tableRppW_20_67_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1331), (20, 4, 1, 1331), (20, 4, 2, 1331), (20, 4, 3, 1040),
   (20, 5, 0, 1332), (20, 5, 1, 1332), (20, 5, 2, 1332), (20, 5, 3, 1332), (20, 5, 4, 1075),
   (20, 6, 0, 1313), (20, 6, 1, 1313), (20, 6, 2, 1313), (20, 6, 3, 1313), (20, 6, 4, 1313),
   (20, 6, 5, 1076), (20, 7, 0, 1276), (20, 7, 1, 1276), (20, 7, 2, 1276), (20, 7, 3, 1276),
   (20, 7, 4, 1276), (20, 7, 5, 1276), (20, 7, 6, 1057), (20, 8, 0, 1216), (20, 8, 1, 1216),
   (20, 8, 2, 1216), (20, 8, 3, 1216), (20, 8, 4, 1216), (20, 8, 5, 1216), (20, 8, 6, 1216),
   (20, 8, 7, 1020), (20, 9, 0, 1139), (20, 9, 1, 1139), (20, 9, 2, 1139), (20, 9, 3, 1139),
   (20, 9, 4, 1139), (20, 9, 5, 1139), (20, 9, 6, 1139), (20, 9, 7, 1139), (20, 9, 8, 960),
   (20, 10, 0, 1046), (20, 10, 1, 1046), (20, 10, 2, 1046), (20, 10, 3, 1046), (20, 10, 4, 1046),
   (20, 10, 5, 1046), (20, 10, 6, 1046), (20, 10, 7, 1046), (20, 10, 8, 1046), (20, 10, 9, 883),
   (20, 11, 0, 942), (20, 11, 1, 942), (20, 11, 2, 942), (20, 11, 3, 942), (20, 11, 4, 942),
   (20, 11, 5, 942), (20, 11, 6, 942), (20, 11, 7, 942), (20, 11, 8, 942), (20, 11, 9, 942),
   (20, 11, 10, 790), (20, 12, 0, 828), (20, 12, 1, 828), (20, 12, 2, 828), (20, 12, 3, 828),
   (20, 12, 4, 828), (20, 12, 5, 828), (20, 12, 6, 828), (20, 12, 7, 828), (20, 12, 8, 828),
   (20, 12, 9, 828), (20, 12, 10, 828), (20, 12, 11, 686), (20, 13, 0, 707), (20, 13, 1, 707),
   (20, 13, 2, 707), (20, 13, 3, 707), (20, 13, 4, 707), (20, 13, 5, 707), (20, 13, 6, 707),
   (20, 13, 7, 707), (20, 13, 8, 707), (20, 13, 9, 707), (20, 13, 10, 707), (20, 13, 11, 707),
   (20, 13, 12, 572), (20, 14, 0, 581), (20, 14, 1, 581), (20, 14, 2, 581), (20, 14, 3, 581),
   (20, 14, 4, 581), (20, 14, 5, 581), (20, 14, 6, 581), (20, 14, 7, 581), (20, 14, 8, 581),
   (20, 14, 9, 581), (20, 14, 10, 581), (20, 14, 11, 581), (20, 14, 12, 581), (20, 14, 13, 451),
   (20, 15, 0, 453), (20, 15, 1, 453), (20, 15, 2, 453), (20, 15, 3, 453), (20, 15, 4, 453),
   (20, 15, 5, 453), (20, 15, 6, 453), (20, 15, 7, 453), (20, 15, 8, 453), (20, 15, 9, 453),
   (20, 15, 10, 453), (20, 15, 11, 453), (20, 15, 12, 453), (20, 15, 13, 453), (20, 15, 14, 325),
   (20, 16, 0, 327), (20, 16, 1, 327), (20, 16, 2, 327), (20, 16, 3, 327), (20, 16, 4, 327),
   (20, 16, 5, 327), (20, 16, 6, 327), (20, 16, 7, 327), (20, 16, 8, 327), (20, 16, 9, 327),
   (20, 16, 10, 327), (20, 16, 11, 327), (20, 16, 12, 327), (20, 16, 13, 327), (20, 16, 14, 327),
   (20, 16, 15, 197), (20, 17, 0, 206), (20, 17, 1, 206), (20, 17, 2, 206), (20, 17, 3, 206),
   (20, 17, 4, 206), (20, 17, 5, 206), (20, 17, 6, 206), (20, 17, 7, 206), (20, 17, 8, 206),
   (20, 17, 9, 206), (20, 17, 10, 206), (20, 17, 11, 206), (20, 17, 12, 206), (20, 17, 13, 206),
   (20, 17, 14, 206), (20, 17, 15, 160), (20, 17, 16, 71), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 71), (20, 18, 8, 71), (20, 18, 9, 69), (20, 18, 10, 65), (20, 18, 11, 61),
   (20, 18, 12, 55), (20, 18, 13, 48), (20, 18, 14, 38), (20, 18, 15, 23)]

theorem tableRppW_20_67_16_pass :
    ∀ e ∈ tableRppW_20_67_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((67 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 79/16`, `M = 2048`. -/
def tableRppW_20_79_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1331), (20, 4, 1, 1331), (20, 4, 2, 1331), (20, 4, 3, 1040),
   (20, 5, 0, 1330), (20, 5, 1, 1330), (20, 5, 2, 1330), (20, 5, 3, 1330), (20, 5, 4, 1075),
   (20, 6, 0, 1301), (20, 6, 1, 1301), (20, 6, 2, 1301), (20, 6, 3, 1301), (20, 6, 4, 1301),
   (20, 6, 5, 1074), (20, 7, 0, 1257), (20, 7, 1, 1257), (20, 7, 2, 1257), (20, 7, 3, 1257),
   (20, 7, 4, 1257), (20, 7, 5, 1257), (20, 7, 6, 1045), (20, 8, 0, 1198), (20, 8, 1, 1198),
   (20, 8, 2, 1198), (20, 8, 3, 1198), (20, 8, 4, 1198), (20, 8, 5, 1198), (20, 8, 6, 1198),
   (20, 8, 7, 1001), (20, 9, 0, 1121), (20, 9, 1, 1121), (20, 9, 2, 1121), (20, 9, 3, 1121),
   (20, 9, 4, 1121), (20, 9, 5, 1121), (20, 9, 6, 1121), (20, 9, 7, 1121), (20, 9, 8, 942),
   (20, 10, 0, 1030), (20, 10, 1, 1030), (20, 10, 2, 1030), (20, 10, 3, 1030), (20, 10, 4, 1030),
   (20, 10, 5, 1030), (20, 10, 6, 1030), (20, 10, 7, 1030), (20, 10, 8, 1030), (20, 10, 9, 865),
   (20, 11, 0, 926), (20, 11, 1, 926), (20, 11, 2, 926), (20, 11, 3, 926), (20, 11, 4, 926),
   (20, 11, 5, 926), (20, 11, 6, 926), (20, 11, 7, 926), (20, 11, 8, 926), (20, 11, 9, 926),
   (20, 11, 10, 774), (20, 12, 0, 814), (20, 12, 1, 814), (20, 12, 2, 814), (20, 12, 3, 814),
   (20, 12, 4, 814), (20, 12, 5, 814), (20, 12, 6, 814), (20, 12, 7, 814), (20, 12, 8, 814),
   (20, 12, 9, 814), (20, 12, 10, 814), (20, 12, 11, 670), (20, 13, 0, 694), (20, 13, 1, 694),
   (20, 13, 2, 694), (20, 13, 3, 694), (20, 13, 4, 694), (20, 13, 5, 694), (20, 13, 6, 694),
   (20, 13, 7, 694), (20, 13, 8, 694), (20, 13, 9, 694), (20, 13, 10, 694), (20, 13, 11, 694),
   (20, 13, 12, 558), (20, 14, 0, 570), (20, 14, 1, 570), (20, 14, 2, 570), (20, 14, 3, 570),
   (20, 14, 4, 570), (20, 14, 5, 570), (20, 14, 6, 570), (20, 14, 7, 570), (20, 14, 8, 570),
   (20, 14, 9, 570), (20, 14, 10, 570), (20, 14, 11, 570), (20, 14, 12, 570), (20, 14, 13, 438),
   (20, 15, 0, 443), (20, 15, 1, 443), (20, 15, 2, 443), (20, 15, 3, 443), (20, 15, 4, 443),
   (20, 15, 5, 443), (20, 15, 6, 443), (20, 15, 7, 443), (20, 15, 8, 443), (20, 15, 9, 443),
   (20, 15, 10, 443), (20, 15, 11, 443), (20, 15, 12, 443), (20, 15, 13, 443), (20, 15, 14, 314),
   (20, 16, 0, 318), (20, 16, 1, 318), (20, 16, 2, 318), (20, 16, 3, 318), (20, 16, 4, 318),
   (20, 16, 5, 318), (20, 16, 6, 318), (20, 16, 7, 318), (20, 16, 8, 318), (20, 16, 9, 318),
   (20, 16, 10, 318), (20, 16, 11, 318), (20, 16, 12, 318), (20, 16, 13, 318), (20, 16, 14, 318),
   (20, 16, 15, 187), (20, 17, 0, 200), (20, 17, 1, 200), (20, 17, 2, 200), (20, 17, 3, 200),
   (20, 17, 4, 200), (20, 17, 5, 200), (20, 17, 6, 200), (20, 17, 7, 200), (20, 17, 8, 200),
   (20, 17, 9, 200), (20, 17, 10, 200), (20, 17, 11, 200), (20, 17, 12, 200), (20, 17, 13, 200),
   (20, 17, 14, 200), (20, 17, 15, 153), (20, 17, 16, 62), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 71),
   (20, 18, 7, 70), (20, 18, 8, 67), (20, 18, 9, 64), (20, 18, 10, 61), (20, 18, 11, 57),
   (20, 18, 12, 51), (20, 18, 13, 43), (20, 18, 14, 33), (20, 18, 15, 18)]

theorem tableRppW_20_79_16_pass :
    ∀ e ∈ tableRppW_20_79_16, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((79 : ℚ) / 16) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 11/2`, `M = 2048`. -/
def tableRppW_20_11_2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1331), (20, 4, 1, 1331), (20, 4, 2, 1331), (20, 4, 3, 1040),
   (20, 5, 0, 1330), (20, 5, 1, 1330), (20, 5, 2, 1330), (20, 5, 3, 1330), (20, 5, 4, 1075),
   (20, 6, 0, 1300), (20, 6, 1, 1300), (20, 6, 2, 1300), (20, 6, 3, 1300), (20, 6, 4, 1300),
   (20, 6, 5, 1074), (20, 7, 0, 1249), (20, 7, 1, 1249), (20, 7, 2, 1249), (20, 7, 3, 1249),
   (20, 7, 4, 1249), (20, 7, 5, 1249), (20, 7, 6, 1044), (20, 8, 0, 1186), (20, 8, 1, 1186),
   (20, 8, 2, 1186), (20, 8, 3, 1186), (20, 8, 4, 1186), (20, 8, 5, 1186), (20, 8, 6, 1186),
   (20, 8, 7, 993), (20, 9, 0, 1110), (20, 9, 1, 1110), (20, 9, 2, 1110), (20, 9, 3, 1110),
   (20, 9, 4, 1110), (20, 9, 5, 1110), (20, 9, 6, 1110), (20, 9, 7, 1110), (20, 9, 8, 930),
   (20, 10, 0, 1019), (20, 10, 1, 1019), (20, 10, 2, 1019), (20, 10, 3, 1019), (20, 10, 4, 1019),
   (20, 10, 5, 1019), (20, 10, 6, 1019), (20, 10, 7, 1019), (20, 10, 8, 1019), (20, 10, 9, 854),
   (20, 11, 0, 916), (20, 11, 1, 916), (20, 11, 2, 916), (20, 11, 3, 916), (20, 11, 4, 916),
   (20, 11, 5, 916), (20, 11, 6, 916), (20, 11, 7, 916), (20, 11, 8, 916), (20, 11, 9, 916),
   (20, 11, 10, 763), (20, 12, 0, 804), (20, 12, 1, 804), (20, 12, 2, 804), (20, 12, 3, 804),
   (20, 12, 4, 804), (20, 12, 5, 804), (20, 12, 6, 804), (20, 12, 7, 804), (20, 12, 8, 804),
   (20, 12, 9, 804), (20, 12, 10, 804), (20, 12, 11, 660), (20, 13, 0, 686), (20, 13, 1, 686),
   (20, 13, 2, 686), (20, 13, 3, 686), (20, 13, 4, 686), (20, 13, 5, 686), (20, 13, 6, 686),
   (20, 13, 7, 686), (20, 13, 8, 686), (20, 13, 9, 686), (20, 13, 10, 686), (20, 13, 11, 686),
   (20, 13, 12, 548), (20, 14, 0, 562), (20, 14, 1, 562), (20, 14, 2, 562), (20, 14, 3, 562),
   (20, 14, 4, 562), (20, 14, 5, 562), (20, 14, 6, 562), (20, 14, 7, 562), (20, 14, 8, 562),
   (20, 14, 9, 562), (20, 14, 10, 562), (20, 14, 11, 562), (20, 14, 12, 562), (20, 14, 13, 430),
   (20, 15, 0, 437), (20, 15, 1, 437), (20, 15, 2, 437), (20, 15, 3, 437), (20, 15, 4, 437),
   (20, 15, 5, 437), (20, 15, 6, 437), (20, 15, 7, 437), (20, 15, 8, 437), (20, 15, 9, 437),
   (20, 15, 10, 437), (20, 15, 11, 437), (20, 15, 12, 437), (20, 15, 13, 437), (20, 15, 14, 306),
   (20, 16, 0, 313), (20, 16, 1, 313), (20, 16, 2, 313), (20, 16, 3, 313), (20, 16, 4, 313),
   (20, 16, 5, 313), (20, 16, 6, 313), (20, 16, 7, 313), (20, 16, 8, 313), (20, 16, 9, 313),
   (20, 16, 10, 313), (20, 16, 11, 313), (20, 16, 12, 313), (20, 16, 13, 313), (20, 16, 14, 313),
   (20, 16, 15, 181), (20, 17, 0, 196), (20, 17, 1, 196), (20, 17, 2, 196), (20, 17, 3, 196),
   (20, 17, 4, 196), (20, 17, 5, 196), (20, 17, 6, 196), (20, 17, 7, 196), (20, 17, 8, 196),
   (20, 17, 9, 196), (20, 17, 10, 196), (20, 17, 11, 196), (20, 17, 12, 196), (20, 17, 13, 196),
   (20, 17, 14, 196), (20, 17, 15, 149), (20, 17, 16, 57), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 71), (20, 18, 6, 69),
   (20, 18, 7, 67), (20, 18, 8, 65), (20, 18, 9, 62), (20, 18, 10, 58), (20, 18, 11, 54),
   (20, 18, 12, 48), (20, 18, 13, 41), (20, 18, 14, 30), (20, 18, 15, 15)]

theorem tableRppW_20_11_2_pass :
    ∀ e ∈ tableRppW_20_11_2, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((11 : ℚ) / 2) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 6/1`, `M = 2048`. -/
def tableRppW_20_6_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1331), (20, 4, 1, 1331), (20, 4, 2, 1331), (20, 4, 3, 1040),
   (20, 5, 0, 1330), (20, 5, 1, 1330), (20, 5, 2, 1330), (20, 5, 3, 1330), (20, 5, 4, 1075),
   (20, 6, 0, 1300), (20, 6, 1, 1300), (20, 6, 2, 1300), (20, 6, 3, 1300), (20, 6, 4, 1300),
   (20, 6, 5, 1074), (20, 7, 0, 1248), (20, 7, 1, 1248), (20, 7, 2, 1248), (20, 7, 3, 1248),
   (20, 7, 4, 1248), (20, 7, 5, 1248), (20, 7, 6, 1044), (20, 8, 0, 1179), (20, 8, 1, 1179),
   (20, 8, 2, 1179), (20, 8, 3, 1179), (20, 8, 4, 1179), (20, 8, 5, 1179), (20, 8, 6, 1179),
   (20, 8, 7, 992), (20, 9, 0, 1101), (20, 9, 1, 1101), (20, 9, 2, 1101), (20, 9, 3, 1101),
   (20, 9, 4, 1101), (20, 9, 5, 1101), (20, 9, 6, 1101), (20, 9, 7, 1101), (20, 9, 8, 923),
   (20, 10, 0, 1010), (20, 10, 1, 1010), (20, 10, 2, 1010), (20, 10, 3, 1010), (20, 10, 4, 1010),
   (20, 10, 5, 1010), (20, 10, 6, 1010), (20, 10, 7, 1010), (20, 10, 8, 1010), (20, 10, 9, 845),
   (20, 11, 0, 908), (20, 11, 1, 908), (20, 11, 2, 908), (20, 11, 3, 908), (20, 11, 4, 908),
   (20, 11, 5, 908), (20, 11, 6, 908), (20, 11, 7, 908), (20, 11, 8, 908), (20, 11, 9, 908),
   (20, 11, 10, 754), (20, 12, 0, 797), (20, 12, 1, 797), (20, 12, 2, 797), (20, 12, 3, 797),
   (20, 12, 4, 797), (20, 12, 5, 797), (20, 12, 6, 797), (20, 12, 7, 797), (20, 12, 8, 797),
   (20, 12, 9, 797), (20, 12, 10, 797), (20, 12, 11, 652), (20, 13, 0, 679), (20, 13, 1, 679),
   (20, 13, 2, 679), (20, 13, 3, 679), (20, 13, 4, 679), (20, 13, 5, 679), (20, 13, 6, 679),
   (20, 13, 7, 679), (20, 13, 8, 679), (20, 13, 9, 679), (20, 13, 10, 679), (20, 13, 11, 679),
   (20, 13, 12, 541), (20, 14, 0, 557), (20, 14, 1, 557), (20, 14, 2, 557), (20, 14, 3, 557),
   (20, 14, 4, 557), (20, 14, 5, 557), (20, 14, 6, 557), (20, 14, 7, 557), (20, 14, 8, 557),
   (20, 14, 9, 557), (20, 14, 10, 557), (20, 14, 11, 557), (20, 14, 12, 557), (20, 14, 13, 423),
   (20, 15, 0, 432), (20, 15, 1, 432), (20, 15, 2, 432), (20, 15, 3, 432), (20, 15, 4, 432),
   (20, 15, 5, 432), (20, 15, 6, 432), (20, 15, 7, 432), (20, 15, 8, 432), (20, 15, 9, 432),
   (20, 15, 10, 432), (20, 15, 11, 432), (20, 15, 12, 432), (20, 15, 13, 432), (20, 15, 14, 301),
   (20, 16, 0, 310), (20, 16, 1, 310), (20, 16, 2, 310), (20, 16, 3, 310), (20, 16, 4, 310),
   (20, 16, 5, 310), (20, 16, 6, 310), (20, 16, 7, 310), (20, 16, 8, 310), (20, 16, 9, 310),
   (20, 16, 10, 310), (20, 16, 11, 310), (20, 16, 12, 310), (20, 16, 13, 310), (20, 16, 14, 310),
   (20, 16, 15, 176), (20, 17, 0, 193), (20, 17, 1, 193), (20, 17, 2, 193), (20, 17, 3, 193),
   (20, 17, 4, 193), (20, 17, 5, 193), (20, 17, 6, 193), (20, 17, 7, 193), (20, 17, 8, 193),
   (20, 17, 9, 193), (20, 17, 10, 193), (20, 17, 11, 193), (20, 17, 12, 193), (20, 17, 13, 193),
   (20, 17, 14, 193), (20, 17, 15, 146), (20, 17, 16, 54), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 71), (20, 18, 3, 71), (20, 18, 4, 71), (20, 18, 5, 69), (20, 18, 6, 67),
   (20, 18, 7, 65), (20, 18, 8, 63), (20, 18, 9, 60), (20, 18, 10, 56), (20, 18, 11, 52),
   (20, 18, 12, 46), (20, 18, 13, 39), (20, 18, 14, 28), (20, 18, 15, 12)]

theorem tableRppW_20_6_1_pass :
    ∀ e ∈ tableRppW_20_6_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((6 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 7/1`, `M = 2048`. -/
def tableRppW_20_7_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1331), (20, 4, 1, 1331), (20, 4, 2, 1331), (20, 4, 3, 1040),
   (20, 5, 0, 1330), (20, 5, 1, 1330), (20, 5, 2, 1330), (20, 5, 3, 1330), (20, 5, 4, 1075),
   (20, 6, 0, 1300), (20, 6, 1, 1300), (20, 6, 2, 1300), (20, 6, 3, 1300), (20, 6, 4, 1300),
   (20, 6, 5, 1074), (20, 7, 0, 1248), (20, 7, 1, 1248), (20, 7, 2, 1248), (20, 7, 3, 1248),
   (20, 7, 4, 1248), (20, 7, 5, 1248), (20, 7, 6, 1044), (20, 8, 0, 1177), (20, 8, 1, 1177),
   (20, 8, 2, 1177), (20, 8, 3, 1177), (20, 8, 4, 1177), (20, 8, 5, 1177), (20, 8, 6, 1177),
   (20, 8, 7, 992), (20, 9, 0, 1092), (20, 9, 1, 1092), (20, 9, 2, 1092), (20, 9, 3, 1092),
   (20, 9, 4, 1092), (20, 9, 5, 1092), (20, 9, 6, 1092), (20, 9, 7, 1092), (20, 9, 8, 921),
   (20, 10, 0, 996), (20, 10, 1, 996), (20, 10, 2, 996), (20, 10, 3, 996), (20, 10, 4, 996),
   (20, 10, 5, 996), (20, 10, 6, 996), (20, 10, 7, 996), (20, 10, 8, 996), (20, 10, 9, 836),
   (20, 11, 0, 895), (20, 11, 1, 895), (20, 11, 2, 895), (20, 11, 3, 895), (20, 11, 4, 895),
   (20, 11, 5, 895), (20, 11, 6, 895), (20, 11, 7, 895), (20, 11, 8, 895), (20, 11, 9, 895),
   (20, 11, 10, 740), (20, 12, 0, 785), (20, 12, 1, 785), (20, 12, 2, 785), (20, 12, 3, 785),
   (20, 12, 4, 785), (20, 12, 5, 785), (20, 12, 6, 785), (20, 12, 7, 785), (20, 12, 8, 785),
   (20, 12, 9, 785), (20, 12, 10, 785), (20, 12, 11, 639), (20, 13, 0, 668), (20, 13, 1, 668),
   (20, 13, 2, 668), (20, 13, 3, 668), (20, 13, 4, 668), (20, 13, 5, 668), (20, 13, 6, 668),
   (20, 13, 7, 668), (20, 13, 8, 668), (20, 13, 9, 668), (20, 13, 10, 668), (20, 13, 11, 668),
   (20, 13, 12, 529), (20, 14, 0, 547), (20, 14, 1, 547), (20, 14, 2, 547), (20, 14, 3, 547),
   (20, 14, 4, 547), (20, 14, 5, 547), (20, 14, 6, 547), (20, 14, 7, 547), (20, 14, 8, 547),
   (20, 14, 9, 547), (20, 14, 10, 547), (20, 14, 11, 547), (20, 14, 12, 547), (20, 14, 13, 412),
   (20, 15, 0, 425), (20, 15, 1, 425), (20, 15, 2, 425), (20, 15, 3, 425), (20, 15, 4, 425),
   (20, 15, 5, 425), (20, 15, 6, 425), (20, 15, 7, 425), (20, 15, 8, 425), (20, 15, 9, 425),
   (20, 15, 10, 425), (20, 15, 11, 425), (20, 15, 12, 425), (20, 15, 13, 425), (20, 15, 14, 291),
   (20, 16, 0, 303), (20, 16, 1, 303), (20, 16, 2, 303), (20, 16, 3, 303), (20, 16, 4, 303),
   (20, 16, 5, 303), (20, 16, 6, 303), (20, 16, 7, 303), (20, 16, 8, 303), (20, 16, 9, 303),
   (20, 16, 10, 303), (20, 16, 11, 303), (20, 16, 12, 303), (20, 16, 13, 303), (20, 16, 14, 303),
   (20, 16, 15, 169), (20, 17, 0, 189), (20, 17, 1, 189), (20, 17, 2, 189), (20, 17, 3, 189),
   (20, 17, 4, 189), (20, 17, 5, 189), (20, 17, 6, 189), (20, 17, 7, 189), (20, 17, 8, 189),
   (20, 17, 9, 189), (20, 17, 10, 189), (20, 17, 11, 189), (20, 17, 12, 189), (20, 17, 13, 189),
   (20, 17, 14, 189), (20, 17, 15, 141), (20, 17, 16, 47), (20, 18, 0, 68), (20, 18, 1, 71),
   (20, 18, 2, 70), (20, 18, 3, 69), (20, 18, 4, 68), (20, 18, 5, 66), (20, 18, 6, 64),
   (20, 18, 7, 62), (20, 18, 8, 60), (20, 18, 9, 57), (20, 18, 10, 53), (20, 18, 11, 49),
   (20, 18, 12, 43), (20, 18, 13, 35), (20, 18, 14, 24), (20, 18, 15, 9)]

theorem tableRppW_20_7_1_pass :
    ∀ e ∈ tableRppW_20_7_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((7 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Maximal `RppAllOKWQ 256 2` shifts `(n, j, s, 256σ_max)` for `n = 20`, `W_hi = 10/1`, `M = 2048`. -/
def tableRppW_20_10_1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 477), (20, 2, 0, 1209), (20, 2, 1, 777), (20, 3, 0, 1296), (20, 3, 1, 1296),
   (20, 3, 2, 953), (20, 4, 0, 1331), (20, 4, 1, 1331), (20, 4, 2, 1331), (20, 4, 3, 1040),
   (20, 5, 0, 1330), (20, 5, 1, 1330), (20, 5, 2, 1330), (20, 5, 3, 1330), (20, 5, 4, 1075),
   (20, 6, 0, 1300), (20, 6, 1, 1300), (20, 6, 2, 1300), (20, 6, 3, 1300), (20, 6, 4, 1300),
   (20, 6, 5, 1074), (20, 7, 0, 1248), (20, 7, 1, 1248), (20, 7, 2, 1248), (20, 7, 3, 1248),
   (20, 7, 4, 1248), (20, 7, 5, 1248), (20, 7, 6, 1044), (20, 8, 0, 1177), (20, 8, 1, 1177),
   (20, 8, 2, 1177), (20, 8, 3, 1177), (20, 8, 4, 1177), (20, 8, 5, 1177), (20, 8, 6, 1177),
   (20, 8, 7, 992), (20, 9, 0, 1092), (20, 9, 1, 1092), (20, 9, 2, 1092), (20, 9, 3, 1092),
   (20, 9, 4, 1092), (20, 9, 5, 1092), (20, 9, 6, 1092), (20, 9, 7, 1092), (20, 9, 8, 921),
   (20, 10, 0, 995), (20, 10, 1, 995), (20, 10, 2, 995), (20, 10, 3, 995), (20, 10, 4, 995),
   (20, 10, 5, 995), (20, 10, 6, 995), (20, 10, 7, 995), (20, 10, 8, 995), (20, 10, 9, 836),
   (20, 11, 0, 888), (20, 11, 1, 888), (20, 11, 2, 888), (20, 11, 3, 888), (20, 11, 4, 888),
   (20, 11, 5, 888), (20, 11, 6, 888), (20, 11, 7, 888), (20, 11, 8, 888), (20, 11, 9, 888),
   (20, 11, 10, 739), (20, 12, 0, 775), (20, 12, 1, 775), (20, 12, 2, 775), (20, 12, 3, 775),
   (20, 12, 4, 775), (20, 12, 5, 775), (20, 12, 6, 775), (20, 12, 7, 775), (20, 12, 8, 775),
   (20, 12, 9, 775), (20, 12, 10, 775), (20, 12, 11, 632), (20, 13, 0, 656), (20, 13, 1, 656),
   (20, 13, 2, 656), (20, 13, 3, 656), (20, 13, 4, 656), (20, 13, 5, 656), (20, 13, 6, 656),
   (20, 13, 7, 656), (20, 13, 8, 656), (20, 13, 9, 656), (20, 13, 10, 656), (20, 13, 11, 656),
   (20, 13, 12, 519), (20, 14, 0, 535), (20, 14, 1, 535), (20, 14, 2, 535), (20, 14, 3, 535),
   (20, 14, 4, 535), (20, 14, 5, 535), (20, 14, 6, 535), (20, 14, 7, 535), (20, 14, 8, 535),
   (20, 14, 9, 535), (20, 14, 10, 535), (20, 14, 11, 535), (20, 14, 12, 535), (20, 14, 13, 400),
   (20, 15, 0, 412), (20, 15, 1, 412), (20, 15, 2, 412), (20, 15, 3, 412), (20, 15, 4, 412),
   (20, 15, 5, 412), (20, 15, 6, 412), (20, 15, 7, 412), (20, 15, 8, 412), (20, 15, 9, 412),
   (20, 15, 10, 412), (20, 15, 11, 412), (20, 15, 12, 412), (20, 15, 13, 412), (20, 15, 14, 279),
   (20, 16, 0, 293), (20, 16, 1, 293), (20, 16, 2, 293), (20, 16, 3, 293), (20, 16, 4, 293),
   (20, 16, 5, 293), (20, 16, 6, 293), (20, 16, 7, 293), (20, 16, 8, 293), (20, 16, 9, 293),
   (20, 16, 10, 293), (20, 16, 11, 293), (20, 16, 12, 293), (20, 16, 13, 293), (20, 16, 14, 293),
   (20, 16, 15, 156), (20, 17, 0, 181), (20, 17, 1, 181), (20, 17, 2, 181), (20, 17, 3, 181),
   (20, 17, 4, 181), (20, 17, 5, 181), (20, 17, 6, 181), (20, 17, 7, 181), (20, 17, 8, 181),
   (20, 17, 9, 181), (20, 17, 10, 181), (20, 17, 11, 181), (20, 17, 12, 181), (20, 17, 13, 181),
   (20, 17, 14, 181), (20, 17, 15, 132), (20, 17, 16, 37), (20, 18, 0, 68), (20, 18, 1, 67),
   (20, 18, 2, 66), (20, 18, 3, 65), (20, 18, 4, 64), (20, 18, 5, 62), (20, 18, 6, 60),
   (20, 18, 7, 58), (20, 18, 8, 55), (20, 18, 9, 52), (20, 18, 10, 48), (20, 18, 11, 44),
   (20, 18, 12, 38), (20, 18, 13, 30), (20, 18, 14, 19), (20, 18, 15, 3)]

theorem tableRppW_20_10_1_pass :
    ∀ e ∈ tableRppW_20_10_1, RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 ((10 : ℚ)) := by
  refine checkSliceFromCert_soundQ (by norm_num) certTableW_20_pass ?_
  decide +kernel

/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 20..20`, `M = 2048`). -/
def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (20, (39 : ℚ) / 16, tableRppW_20_39_16),
  (20, (45 : ℚ) / 16, tableRppW_20_45_16),
  (20, (49 : ℚ) / 16, tableRppW_20_49_16),
  (20, (51 : ℚ) / 16, tableRppW_20_51_16),
  (20, (13 : ℚ) / 4, tableRppW_20_13_4),
  (20, (53 : ℚ) / 16, tableRppW_20_53_16),
  (20, (27 : ℚ) / 8, tableRppW_20_27_8),
  (20, (55 : ℚ) / 16, tableRppW_20_55_16),
  (20, (7 : ℚ) / 2, tableRppW_20_7_2),
  (20, (29 : ℚ) / 8, tableRppW_20_29_8),
  (20, (61 : ℚ) / 16, tableRppW_20_61_16),
  (20, (31 : ℚ) / 8, tableRppW_20_31_8),
  (20, (4 : ℚ), tableRppW_20_4_1),
  (20, (67 : ℚ) / 16, tableRppW_20_67_16),
  (20, (79 : ℚ) / 16, tableRppW_20_79_16),
  (20, (11 : ℚ) / 2, tableRppW_20_11_2),
  (20, (6 : ℚ), tableRppW_20_6_1),
  (20, (7 : ℚ), tableRppW_20_7_1),
  (20, (10 : ℚ), tableRppW_20_10_1)
]

/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKWQ 256 2`. -/
theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableRppW_20_39_16_pass e he
  · exact tableRppW_20_45_16_pass e he
  · exact tableRppW_20_49_16_pass e he
  · exact tableRppW_20_51_16_pass e he
  · exact tableRppW_20_13_4_pass e he
  · exact tableRppW_20_53_16_pass e he
  · exact tableRppW_20_27_8_pass e he
  · exact tableRppW_20_55_16_pass e he
  · exact tableRppW_20_7_2_pass e he
  · exact tableRppW_20_29_8_pass e he
  · exact tableRppW_20_61_16_pass e he
  · exact tableRppW_20_31_8_pass e he
  · exact tableRppW_20_4_1_pass e he
  · exact tableRppW_20_67_16_pass e he
  · exact tableRppW_20_79_16_pass e he
  · exact tableRppW_20_11_2_pass e he
  · exact tableRppW_20_6_1_pass e he
  · exact tableRppW_20_7_1_pass e he
  · exact tableRppW_20_10_1_pass e he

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

end LonelyRunner.BudgetTablesW20
