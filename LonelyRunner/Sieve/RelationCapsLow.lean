module

public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.RelationRankLow

@[expose] public section

/-!
# Lower-`k` Profile-Level SC/SCP Gram-Determinant Caps (`n = 13..16`, `k = 14..17`)

Generated deterministically by `tools/wbounds` (`lr-wbounds sc-caps`), reusing
`LonelyRunner.RelationCaps.checkCapRowRange` / `rankR_det_le_of_checkProfileSC`
and `rieszDelta_{thirteen..sixteen}_ge`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `native_decide`, and zero warnings.
-/

namespace LonelyRunner.RelationCapsLow

open scoped BigOperators Matrix
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps

def scCap13 (r a : ℕ) : ℕ :=
  match r with
  | 3 => lookupCap a [(4, 27), (5, 45), (6, 45), (7, 63), (8, 63), (9, 81), (10, 81), (11, 81), (12, 81), (13, 81)]
  | 4 => lookupCap a [(5, 135), (6, 375), (7, 525), (8, 441), (9, 567), (10, 729), (11, 891), (12, 1089), (13, 1053)]
  | 5 => lookupCap a [(6, 1875), (7, 3125), (8, 4375), (9, 6125), (10, 6561), (11, 8019), (12, 11979), (13, 14157)]
  | 6 => lookupCap a [(7, 21875), (8, 30625), (9, 77175), (10, 77175), (11, 101871), (12, 131769), (13, 155727)]
  | 7 => lookupCap a [(8, 214375), (9, 756315), (10, 694575), (11, 2066715), (12, 2657205), (13, 2657205)]
  | 8 => lookupCap a [(9, 5294205), (10, 6251175), (11, 22733865), (12, 33480783), (13, 40920957)]
  | 9 => lookupCap a [(10, 56260575), (11, 204604785), (12, 368288613), (13, 435250179)]
  | _ => 0

def scCap14 (r a : ℕ) : ℕ :=
  match r with
  | 3 => lookupCap a [(4, 27), (5, 45), (6, 45), (7, 45), (8, 45), (9, 45), (10, 45), (11, 45), (12, 0), (13, 0), (14, 0)]
  | 4 => lookupCap a [(5, 135), (6, 375), (7, 625), (8, 441), (9, 525), (10, 525), (11, 495), (12, 495), (13, 585), (14, 585)]
  | 5 => lookupCap a [(6, 1875), (7, 3125), (8, 3675), (9, 5145), (10, 6075), (11, 5775), (12, 5775), (13, 6435), (14, 7605)]
  | 6 => lookupCap a [(7, 21875), (8, 25725), (9, 84035), (10, 77175), (11, 76545), (12, 77175), (13, 81081), (14, 98865)]
  | 7 => lookupCap a [(8, 180075), (9, 756315), (10, 694575), (11, 1188495), (12, 1188495), (13, 1240029), (14, 1355211)]
  | 8 => lookupCap a [(9, 5294205), (10, 6251175), (11, 13640319), (12, 33480783), (13, 33480783), (14, 33480783)]
  | 9 => lookupCap a [(10, 56260575), (11, 122762871), (12, 301327047), (13, 435250179), (14, 682050985)]
  | _ => 0

def scCap15 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 375), (7, 315), (8, 375), (9, 375), (10, 375), (11, 375), (12, 375), (13, 375), (14, 375), (15, 375)]
  | 5 => lookupCap a [(6, 1875), (7, 3125), (8, 3087), (9, 3969), (10, 3969), (11, 4375), (12, 4375), (13, 4851), (14, 4851), (15, 5625)]
  | 6 => lookupCap a [(7, 21875), (8, 21609), (9, 84035), (10, 84035), (11, 84035), (12, 75625), (13, 75625), (14, 74529), (15, 84375)]
  | 7 => lookupCap a [(8, 151263), (9, 756315), (10, 756315), (11, 1240029), (12, 1240029), (13, 1240029), (14, 1240029), (15, 1188495)]
  | 8 => lookupCap a [(9, 5294205), (10, 6806835), (11, 13640319), (12, 33480783), (13, 33480783), (14, 33480783), (15, 33480783)]
  | 9 => lookupCap a [(10, 61261515), (11, 122762871), (12, 301327047), (13, 368288613), (14, 450130527), (15, 450130527)]
  | _ => 0

def scCap16 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 375), (7, 315), (8, 315), (9, 315), (10, 315), (11, 297), (12, 297), (13, 297), (14, 297), (15, 297), (16, 297)]
  | 5 => lookupCap a [(6, 1875), (7, 2625), (8, 3087), (9, 2835), (10, 3375), (11, 3375), (12, 3375), (13, 3969), (14, 4563), (15, 5265), (16, 5265)]
  | 6 => lookupCap a [(7, 15625), (8, 21609), (9, 84035), (10, 84035), (11, 84035), (12, 84035), (13, 84035), (14, 84035), (15, 78975), (16, 91125)]
  | 7 => lookupCap a [(8, 151263), (9, 756315), (10, 756315), (11, 820125), (12, 820125), (13, 964467), (14, 964467), (15, 1260525), (16, 1366875)]
  | 8 => lookupCap a [(9, 5294205), (10, 6806835), (11, 9529569), (12, 33480783), (13, 33480783), (14, 33480783), (15, 33480783), (16, 33480783)]
  | 9 => lookupCap a [(10, 61261515), (11, 85766121), (12, 301327047), (13, 368288613), (14, 409230591), (15, 409230591), (16, 409230591)]
  | _ => 0

theorem scCap13_r3_ok : checkCapRowRange 13 3 3097 1000 scCap13 = true := by decide +kernel
theorem scCap13_r4_ok : checkCapRowRange 13 4 3097 1000 scCap13 = true := by decide +kernel
theorem scCap13_r5_ok : checkCapRowRange 13 5 3097 1000 scCap13 = true := by decide +kernel
theorem scCap13_r6_ok : checkCapRowRange 13 6 3097 1000 scCap13 = true := by decide +kernel
theorem scCap13_r7_ok : checkCapRowRange 13 7 3097 1000 scCap13 = true := by decide +kernel
theorem scCap13_r8_ok : checkCapRowRange 13 8 3097 1000 scCap13 = true := by decide +kernel
theorem scCap13_r9_ok : checkCapRowRange 13 9 3097 1000 scCap13 = true := by decide +kernel

theorem checkProfileSC_scCap13 {r a : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 13) :
    checkProfileSC r a (scCap13 r a) 3097 1000 = true := by
  have hcases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap13_r3_ok hra han
  · exact checkProfileSC_of_rowRange scCap13_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap13_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap13_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap13_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap13_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap13_r9_ok hra han

/-- Unconditional Gram-determinant bound at `n = 13` for any greedy basis of rank `r ∈ 3..9` and support `a ∈ r+1..13`. -/
theorem rankR_det_le_scCap13 {a r : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 13)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 13 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCap13 r a : ℝ) := by
  exact rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap13 hrlo hrhi hra han)
    (by have h := rieszDelta_thirteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

theorem scCap14_r3_ok : checkCapRowRange 14 3 4066 1000 scCap14 = true := by decide +kernel
theorem scCap14_r4_ok : checkCapRowRange 14 4 4066 1000 scCap14 = true := by decide +kernel
theorem scCap14_r5_ok : checkCapRowRange 14 5 4066 1000 scCap14 = true := by decide +kernel
theorem scCap14_r6_ok : checkCapRowRange 14 6 4066 1000 scCap14 = true := by decide +kernel
theorem scCap14_r7_ok : checkCapRowRange 14 7 4066 1000 scCap14 = true := by decide +kernel
theorem scCap14_r8_ok : checkCapRowRange 14 8 4066 1000 scCap14 = true := by decide +kernel
theorem scCap14_r9_ok : checkCapRowRange 14 9 4066 1000 scCap14 = true := by decide +kernel

theorem checkProfileSC_scCap14 {r a : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 14) :
    checkProfileSC r a (scCap14 r a) 4066 1000 = true := by
  have hcases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap14_r3_ok hra han
  · exact checkProfileSC_of_rowRange scCap14_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap14_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap14_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap14_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap14_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap14_r9_ok hra han

/-- Unconditional Gram-determinant bound at `n = 14` for any greedy basis of rank `r ∈ 3..9` and support `a ∈ r+1..14`. -/
theorem rankR_det_le_scCap14 {a r : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 14)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 14 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCap14 r a : ℝ) := by
  exact rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap14 hrlo hrhi hra han)
    (by have h := rieszDelta_fourteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

theorem scCap15_r4_ok : checkCapRowRange 15 4 5137 1000 scCap15 = true := by decide +kernel
theorem scCap15_r5_ok : checkCapRowRange 15 5 5137 1000 scCap15 = true := by decide +kernel
theorem scCap15_r6_ok : checkCapRowRange 15 6 5137 1000 scCap15 = true := by decide +kernel
theorem scCap15_r7_ok : checkCapRowRange 15 7 5137 1000 scCap15 = true := by decide +kernel
theorem scCap15_r8_ok : checkCapRowRange 15 8 5137 1000 scCap15 = true := by decide +kernel
theorem scCap15_r9_ok : checkCapRowRange 15 9 5137 1000 scCap15 = true := by decide +kernel

theorem checkProfileSC_scCap15 {r a : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 15) :
    checkProfileSC r a (scCap15 r a) 5137 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap15_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap15_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap15_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap15_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap15_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap15_r9_ok hra han

/-- Unconditional Gram-determinant bound at `n = 15` for any greedy basis of rank `r ∈ 4..9` and support `a ∈ r+1..15`. -/
theorem rankR_det_le_scCap15 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 15)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 15 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCap15 r a : ℝ) := by
  exact rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap15 hrlo hrhi hra han)
    (by have h := rieszDelta_fifteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

theorem scCap16_r4_ok : checkCapRowRange 16 4 6308 1000 scCap16 = true := by decide +kernel
theorem scCap16_r5_ok : checkCapRowRange 16 5 6308 1000 scCap16 = true := by decide +kernel
theorem scCap16_r6_ok : checkCapRowRange 16 6 6308 1000 scCap16 = true := by decide +kernel
theorem scCap16_r7_ok : checkCapRowRange 16 7 6308 1000 scCap16 = true := by decide +kernel
theorem scCap16_r8_ok : checkCapRowRange 16 8 6308 1000 scCap16 = true := by decide +kernel
theorem scCap16_r9_ok : checkCapRowRange 16 9 6308 1000 scCap16 = true := by decide +kernel

theorem checkProfileSC_scCap16 {r a : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 16) :
    checkProfileSC r a (scCap16 r a) 6308 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap16_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap16_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap16_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap16_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap16_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap16_r9_ok hra han

/-- Unconditional Gram-determinant bound at `n = 16` for any greedy basis of rank `r ∈ 4..9` and support `a ∈ r+1..16`. -/
theorem rankR_det_le_scCap16 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 16)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 16 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCap16 r a : ℝ) := by
  exact rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap16 hrlo hrhi hra han)
    (by have h := rieszDelta_sixteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

end LonelyRunner.RelationCapsLow
