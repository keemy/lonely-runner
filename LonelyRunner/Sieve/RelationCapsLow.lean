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
  | 3 => lookupCap a [(4, 27), (5, 45), (6, 45), (7, 63), (8, 63), (9, 71), (10, 71), (11, 77), (12, 77), (13, 80)]
  | 4 => lookupCap a [(5, 135), (6, 253), (7, 381), (8, 441), (9, 567), (10, 729), (11, 891), (12, 999), (13, 1053)]
  | 5 => lookupCap a [(6, 1875), (7, 2667), (8, 3963), (9, 6115), (10, 6561), (11, 8019), (12, 10981), (13, 13609)]
  | 6 => lookupCap a [(7, 16952), (8, 27910), (9, 73429), (10, 73429), (11, 101500), (12, 131769), (13, 153954)]
  | 7 => lookupCap a [(8, 196186), (9, 660861), (10, 660861), (11, 1180090), (12, 2464727), (13, 2464727)]
  | 8 => lookupCap a [(9, 4655428), (10, 5947748), (11, 12980984), (12, 33046166), (13, 39054560)]
  | 9 => lookupCap a [(10, 53529732), (11, 117234448), (12, 363507819), (13, 429600150)]
  | _ => 0

def scCap14 (r a : ℕ) : ℕ :=
  match r with
  | 3 => lookupCap a [(4, 27), (5, 45), (6, 45), (7, 45), (8, 45), (9, 45), (10, 45), (11, 45), (12, 0), (13, 0), (14, 0)]
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 381), (8, 381), (9, 463), (10, 463), (11, 495), (12, 495), (13, 585), (14, 585)]
  | 5 => lookupCap a [(6, 1280), (7, 2667), (8, 2831), (9, 5137), (10, 5768), (11, 5768), (12, 5768), (13, 6435), (14, 7605)]
  | 6 => lookupCap a [(7, 16952), (8, 21609), (9, 56178), (10, 73429), (11, 73429), (12, 77105), (13, 80877), (14, 98865)]
  | 7 => lookupCap a [(8, 166825), (9, 517270), (10, 660861), (11, 841901), (12, 1180090), (13, 1197248), (14, 1285245)]
  | 8 => lookupCap a [(9, 4655428), (10, 5947748), (11, 9260904), (12, 27163265), (13, 27163265), (14, 33046166)]
  | 9 => lookupCap a [(10, 53529732), (11, 83348129), (12, 298795913), (13, 363507819), (14, 454412005)]
  | _ => 0

def scCap15 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 283), (8, 365), (9, 365), (10, 365), (11, 365), (12, 365), (13, 365), (14, 365), (15, 365)]
  | 5 => lookupCap a [(6, 1280), (7, 2667), (8, 2667), (9, 3963), (10, 3963), (11, 4191), (12, 4191), (13, 4745), (14, 4745), (15, 5475)]
  | 6 => lookupCap a [(7, 13528), (8, 18666), (9, 43119), (10, 73429), (11, 73429), (12, 73429), (13, 73429), (14, 73429), (15, 73429)]
  | 7 => lookupCap a [(8, 130658), (9, 395505), (10, 660861), (11, 807719), (12, 1180090), (13, 1180090), (14, 1180090), (15, 1180090)]
  | 8 => lookupCap a [(9, 3637695), (10, 5947748), (11, 7269470), (12, 27163265), (13, 27163265), (14, 27163265), (15, 27163265)]
  | 9 => lookupCap a [(10, 53529732), (11, 68193924), (12, 298795913), (13, 353122442), (14, 441481398), (15, 441481398)]
  | _ => 0

def scCap16 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 169), (7, 253), (8, 283), (9, 283), (10, 283), (11, 283), (12, 283), (13, 283), (14, 283), (15, 283), (16, 283)]
  | 5 => lookupCap a [(6, 1125), (7, 1933), (8, 2667), (9, 2831), (10, 3285), (11, 3285), (12, 3285), (13, 3675), (14, 3675), (15, 4240), (16, 4240)]
  | 6 => lookupCap a [(7, 13528), (8, 18666), (9, 36220), (10, 73429), (11, 73429), (12, 73429), (13, 73429), (14, 73429), (15, 73429), (16, 73429)]
  | 7 => lookupCap a [(8, 130658), (9, 325975), (10, 660861), (11, 807719), (12, 807719), (13, 954577), (14, 954577), (15, 1101435), (16, 1101435)]
  | 8 => lookupCap a [(9, 2780140), (10, 5947748), (11, 7269470), (12, 27163265), (13, 27163265), (14, 27163265), (15, 27163265), (16, 27163265)]
  | 9 => lookupCap a [(10, 53529732), (11, 65425228), (12, 298795913), (13, 353122442), (14, 363507819), (15, 407448972), (16, 407448972)]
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
