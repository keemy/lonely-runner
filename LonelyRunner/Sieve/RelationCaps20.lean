module

public import LonelyRunner.Sieve.RelationCapsCore

@[expose] public section

namespace LonelyRunner.RelationCaps

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding

section VerifiedCaps_20

theorem scCap20_r4_ok : checkCapRowRange 20 4 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r5_ok : checkCapRowRange 20 5 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r6_ok : checkCapRowRange 20 6 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r7_ok : checkCapRowRange 20 7 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r8_ok : checkCapRowRange 20 8 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r9_ok : checkCapRowRange 20 9 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r10_ok : checkCapRowRange 20 10 12008 1000 scCap20 = true := by decide +kernel
theorem scCap20_r11_ok : checkCapRowRange 20 11 12008 1000 scCap20 = true := by decide +kernel

theorem checkProfileSC_scCap20 {r a : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 20) :
    checkProfileSC r a (scCap20 r a) 12008 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap20_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r9_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r10_ok hra han
  · exact checkProfileSC_of_rowRange scCap20_r11_ok hra han

/-- Unconditional Gram-determinant bound at `n = 20` for any greedy basis of rank `r ∈ 4..11`
and full support `a ∈ r+1..20`. -/
theorem rankR_det_le_scCap20 {a r : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 20)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 20 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCap20 r a : ℝ) :=
  rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap20 hr4 hr11 hra han)
    (by have h := rieszDelta_twenty_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

end VerifiedCaps_20

end LonelyRunner.RelationCaps
