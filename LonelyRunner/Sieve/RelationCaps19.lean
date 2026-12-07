module

public import LonelyRunner.Sieve.RelationCapsCore

@[expose] public section

namespace LonelyRunner.RelationCaps

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding

section VerifiedCaps_19

theorem scCap19_r4_ok : checkCapRowRange 19 4 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r5_ok : checkCapRowRange 19 5 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r6_ok : checkCapRowRange 19 6 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r7_ok : checkCapRowRange 19 7 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r8_ok : checkCapRowRange 19 8 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r9_ok : checkCapRowRange 19 9 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r10_ok : checkCapRowRange 19 10 10431 1000 scCap19 = true := by decide +kernel
theorem scCap19_r11_ok : checkCapRowRange 19 11 10431 1000 scCap19 = true := by decide +kernel

theorem checkProfileSC_scCap19 {r a : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 19) :
    checkProfileSC r a (scCap19 r a) 10431 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSC_of_rowRange scCap19_r4_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r5_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r6_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r7_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r8_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r9_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r10_ok hra han
  · exact checkProfileSC_of_rowRange scCap19_r11_ok hra han

/-- Unconditional Gram-determinant bound at `n = 19` for any greedy basis of rank `r ∈ 4..11`
and full support `a ∈ r+1..19`. -/
theorem rankR_det_le_scCap19 {a r : ℕ} (hr4 : 4 ≤ r) (hr11 : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 19)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 19 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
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
      (gramMat (fun k => vecR (b k))).det ≤ (scCap19 r a : ℝ) :=
  rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)
    (checkProfileSC_scCap19 hr4 hr11 hra han)
    (by have h := rieszDelta_nineteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

end VerifiedCaps_19

end LonelyRunner.RelationCaps
