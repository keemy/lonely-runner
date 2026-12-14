module

public import LonelyRunner.Sieve.SpecConeV5Shards.Anchors_17
public import LonelyRunner.Sieve.SpecConeV5Shards.G3Shards

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-! # Pure-Kernel `SpecConeV5` `r = 6, 7` Cell Certificates (`n = 17`, `k = 18`) -/

def certsV5_17_6_13 : ProfileV3CertsExt := [
  ([3, 3, 5, 7, 9, 13], .branchA [(7, 14, [.active 0 0 [⟨11, 10056, false, 67, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 7, 13], .branchA [(7, 19, [.active 0 0 [⟨13, 12064, false, 76, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 11, 11], .branchA [(7, 15, [.active 0 0 [⟨11, 9250, false, 86, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([5, 7, 7, 7, 7, 7], .branchA [(7, 60, [.infeasLow 0 352 276 100, .active 352 1000 [⟨21, 14434, false, 188, 0, 100⟩, ⟨33, 31734, false, 125, 0, 100⟩, ⟨35, 34164, false, 116, 0, 100⟩] [⟨19, 14096, 1, 251, 0, 100⟩, ⟨21, 16882, 1, 227, 0, 100⟩, ⟨33, 31899, 0, 129, 26, 100⟩, ⟨35, 34307, 0, 119, 24, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨19, 14646, false, 271, 148, 100⟩, ⟨21, 17088, false, 232, 109, 100⟩, ⟨33, 31735, false, 125, 2, 100⟩, ⟨35, 34164, false, 116, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
def verifV5_17_6_13 : List (List ℕ) := [[3, 3, 5, 7, 11, 13]]
theorem scCapV5_17_6_13_ok : checkProfileSCConeV5Ultra 6 13 32000 7581 1000 certsV5_17_6_13 (fun s => verifV5_17_6_13.any (· == s)) = true := by decide +kernel
private lemma gRefV5_17_6_13 : ∀ s : List ℕ, verifV5_17_6_13.any (· == s) = true → s.prod ≤ 4 * 32000 ∧ ProfileRefuted 13 32000 7581 1000 s := by
  intro s hs
  simp only [verifV5_17_6_13, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  subst hk
  exact gram3_refuted (by omega) g3v5_0_ok

def certsV5_17_6_14 : ProfileV3CertsExt := [
  ([3, 5, 5, 5, 13, 13], .branchA [(5, 13, [.active 0 0 [⟨13, 11477, false, 149, 0, 100⟩, ⟨15, 14306, false, 118, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])])
]
def verifV5_17_6_14 : List (List ℕ) := [[3, 3, 5, 7, 13, 13]]
theorem scCapV5_17_6_14_ok : checkProfileSCConeV5Ultra 6 14 35000 7581 1000 certsV5_17_6_14 (fun s => verifV5_17_6_14.any (· == s)) = true := by decide +kernel
private lemma gRefV5_17_6_14 : ∀ s : List ℕ, verifV5_17_6_14.any (· == s) = true → s.prod ≤ 4 * 35000 ∧ ProfileRefuted 14 35000 7581 1000 s := by
  intro s hs
  simp only [verifV5_17_6_14, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  subst hk
  exact gram3_refuted (by omega) g3v5_1_ok

def scCapV5_17_r67 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 13 => 32000
  | 6, 14 => 35000
  | r, a => (a - 1 + a % 2) ^ r

private lemma rankR_det_hadamard_v5_17 {a r : ℕ} (_hra : r + 1 ≤ a)
    {v : Fin a → ℕ} {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k))) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) = Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (((a - 1 + a % 2) ^ r : ℕ) : ℝ) := by
  refine ⟨h, linearIndependent_real_of_rat hh_li, fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2, rfl, ?_⟩
  have hle : ∀ k : Fin r, normSq (vecR (h k)) ≤ ((a - 1 + a % 2 : ℕ) : ℝ) := fun k => by
    have hk := hh_O k
    rw [normSq_vecR_eq_intNormSq, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hk).1).1]
    have hcard : l1Weight (h k) ≤ a := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hk).1).1)]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hodd := (Finset.mem_filter.mp hk).2
    have hle_odd : l1Weight (h k) ≤ a - 1 + a % 2 := by
      obtain ⟨m, hm⟩ := hodd; omega
    exact_mod_cast hle_odd
  have hdet := gramMat_det_le_prod_normSq (fun k => vecR (h k))
  have hprod : ∏ k : Fin r, normSq (vecR (h k)) ≤ ((a - 1 + a % 2 : ℕ) : ℝ) ^ r := by
    calc ∏ k : Fin r, normSq (vecR (h k)) ≤ ∏ _k : Fin r, ((a - 1 + a % 2 : ℕ) : ℝ) :=
          prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hle k)
      _ = ((a - 1 + a % 2 : ℕ) : ℝ) ^ r := by simp
  exact_mod_cast le_trans hdet hprod

theorem scCapV5_17_r67_sound_range : HasCapSoundRange 17 6 7 scCapV5_17_r67 := by
  have hδ_lo : (7581 : ℝ) / (1000 : ℝ) ≤ rieszDelta 17 := by
    have h := rieszDelta_seventeen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 17 ≤ ((7583 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_seventeen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5_17_r67 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 ∨ r = 7 := by omega
  rcases hrc with rfl | rfl
  ·
    by_cases ha13 : a = 13
    · subst ha13
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_17_6_13_ok) gRefV5_17_6_13 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha14 : a = 14
    · subst ha14
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_17_6_14_ok) gRefV5_17_6_14 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    have hfb : scCapV5_17_r67 6 a = (a - 1 + a % 2) ^ 6 := by
      unfold scCapV5_17_r67; split <;> first | rfl | omega
    rw [hfb]; exact rankR_det_hadamard_v5_17 hra hh_O hh_li
  ·
    have hfb : scCapV5_17_r67 7 a = (a - 1 + a % 2) ^ 7 := by
      unfold scCapV5_17_r67; split <;> first | rfl | omega
    rw [hfb]; exact rankR_det_hadamard_v5_17 hra hh_O hh_li

end LonelyRunner.RelationCapsSpecConeV5
