module

public import LonelyRunner.Sieve.SpecConeV5Shards.Anchors_19
public import LonelyRunner.Sieve.SpecConeV5Shards.G3Shards
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_00
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_01
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_02
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_03
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_04
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_05
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_06
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_07
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_14
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_15

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-! # Pure-Kernel `SpecConeV5` `r = 6, 7` Cell Certificates (`n = 19`, `k = 20`) -/

def certsV5_19_6_13 : ProfileV3CertsExt := [
  ([3, 5, 5, 5, 11, 11], .branchA [(5, 15, [.active 0 0 [⟨13, 11077, false, 167, 0, 100⟩, ⟨15, 13950, false, 136, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 27, [.active 0 0 [⟨13, 9585, false, 129, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.infeasLow 0 408 218 100, .active 408 1000 [⟨19, 14461, false, 164, 0, 100⟩, ⟨21, 17818, false, 149, 0, 100⟩] [⟨17, 12801, 1, 214, 0, 100⟩, ⟨19, 15675, 1, 186, 0, 100⟩, ⟨21, 18387, 1, 161, 0, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 13045, false, 220, 105, 100⟩, ⟨19, 15655, false, 184, 69, 100⟩, ⟨21, 18264, false, 157, 42, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.active 0 0 [⟨17, 13333, false, 144, 0, 100⟩, ⟨19, 16690, false, 127, 0, 100⟩, ⟨21, 19640, false, 110, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_19_6_13 : List (List ℕ) := [[3, 3, 3, 7, 11, 13], [3, 3, 7, 7, 7, 13]]
theorem scCapV5_19_6_13_ok : checkProfileSCConeV5Ultra 6 13 23737 10431 1000 certsV5_19_6_13 (fun s => verifV5_19_6_13.any (· == s)) = true := by decide +kernel
private lemma gRefV5_19_6_13 : ∀ s : List ℕ, verifV5_19_6_13.any (· == s) = true → s.prod ≤ 4 * 23737 ∧ ProfileRefuted 13 23737 10431 1000 s := by
  intro s hs
  simp only [verifV5_19_6_13, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl
  · exact gram3_refuted (by omega) g3v5_3_ok
  · exact g5Any_refuted (by omega) anchorsV5_19_ok (by decide +kernel)

def certsV5_19_6_14 : ProfileV3CertsExt := [
  ([3, 5, 5, 5, 11, 11], .branchA [(5, 15, [.active 0 0 [⟨13, 11077, false, 167, 0, 100⟩, ⟨15, 13950, false, 136, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 27, [.active 0 0 [⟨13, 9585, false, 129, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.infeasLow 0 408 218 100, .active 408 1000 [⟨19, 14461, false, 164, 0, 100⟩, ⟨21, 17818, false, 149, 0, 100⟩] [⟨17, 12801, 1, 214, 0, 100⟩, ⟨19, 15675, 1, 186, 0, 100⟩, ⟨21, 18387, 1, 161, 0, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 13045, false, 220, 105, 100⟩, ⟨19, 15655, false, 184, 69, 100⟩, ⟨21, 18264, false, 157, 42, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.active 0 0 [⟨17, 13333, false, 144, 0, 100⟩, ⟨19, 16690, false, 127, 0, 100⟩, ⟨21, 19640, false, 110, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_19_6_14 : List (List ℕ) := [[3, 3, 5, 5, 13, 13], [3, 3, 3, 7, 11, 13], [3, 3, 7, 7, 7, 13]]
theorem scCapV5_19_6_14_ok : checkProfileSCConeV5Ultra 6 14 23737 10431 1000 certsV5_19_6_14 (fun s => verifV5_19_6_14.any (· == s)) = true := by decide +kernel
private lemma gRefV5_19_6_14 : ∀ s : List ℕ, verifV5_19_6_14.any (· == s) = true → s.prod ≤ 4 * 23737 ∧ ProfileRefuted 14 23737 10431 1000 s := by
  intro s hs
  simp only [verifV5_19_6_14, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_5_ok
  · exact gram3_refuted (by omega) g3v5_4_ok
  · exact g5Any_refuted (by omega) anchorsV5_19_ok (by decide +kernel)

def certsV5_19_6_15 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 13], .branchA [(7, 30, [.active 0 0 [⟨13, 9029, false, 137, 0, 100⟩, ⟨17, 16388, false, 87, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 27, [.active 0 0 [⟨13, 12291, false, 71, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_19_6_15 : List (List ℕ) := [[3, 3, 3, 7, 13, 15], [3, 3, 5, 5, 13, 15], [3, 3, 3, 7, 11, 15], [3, 3, 7, 7, 7, 15], [3, 3, 3, 7, 13, 13], [3, 3, 5, 5, 13, 13]]
theorem scCapV5_19_6_15_ok : checkProfileSCConeV5Ultra 6 15 27389 10431 1000 certsV5_19_6_15 (fun s => verifV5_19_6_15.any (· == s)) = true := by decide +kernel
private lemma gRefV5_19_6_15 : ∀ s : List ℕ, verifV5_19_6_15.any (· == s) = true → s.prod ≤ 4 * 27389 ∧ ProfileRefuted 15 27389 10431 1000 s := by
  intro s hs
  simp only [verifV5_19_6_15, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram3_refuted (by omega) g3v5_5_ok
  · exact gram4_refuted (by omega) g4v5_6_ok
  · exact gram3_refuted (by omega) g3v5_6_ok
  · exact g5Any_refuted (by omega) anchorsV5_19_ok (by decide +kernel)
  · exact gram3_refuted (by omega) g3v5_7_ok
  · exact gram4_refuted (by omega) g4v5_7_ok

def certsV5_19_6_16 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 13], .branchA [(7, 30, [.active 0 0 [⟨13, 9029, false, 137, 0, 100⟩, ⟨17, 16388, false, 87, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 27, [.active 0 0 [⟨13, 12291, false, 71, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_19_6_16 : List (List ℕ) := [[3, 3, 5, 5, 15, 15], [3, 3, 3, 5, 15, 15], [3, 3, 3, 7, 13, 15], [3, 3, 5, 5, 13, 15], [3, 3, 3, 7, 11, 15], [3, 3, 7, 7, 7, 15], [3, 3, 3, 7, 13, 13], [3, 3, 5, 5, 13, 13]]
theorem scCapV5_19_6_16_ok : checkProfileSCConeV5Ultra 6 16 27389 10431 1000 certsV5_19_6_16 (fun s => verifV5_19_6_16.any (· == s)) = true := by decide +kernel
private lemma gRefV5_19_6_16 : ∀ s : List ℕ, verifV5_19_6_16.any (· == s) = true → s.prod ≤ 4 * 27389 ∧ ProfileRefuted 16 27389 10431 1000 s := by
  intro s hs
  simp only [verifV5_19_6_16, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_8_ok
  · exact gram4_refuted (by omega) g4v5_9_ok
  · exact gram3_refuted (by omega) g3v5_8_ok
  · exact gram4_refuted (by omega) g4v5_10_ok
  · exact gram3_refuted (by omega) g3v5_9_ok
  · exact g5Any_refuted (by omega) anchorsV5_19_ok (by decide +kernel)
  · exact gram3_refuted (by omega) g3v5_10_ok
  · exact gram4_refuted (by omega) g4v5_11_ok

def certsV5_19_6_17 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 15], .branchA [(7, 30, [.active 0 0 [⟨13, 8531, false, 143, 0, 100⟩, ⟨17, 16152, false, 93, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_19_6_17 : List (List ℕ) := [[3, 3, 5, 5, 15, 17], [3, 3, 3, 5, 15, 17], [3, 3, 3, 7, 13, 17], [3, 3, 5, 5, 13, 17], [3, 3, 3, 7, 11, 17], [3, 3, 7, 7, 7, 17], [3, 3, 5, 5, 15, 15], [3, 3, 3, 7, 13, 15], [3, 3, 5, 5, 13, 15], [3, 3, 3, 7, 11, 15], [3, 3, 3, 7, 13, 13]]
theorem scCapV5_19_6_17_ok : checkProfileSCConeV5Ultra 6 17 31042 10431 1000 certsV5_19_6_17 (fun s => verifV5_19_6_17.any (· == s)) = true := by decide +kernel
private lemma gRefV5_19_6_17 : ∀ s : List ℕ, verifV5_19_6_17.any (· == s) = true → s.prod ≤ 4 * 31042 ∧ ProfileRefuted 17 31042 10431 1000 s := by
  intro s hs
  simp only [verifV5_19_6_17, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_12_ok
  · exact gram4_refuted (by omega) g4v5_13_ok
  · exact gram3_refuted (by omega) g3v5_11_ok
  · exact gram4_refuted (by omega) g4v5_14_ok
  · exact gram3_refuted (by omega) g3v5_12_ok
  · exact g5Any_refuted (by omega) anchorsV5_19_ok (by decide +kernel)
  · exact gram4_refuted (by omega) g4v5_15_ok
  · exact gram3_refuted (by omega) g3v5_13_ok
  · exact gram4_refuted (by omega) g4v5_16_ok
  · exact gram3_refuted (by omega) g3v5_14_ok
  · exact gram3_refuted (by omega) g3v5_15_ok

def certsV5_19_7_16 : ProfileV3CertsExt := []
def verifV5_19_7_16 : List (List ℕ) := [[3, 3, 3, 7, 15, 15, 15]]
theorem scCapV5_19_7_16_ok : checkProfileSCConeV5Ultra 7 16 595000 10431 1000 certsV5_19_7_16 (fun s => verifV5_19_7_16.any (· == s)) = true := by decide +kernel
private lemma gRefV5_19_7_16 : ∀ s : List ℕ, verifV5_19_7_16.any (· == s) = true → s.prod ≤ 4 * 595000 ∧ ProfileRefuted 16 595000 10431 1000 s := by
  intro s hs
  simp only [verifV5_19_7_16, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  subst hk
  exact gram3_refuted (by omega) g3v5_16_ok

def scCapV5_19_r67 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 13 => 23737
  | 6, 14 => 23737
  | 6, 15 => 27389
  | 6, 16 => 27389
  | 6, 17 => 31042
  | 7, 16 => 595000
  | r, a => (a - 1 + a % 2) ^ r

private lemma rankR_det_hadamard_v5_19 {a r : ℕ} (_hra : r + 1 ≤ a)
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

theorem scCapV5_19_r67_sound_range : HasCapSoundRange 19 6 7 scCapV5_19_r67 := by
  have hδ_lo : (10431 : ℝ) / (1000 : ℝ) ≤ rieszDelta 19 := by
    have h := rieszDelta_nineteen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 19 ≤ ((10433 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_nineteen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5_19_r67 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 ∨ r = 7 := by omega
  rcases hrc with rfl | rfl
  ·
    by_cases ha13 : a = 13
    · subst ha13
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_19_6_13_ok) gRefV5_19_6_13 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha14 : a = 14
    · subst ha14
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_19_6_14_ok) gRefV5_19_6_14 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha15 : a = 15
    · subst ha15
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_19_6_15_ok) gRefV5_19_6_15 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha16 : a = 16
    · subst ha16
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_19_6_16_ok) gRefV5_19_6_16 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha17 : a = 17
    · subst ha17
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_19_6_17_ok) gRefV5_19_6_17 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    have hfb : scCapV5_19_r67 6 a = (a - 1 + a % 2) ^ 6 := by
      unfold scCapV5_19_r67; split <;> first | rfl | omega
    rw [hfb]; exact rankR_det_hadamard_v5_19 hra hh_O hh_li
  ·
    by_cases ha16 : a = 16
    · subst ha16
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_19_7_16_ok) gRefV5_19_7_16 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    have hfb : scCapV5_19_r67 7 a = (a - 1 + a % 2) ^ 7 := by
      unfold scCapV5_19_r67; split <;> first | rfl | omega
    rw [hfb]; exact rankR_det_hadamard_v5_19 hra hh_O hh_li

end LonelyRunner.RelationCapsSpecConeV5
