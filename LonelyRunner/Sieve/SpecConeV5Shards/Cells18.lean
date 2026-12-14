module

public import LonelyRunner.Sieve.SpecConeV5Shards.Anchors_18
public import LonelyRunner.Sieve.SpecConeV5Shards.G3Shards
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_09
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_10
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_11
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_12
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_13

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-! # Pure-Kernel `SpecConeV5` `r = 6, 7` Cell Certificates (`n = 18`, `k = 19`) -/

def certsV5_18_6_13 : ProfileV3CertsExt := [
  ([3, 5, 5, 5, 11, 13], .branchA [(5, 14, [.active 0 0 [⟨13, 10048, false, 204, 0, 100⟩, ⟨15, 13147, false, 174, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 5, 5, 9, 13], .branchA [(5, 13, [.active 0 0 [⟨13, 11646, false, 141, 0, 100⟩, ⟨15, 14464, false, 111, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 7, 7, 7, 13], .branchA [(7, 25, [.infeasLow 0 517 156 100, .active 517 758 [⟨17, 15134, false, 119, 0, 100⟩] [⟨13, 9887, 0, 1663, 948, 1000⟩, ⟨17, 16438, 0, 104, 74, 100⟩] (.k2 [(0, 1000, [(0, 500, [(0, 375, [])]), (500, 750, [(0, 469, [])]), (750, 875, [(0, 493, [])]), (875, 1000, [(0, 500, [])]), (1000, 1125, [(0, 500, [])]), (1125, 1250, [(0, 493, [])]), (1250, 1500, [(0, 469, [])]), (1500, 2000, [(0, 375, [])])])]), .active 758 1000 [⟨13, 7611, false, 217, 97, 100⟩, ⟨17, 15134, false, 119, 0, 100⟩] [⟨13, 9129, 1, 2036, 0, 1000⟩, ⟨17, 15443, 0, 125, 31, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨13, 9097, false, 199, 89, 100⟩, ⟨17, 15161, false, 119, 9, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 9, 11], .branchA [(7, 15, [.active 0 0 [⟨11, 7998, false, 117, 0, 100⟩, ⟨13, 12238, false, 79, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 22, [.active 0 0 [⟨13, 10452, false, 112, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 9, 9, 9], .branchA [(9, 59, [.active 0 0 [⟨15, 9196, false, 115, 0, 100⟩, ⟨17, 14526, false, 93, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(7, 13, [.active 0 0 [⟨13, 10056, false, 141, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 44, [.active 0 0 [⟨17, 10783, false, 170, 0, 100⟩, ⟨19, 15142, false, 155, 0, 100⟩, ⟨21, 18333, false, 140, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 61, [.infeasLow 0 372 253 100, .active 372 1000 [⟨19, 11133, false, 187, 0, 100⟩, ⟨21, 16013, false, 175, 0, 100⟩, ⟨31, 29964, false, 117, 0, 100⟩, ⟨33, 32426, false, 108, 0, 100⟩] [⟨17, 11725, 1, 255, 0, 100⟩, ⟨19, 14707, 1, 227, 0, 100⟩, ⟨21, 17448, 1, 202, 0, 100⟩, ⟨31, 30117, 0, 120, 24, 100⟩, ⟨33, 32557, 0, 110, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [])]), (1000, 1500, [(0, 500, [[2, 4]])]), (1500, 2000, [(0, 375, [])])])]), .active 1000 0 [⟨17, 12485, false, 282, 162, 100⟩, ⟨19, 14983, false, 235, 115, 100⟩, ⟨21, 17480, false, 201, 81, 100⟩, ⟨31, 29964, false, 117, 0, 100⟩, ⟨33, 32426, false, 108, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 47, [.active 0 0 [⟨15, 9601, false, 153, 0, 100⟩, ⟨17, 13997, false, 133, 0, 100⟩, ⟨19, 17214, false, 115, 0, 100⟩, ⟨21, 20124, false, 99, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_18_6_13 : List (List ℕ) := [[3, 3, 3, 7, 11, 13], [3, 3, 5, 5, 11, 13], [3, 3, 5, 7, 9, 13]]
theorem scCapV5_18_6_13_ok : checkProfileSCConeV5Ultra 6 13 24800 8956 1000 certsV5_18_6_13 (fun s => verifV5_18_6_13.any (· == s)) = true := by decide +kernel
private lemma gRefV5_18_6_13 : ∀ s : List ℕ, verifV5_18_6_13.any (· == s) = true → s.prod ≤ 4 * 24800 ∧ ProfileRefuted 13 24800 8956 1000 s := by
  intro s hs
  simp only [verifV5_18_6_13, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_0_ok
  · exact gram4_refuted (by omega) g4v5_1_ok
  · exact gram3_refuted (by omega) g3v5_2_ok

def certsV5_18_6_14 : ProfileV3CertsExt := [
  ([3, 5, 5, 5, 13, 13], .branchA [(5, 15, [.active 0 0 [⟨13, 9667, false, 214, 0, 100⟩, ⟨15, 12890, false, 185, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 5, 5, 11, 13], .branchA [(5, 14, [.active 0 0 [⟨13, 11123, false, 165, 0, 100⟩, ⟨15, 13989, false, 134, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 11, 13], .branchA [(7, 15, [.active 0 0 [⟨11, 10328, false, 61, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 13], .branchA [(7, 25, [.active 0 0 [⟨13, 9714, false, 127, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 9, 9], .branchA [(9, 56, [.active 0 0 [⟨15, 11209, false, 98, 0, 100⟩, ⟨17, 15625, false, 76, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 2000, [])])])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 44, [.active 0 0 [⟨17, 13506, false, 142, 0, 100⟩, ⟨19, 16823, false, 124, 0, 100⟩, ⟨21, 19761, false, 108, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 61, [.active 0 0 [⟨19, 14441, false, 164, 0, 100⟩, ⟨21, 17803, false, 150, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_18_6_14 : List (List ℕ) := [[3, 3, 3, 7, 13, 13]]
theorem scCapV5_18_6_14_ok : checkProfileSCConeV5Ultra 6 14 28224 8956 1000 certsV5_18_6_14 (fun s => verifV5_18_6_14.any (· == s)) = true := by decide +kernel
private lemma gRefV5_18_6_14 : ∀ s : List ℕ, verifV5_18_6_14.any (· == s) = true → s.prod ≤ 4 * 28224 ∧ ProfileRefuted 14 28224 8956 1000 s := by
  intro s hs
  simp only [verifV5_18_6_14, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  subst hk
  exact gram4_refuted (by omega) g4v5_2_ok

def certsV5_18_6_15 : ProfileV3CertsExt := [
  ([3, 5, 5, 5, 13, 15], .branchA [(5, 15, [.active 0 0 [⟨13, 9667, false, 214, 0, 100⟩, ⟨15, 12890, false, 185, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 5, 5, 11, 15], .branchA [(5, 14, [.active 0 0 [⟨13, 11123, false, 165, 0, 100⟩, ⟨15, 13990, false, 134, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 7, 7, 7, 15], .branchA [(7, 26, [.active 0 0 [⟨13, 9715, false, 127, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 5, 5, 13, 13], .branchA [(5, 15, [.active 0 0 [⟨13, 10941, false, 173, 0, 100⟩, ⟨15, 13835, false, 141, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 7, 7, 7, 13], .branchA [(7, 25, [.active 0 0 [⟨13, 12416, false, 69, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_18_6_15 : List (List ℕ) := [[3, 3, 3, 7, 13, 15]]
theorem scCapV5_18_6_15_ok : checkProfileSCConeV5Ultra 6 15 32567 8956 1000 certsV5_18_6_15 (fun s => verifV5_18_6_15.any (· == s)) = true := by decide +kernel
private lemma gRefV5_18_6_15 : ∀ s : List ℕ, verifV5_18_6_15.any (· == s) = true → s.prod ≤ 4 * 32567 ∧ ProfileRefuted 15 32567 8956 1000 s := by
  intro s hs
  simp only [verifV5_18_6_15, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  subst hk
  exact gram4_refuted (by omega) g4v5_3_ok

def certsV5_18_6_16 : ProfileV3CertsExt := [
  ([3, 5, 5, 5, 15, 15], .branchA [(5, 15, [.active 0 0 [⟨13, 9667, false, 214, 0, 100⟩, ⟨15, 12890, false, 185, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 5, 5, 13, 15], .branchA [(5, 15, [.active 0 0 [⟨13, 10941, false, 173, 0, 100⟩, ⟨15, 13835, false, 141, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 7, 7, 7, 15], .branchA [(7, 26, [.active 0 0 [⟨13, 12416, false, 685, 0, 1000⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_18_6_16 : List (List ℕ) := [[3, 3, 3, 7, 15, 15]]
theorem scCapV5_18_6_16_ok : checkProfileSCConeV5Ultra 6 16 37577 8956 1000 certsV5_18_6_16 (fun s => verifV5_18_6_16.any (· == s)) = true := by decide +kernel
private lemma gRefV5_18_6_16 : ∀ s : List ℕ, verifV5_18_6_16.any (· == s) = true → s.prod ≤ 4 * 37577 ∧ ProfileRefuted 16 37577 8956 1000 s := by
  intro s hs
  simp only [verifV5_18_6_16, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  subst hk
  exact gram4_refuted (by omega) g4v5_4_ok

def scCapV5_18_r67 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 13 => 24800
  | 6, 14 => 28224
  | 6, 15 => 32567
  | 6, 16 => 37577
  | r, a => (a - 1 + a % 2) ^ r

private lemma rankR_det_hadamard_v5_18 {a r : ℕ} (_hra : r + 1 ≤ a)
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

theorem scCapV5_18_r67_sound_range : HasCapSoundRange 18 6 7 scCapV5_18_r67 := by
  have hδ_lo : (8956 : ℝ) / (1000 : ℝ) ≤ rieszDelta 18 := by
    have h := rieszDelta_eighteen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 18 ≤ ((8958 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_eighteen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5_18_r67 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 ∨ r = 7 := by omega
  rcases hrc with rfl | rfl
  ·
    by_cases ha13 : a = 13
    · subst ha13
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_18_6_13_ok) gRefV5_18_6_13 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha14 : a = 14
    · subst ha14
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_18_6_14_ok) gRefV5_18_6_14 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha15 : a = 15
    · subst ha15
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_18_6_15_ok) gRefV5_18_6_15 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha16 : a = 16
    · subst ha16
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_18_6_16_ok) gRefV5_18_6_16 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    have hfb : scCapV5_18_r67 6 a = (a - 1 + a % 2) ^ 6 := by
      unfold scCapV5_18_r67; split <;> first | rfl | omega
    rw [hfb]; exact rankR_det_hadamard_v5_18 hra hh_O hh_li
  ·
    have hfb : scCapV5_18_r67 7 a = (a - 1 + a % 2) ^ 7 := by
      unfold scCapV5_18_r67; split <;> first | rfl | omega
    rw [hfb]; exact rankR_det_hadamard_v5_18 hra hh_O hh_li

end LonelyRunner.RelationCapsSpecConeV5
