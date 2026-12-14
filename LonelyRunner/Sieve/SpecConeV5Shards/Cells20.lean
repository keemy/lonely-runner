module

public import LonelyRunner.Sieve.SpecConeV5Shards.Anchors_20
public import LonelyRunner.Sieve.SpecConeV5Shards.G3Shards
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_00
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_01
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_02
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_03
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_04
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_05
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_06
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_07
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_08
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_09
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_10
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_11
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_12
public import LonelyRunner.Sieve.SpecConeV5Shards.G4Shard_13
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

/-! # Pure-Kernel `SpecConeV5` `r = 6, 7` Cell Certificates (`n = 20`, `k = 21`) -/

def certsV5_20_6_14 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 13], .branchA [(5, 10, [.active 0 0 [⟨11, 9683, false, 126, 0, 100⟩, ⟨13, 12733, false, 92, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 7, 7, 13], .branchA [(7, 20, [.active 0 0 [⟨13, 10509, false, 111, 0, 100⟩, ⟨15, 14181, false, 84, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [[0, 1]])])])])]),
  ([3, 5, 5, 5, 7, 13], .branchA [(5, 11, [.active 0 0 [⟨13, 12268, false, 112, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 7, 7, 7, 11], .branchA [(7, 31, [.infeasLow 0 517 156 100, .active 517 1000 [⟨17, 15143, false, 119, 0, 100⟩] [⟨13, 9135, 1, 203, 0, 100⟩, ⟨17, 15451, 0, 124, 31, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨13, 9101, false, 198, 89, 100⟩, ⟨17, 15169, false, 119, 9, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 9], .branchA [(7, 23, [.active 0 0 [⟨13, 11076, false, 98, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.infeasLow 0 374 251 100, .active 374 1000 [⟨19, 11513, false, 186, 0, 100⟩, ⟨21, 16143, false, 174, 0, 100⟩, ⟨31, 30034, false, 116, 0, 100⟩, ⟨33, 32496, false, 106, 0, 100⟩] [⟨17, 11793, 1, 253, 0, 100⟩, ⟨19, 14766, 1, 225, 0, 100⟩, ⟨21, 17504, 1, 200, 0, 100⟩, ⟨31, 30183, 0, 118, 24, 100⟩, ⟨33, 32623, 0, 108, 22, 100⟩] (.k2 [(0, 250, [(0, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 1000 0 [⟨17, 12516, false, 278, 158, 100⟩, ⟨19, 15019, false, 232, 112, 100⟩, ⟨21, 17522, false, 199, 79, 100⟩, ⟨31, 30034, false, 116, 0, 100⟩, ⟨33, 32496, false, 106, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 48, [.active 0 0 [⟨15, 9856, false, 151, 0, 100⟩, ⟨17, 14112, false, 131, 0, 100⟩, ⟨19, 17310, false, 113, 0, 100⟩, ⟨21, 20215, false, 97, 0, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨17, 10637, false, 171, 0, 100⟩, ⟨19, 15080, false, 156, 0, 100⟩, ⟨21, 18285, false, 141, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_20_6_14 : List (List ℕ) := [[3, 3, 5, 5, 13, 13], [3, 3, 3, 5, 13, 13], [3, 3, 3, 7, 9, 13]]
theorem scCapV5_20_6_14_ok : checkProfileSCConeV5Ultra 6 14 21000 12008 1000 certsV5_20_6_14 (fun s => verifV5_20_6_14.any (· == s)) = true := by decide +kernel
private lemma gRefV5_20_6_14 : ∀ s : List ℕ, verifV5_20_6_14.any (· == s) = true → s.prod ≤ 4 * 21000 ∧ ProfileRefuted 14 21000 12008 1000 s := by
  intro s hs
  simp only [verifV5_20_6_14, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_17_ok
  · exact gram3_refuted (by omega) g3v5_17_ok
  · exact gram3_refuted (by omega) g3v5_18_ok

def certsV5_20_6_15 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 9495, false, 135, 0, 100⟩, ⟨13, 12555, false, 99, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 7, 7, 15], .branchA [(7, 20, [.active 0 0 [⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13852, false, 92, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [[0, 1]])])])])]),
  ([3, 5, 5, 5, 7, 15], .branchA [(5, 11, [.active 0 0 [⟨13, 12105, false, 119, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 13, 13], .branchA [(5, 10, [.active 0 0 [⟨11, 9287, false, 144, 0, 100⟩, ⟨13, 12368, false, 107, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.infeasLow 0 408 218 100, .active 408 1000 [⟨19, 14441, false, 164, 0, 100⟩, ⟨21, 17803, false, 150, 0, 100⟩] [⟨17, 12791, 1, 215, 0, 100⟩, ⟨19, 15666, 1, 186, 0, 100⟩, ⟨21, 18378, 1, 162, 0, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 13039, false, 221, 106, 100⟩, ⟨19, 15647, false, 184, 69, 100⟩, ⟨21, 18255, false, 158, 43, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨17, 13313, false, 145, 0, 100⟩, ⟨19, 16676, false, 127, 0, 100⟩, ⟨21, 19627, false, 111, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_20_6_15 : List (List ℕ) := [[3, 3, 5, 5, 13, 15], [3, 3, 3, 5, 13, 15], [3, 3, 3, 7, 9, 15]]
theorem scCapV5_20_6_15_ok : checkProfileSCConeV5Ultra 6 15 23708 12008 1000 certsV5_20_6_15 (fun s => verifV5_20_6_15.any (· == s)) = true := by decide +kernel
private lemma gRefV5_20_6_15 : ∀ s : List ℕ, verifV5_20_6_15.any (· == s) = true → s.prod ≤ 4 * 23708 ∧ ProfileRefuted 15 23708 12008 1000 s := by
  intro s hs
  simp only [verifV5_20_6_15, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_18_ok
  · exact gram3_refuted (by omega) g3v5_19_ok
  · exact gram3_refuted (by omega) g3v5_20_ok

def certsV5_20_6_16 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 9495, false, 135, 0, 100⟩, ⟨13, 12555, false, 99, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 7, 7, 15], .branchA [(7, 20, [.active 0 0 [⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13852, false, 92, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [[0, 1]])])])])]),
  ([3, 5, 5, 5, 7, 15], .branchA [(5, 11, [.active 0 0 [⟨13, 12105, false, 119, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 13, 13], .branchA [(5, 10, [.active 0 0 [⟨11, 9287, false, 144, 0, 100⟩, ⟨13, 12368, false, 107, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.infeasLow 0 408 218 100, .active 408 1000 [⟨19, 14441, false, 164, 0, 100⟩, ⟨21, 17803, false, 150, 0, 100⟩] [⟨17, 12791, 1, 215, 0, 100⟩, ⟨19, 15666, 1, 186, 0, 100⟩, ⟨21, 18378, 1, 162, 0, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 13039, false, 221, 106, 100⟩, ⟨19, 15647, false, 184, 69, 100⟩, ⟨21, 18255, false, 158, 43, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨17, 13313, false, 145, 0, 100⟩, ⟨19, 16676, false, 127, 0, 100⟩, ⟨21, 19627, false, 111, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_20_6_16 : List (List ℕ) := [[3, 3, 5, 5, 15, 15], [3, 3, 3, 5, 15, 15], [3, 3, 5, 5, 13, 15], [3, 3, 3, 5, 13, 15], [3, 3, 3, 7, 9, 15]]
theorem scCapV5_20_6_16_ok : checkProfileSCConeV5Ultra 6 16 23708 12008 1000 certsV5_20_6_16 (fun s => verifV5_20_6_16.any (· == s)) = true := by decide +kernel
private lemma gRefV5_20_6_16 : ∀ s : List ℕ, verifV5_20_6_16.any (· == s) = true → s.prod ≤ 4 * 23708 ∧ ProfileRefuted 16 23708 12008 1000 s := by
  intro s hs
  simp only [verifV5_20_6_16, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_19_ok
  · exact gram4_refuted (by omega) g4v5_20_ok
  · exact gram4_refuted (by omega) g4v5_21_ok
  · exact gram3_refuted (by omega) g3v5_21_ok
  · exact gram3_refuted (by omega) g3v5_22_ok

def certsV5_20_6_17 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 17], .branchA [(5, 10, [.active 0 0 [⟨11, 9495, false, 135, 0, 100⟩, ⟨13, 12555, false, 99, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 7, 7, 17], .branchA [(7, 20, [.infeasLow 0 588 117 100, .active 588 691 [⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13851, false, 92, 0, 100⟩] [⟨11, 8730, 0, 124, 101, 100⟩, ⟨13, 12518, 0, 85, 87, 100⟩, ⟨15, 14999, 0, 81, 85, 100⟩] (.k3 [(0, 2000, [(0, 1000, [])])]), .active 691 742 [⟨11, 3346, false, 3086, 2543, 1000⟩, ⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13851, false, 92, 0, 100⟩] [⟨11, 8079, 0, 138, 90, 100⟩, ⟨13, 12052, 0, 97, 76, 100⟩, ⟨15, 14999, 0, 80, 70, 100⟩] (.k3 [(0, 2000, [(0, 1000, [])])]), .active 742 768 [⟨11, 4539, false, 245, 156, 100⟩, ⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13851, false, 92, 0, 100⟩] [⟨11, 7733, 0, 144, 85, 100⟩, ⟨13, 11846, 0, 102, 71, 100⟩, ⟨15, 14999, 0, 79, 63, 100⟩] (.k3 [(0, 500, [(0, 1000, [])]), (500, 750, [(0, 1000, [])]), (750, 875, [(0, 1000, [])]), (875, 937, [(0, 500, []), (500, 750, []), (750, 875, []), (875, 937, []), (937, 968, []), (968, 1000, [])]), (937, 1000, [(0, 500, []), (500, 750, []), (750, 875, []), (875, 937, []), (937, 1000, [])]), (1000, 1062, [(0, 500, []), (500, 750, []), (750, 875, []), (875, 1000, [])]), (1062, 1125, [(0, 469, []), (469, 703, []), (703, 820, []), (820, 938, [])]), (1125, 1250, [(0, 437, []), (437, 656, []), (656, 765, []), (765, 875, [])]), (1250, 1500, [(0, 750, [])]), (1500, 2000, [(0, 500, [])])]), .active 768 774 [⟨11, 4947, false, 231, 137, 100⟩, ⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13851, false, 92, 0, 100⟩] [⟨11, 7651, 0, 145, 83, 100⟩, ⟨13, 11801, 0, 103, 70, 100⟩, ⟨15, 14999, 0, 79, 62, 100⟩] (.k3 [(0, 500, [(0, 1000, [])]), (500, 750, [(0, 1000, [])]), (750, 875, [(0, 1000, [])]), (875, 937, [(0, 500, []), (500, 750, []), (750, 875, []), (875, 937, []), (937, 968, []), (968, 1000, [])]), (937, 1000, [(0, 500, []), (500, 750, []), (750, 875, []), (875, 937, []), (937, 1000, [])]), (1000, 2000, [(0, 500, []), (500, 750, []), (750, 875, []), (875, 1000, [])])]), .active 774 781 [⟨11, 5030, false, 229, 134, 100⟩, ⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13851, false, 92, 0, 100⟩] [⟨11, 7552, 0, 147, 82, 100⟩, ⟨13, 11750, 0, 105, 69, 100⟩, ⟨15, 14999, 0, 78, 60, 100⟩] (.k3 [(0, 2000, [(0, 1000, [])])]), .active 781 794 [⟨11, 5123, false, 226, 130, 100⟩, ⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13851, false, 92, 0, 100⟩] [⟨11, 7362, 0, 149, 79, 100⟩, ⟨13, 11657, 0, 107, 66, 100⟩, ⟨15, 14985, 0, 78, 57, 100⟩] (.k3 [(0, 2000, [(0, 1000, [])])]), .active 794 1000 [⟨11, 5284, false, 222, 124, 100⟩, ⟨13, 10097, false, 119, 0, 100⟩, ⟨15, 13851, false, 92, 0, 100⟩] [⟨11, 6859, 1, 186, 0, 100⟩, ⟨13, 10629, 1, 127, 5, 100⟩, ⟨15, 14090, 0, 95, 24, 100⟩] (.k3 [(0, 2000, [(0, 1000, [])])]), .active 1000 0 [⟨11, 6929, false, 184, 88, 100⟩, ⟨13, 10394, false, 123, 26, 100⟩, ⟨15, 13851, false, 92, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 5, 5, 5, 7, 17], .branchA [(5, 11, [.active 0 0 [⟨13, 12105, false, 119, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 13, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 9129, false, 150, 0, 100⟩, ⟨13, 12232, false, 113, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 5, 11, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 10621, false, 86, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 7, 15], .branchA [(7, 27, [.active 0 0 [⟨11, 7982, false, 100, 0, 100⟩, ⟨13, 12437, false, 68, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 5, 5, 13, 13], .branchA [(5, 10, [.active 0 0 [⟨11, 10389, false, 95, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_20_6_17 : List (List ℕ) := [[3, 3, 5, 5, 15, 17], [3, 3, 3, 5, 15, 17], [3, 3, 5, 5, 13, 17], [3, 3, 3, 5, 13, 17], [3, 3, 3, 7, 9, 17], [3, 3, 5, 5, 15, 15], [3, 3, 3, 5, 15, 15]]
theorem scCapV5_20_6_17_ok : checkProfileSCConeV5Ultra 6 17 26869 12008 1000 certsV5_20_6_17 (fun s => verifV5_20_6_17.any (· == s)) = true := by decide +kernel
private lemma gRefV5_20_6_17 : ∀ s : List ℕ, verifV5_20_6_17.any (· == s) = true → s.prod ≤ 4 * 26869 ∧ ProfileRefuted 17 26869 12008 1000 s := by
  intro s hs
  simp only [verifV5_20_6_17, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_22_ok
  · exact gram4_refuted (by omega) g4v5_23_ok
  · exact gram4_refuted (by omega) g4v5_24_ok
  · exact gram3_refuted (by omega) g3v5_23_ok
  · exact gram3_refuted (by omega) g3v5_24_ok
  · exact gram4_refuted (by omega) g4v5_25_ok
  · exact gram4_refuted (by omega) g4v5_26_ok

def certsV5_20_6_18 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 17], .branchA [(5, 10, [.active 0 0 [⟨11, 9376, false, 140, 0, 100⟩, ⟨13, 12446, false, 104, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 5, 5, 5, 7, 17], .branchA [(5, 11, [.active 0 0 [⟨13, 12004, false, 124, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 13, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 9005, false, 156, 0, 100⟩, ⟨13, 12128, false, 118, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 5, 11, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 10485, false, 91, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 7, 15], .branchA [(7, 27, [.active 0 0 [⟨11, 7538, false, 107, 0, 100⟩, ⟨13, 12158, false, 74, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 5, 5, 13, 13], .branchA [(5, 10, [.active 0 0 [⟨11, 10261, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_20_6_18 : List (List ℕ) := [[3, 3, 5, 5, 17, 17], [3, 3, 3, 5, 17, 17], [3, 3, 5, 5, 15, 17], [3, 3, 3, 5, 15, 17], [3, 3, 5, 5, 13, 17], [3, 3, 3, 5, 13, 17], [3, 3, 3, 7, 9, 17], [3, 3, 5, 7, 7, 17], [3, 3, 5, 5, 15, 15], [3, 3, 3, 5, 15, 15]]
theorem scCapV5_20_6_18_ok : checkProfileSCConeV5Ultra 6 18 26500 12008 1000 certsV5_20_6_18 (fun s => verifV5_20_6_18.any (· == s)) = true := by decide +kernel
private lemma gRefV5_20_6_18 : ∀ s : List ℕ, verifV5_20_6_18.any (· == s) = true → s.prod ≤ 4 * 26500 ∧ ProfileRefuted 18 26500 12008 1000 s := by
  intro s hs
  simp only [verifV5_20_6_18, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5_27_ok
  · exact gram4_refuted (by omega) g4v5_28_ok
  · exact gram4_refuted (by omega) g4v5_29_ok
  · exact gram4_refuted (by omega) g4v5_30_ok
  · exact gram4_refuted (by omega) g4v5_31_ok
  · exact gram4_refuted (by omega) g4v5_32_ok
  · exact gram3_refuted (by omega) g3v5_25_ok
  · exact g5Any_refuted (by omega) anchorsV5_20_ok (by decide +kernel)
  · exact gram4_refuted (by omega) g4v5_33_ok
  · exact gram4_refuted (by omega) g4v5_34_ok

def certsV5_20_7_16 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 15, 15, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 10538, false, 89, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_20_7_16 : List (List ℕ) := []
theorem scCapV5_20_7_16_ok : checkProfileSCConeV5Ultra 7 16 545000 12008 1000 certsV5_20_7_16 (fun s => verifV5_20_7_16.any (· == s)) = true := by decide +kernel
private lemma gRefV5_20_7_16 : ∀ s : List ℕ, verifV5_20_7_16.any (· == s) = true → s.prod ≤ 4 * 545000 ∧ ProfileRefuted 16 545000 12008 1000 s := by
  intro s hs; simp [verifV5_20_7_16] at hs

def certsV5_20_7_17 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 15, 15, 17], .branchA [(5, 10, [.active 0 0 [⟨11, 10188, false, 103, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_20_7_17 : List (List ℕ) := []
theorem scCapV5_20_7_17_ok : checkProfileSCConeV5Ultra 7 17 595000 12008 1000 certsV5_20_7_17 (fun s => verifV5_20_7_17.any (· == s)) = true := by decide +kernel
private lemma gRefV5_20_7_17 : ∀ s : List ℕ, verifV5_20_7_17.any (· == s) = true → s.prod ≤ 4 * 595000 ∧ ProfileRefuted 17 595000 12008 1000 s := by
  intro s hs; simp [verifV5_20_7_17] at hs

def certsV5_20_7_18 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 17, 17, 17], .branchA [(5, 11, [.active 0 0 [⟨11, 10079, false, 108, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5_20_7_18 : List (List ℕ) := []
theorem scCapV5_20_7_18_ok : checkProfileSCConeV5Ultra 7 18 755000 12008 1000 certsV5_20_7_18 (fun s => verifV5_20_7_18.any (· == s)) = true := by decide +kernel
private lemma gRefV5_20_7_18 : ∀ s : List ℕ, verifV5_20_7_18.any (· == s) = true → s.prod ≤ 4 * 755000 ∧ ProfileRefuted 18 755000 12008 1000 s := by
  intro s hs; simp [verifV5_20_7_18] at hs

def scCapV5_20_r67 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 14 => 21000
  | 6, 15 => 23708
  | 6, 16 => 23708
  | 6, 17 => 26869
  | 6, 18 => 26500
  | 7, 16 => 545000
  | 7, 17 => 595000
  | 7, 18 => 755000
  | r, a => (a - 1 + a % 2) ^ r

private lemma rankR_det_hadamard_v5_20 {a r : ℕ} (_hra : r + 1 ≤ a)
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

theorem scCapV5_20_r67_sound_range : HasCapSoundRange 20 6 7 scCapV5_20_r67 := by
  have hδ_lo : (12008 : ℝ) / (1000 : ℝ) ≤ rieszDelta 20 := by
    have h := rieszDelta_twenty_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 20 ≤ ((12010 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_twenty_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5_20_r67 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 ∨ r = 7 := by omega
  rcases hrc with rfl | rfl
  ·
    by_cases ha14 : a = 14
    · subst ha14
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_20_6_14_ok) gRefV5_20_6_14 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha15 : a = 15
    · subst ha15
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_20_6_15_ok) gRefV5_20_6_15 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha16 : a = 16
    · subst ha16
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_20_6_16_ok) gRefV5_20_6_16 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha17 : a = 17
    · subst ha17
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_20_6_17_ok) gRefV5_20_6_17 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha18 : a = 18
    · subst ha18
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_20_6_18_ok) gRefV5_20_6_18 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    have hfb : scCapV5_20_r67 6 a = (a - 1 + a % 2) ^ 6 := by
      unfold scCapV5_20_r67; split <;> first | rfl | omega
    rw [hfb]; exact rankR_det_hadamard_v5_20 hra hh_O hh_li
  ·
    by_cases ha16 : a = 16
    · subst ha16
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_20_7_16_ok) gRefV5_20_7_16 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha17 : a = 17
    · subst ha17
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_20_7_17_ok) gRefV5_20_7_17 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    by_cases ha18 : a = 18
    · subst ha18
      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5_20_7_18_ok) gRefV5_20_7_18 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
    have hfb : scCapV5_20_r67 7 a = (a - 1 + a % 2) ^ 7 := by
      unfold scCapV5_20_r67; split <;> first | rfl | omega
    rw [hfb]; exact rankR_det_hadamard_v5_20 hra hh_O hh_li

end LonelyRunner.RelationCapsSpecConeV5
