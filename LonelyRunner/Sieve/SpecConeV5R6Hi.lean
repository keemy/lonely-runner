module

public import LonelyRunner.Sieve.RelationCapsSpecConeV5
public import LonelyRunner.Sieve.SpecConeV5Shards.Gram4

@[expose] public section

/-!
# Pure-Kernel `SpecConeV5` High-`a` `r = 6` Caps (`(19, 6, 18..19)`, `(20, 6, 19..20)`)

Additive drop-in strengthening of `scCapConeV5_19Full` and `scCapConeV5_20Full` on `r = 6`,
upgrading the un-upgraded `SpecConeV3` fallback cells:
- `(n = 19, r = 6, a = 18)`: `47878 → 35000`
- `(n = 19, r = 6, a = 19)`: `53510 → 35000`
- `(n = 20, r = 6, a = 19)`: `53510 → 30000`
- `(n = 20, r = 6, a = 20)`: `59806 → 30000`

All theorems use strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`).
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.QuarticColoopBridge LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## §1. `G₃` and `G₄` Pure-Kernel Refutation Certificates -/

private theorem g3v5Hi_0_ok : exactGram3_v5 18 35000 10431 1000 [3, 3, 3, 7, 13, 17] true = true := by decide +kernel
private theorem g3v5Hi_1_ok : exactGram3_v5 18 35000 10431 1000 [3, 3, 3, 7, 11, 17] true = true := by decide +kernel
private theorem g3v5Hi_2_ok : exactGram3_v5 18 35000 10431 1000 [3, 3, 3, 7, 13, 15] true = true := by decide +kernel
private theorem g3v5Hi_3_ok : exactGram3_v5 19 35000 10431 1000 [3, 3, 3, 7, 13, 19] true = true := by decide +kernel
private theorem g3v5Hi_4_ok : exactGram3_v5 19 35000 10431 1000 [3, 3, 3, 7, 11, 19] true = true := by decide +kernel
private theorem g3v5Hi_5_ok : exactGram3_v5 19 35000 10431 1000 [3, 3, 3, 7, 13, 17] true = true := by decide +kernel
private theorem g3v5Hi_6_ok : exactGram3_v5 19 35000 10431 1000 [3, 3, 3, 7, 11, 17] true = true := by decide +kernel
private theorem g3v5Hi_7_ok : exactGram3_v5 19 35000 10431 1000 [3, 3, 3, 7, 13, 15] true = true := by decide +kernel
private theorem g3v5Hi_8_ok : exactGram3_v5 19 30000 12008 1000 [3, 3, 3, 5, 13, 19] true = true := by decide +kernel
private theorem g3v5Hi_9_ok : exactGram3_v5 19 30000 12008 1000 [3, 3, 3, 7, 9, 19] true = true := by decide +kernel
private theorem g3v5Hi_10_ok : exactGram3_v5 19 30000 12008 1000 [3, 3, 3, 5, 15, 17] true = true := by decide +kernel
private theorem g3v5Hi_11_ok : exactGram3_v5 19 30000 12008 1000 [3, 3, 3, 5, 15, 15] true = true := by decide +kernel
private theorem g3v5Hi_12_ok : exactGram3_v5 20 30000 12008 1000 [3, 3, 3, 5, 13, 19] true = true := by decide +kernel
private theorem g3v5Hi_13_ok : exactGram3_v5 20 30000 12008 1000 [3, 3, 3, 7, 9, 19] true = true := by decide +kernel
private theorem g3v5Hi_14_ok : exactGram3_v5 20 30000 12008 1000 [3, 3, 3, 5, 15, 17] true = true := by decide +kernel
private theorem g3v5Hi_15_ok : exactGram3_v5 20 30000 12008 1000 [3, 3, 3, 5, 15, 15] true = true := by decide +kernel

private theorem g4v5Hi_0_ok : exactGram4_v5 18 35000 10431 1000 [3, 3, 5, 5, 17, 17] = true := by decide +kernel
private theorem g4v5Hi_1_ok : exactGram4_v5 18 35000 10431 1000 [3, 3, 3, 5, 17, 17] = true := by decide +kernel
private theorem g4v5Hi_2_ok : exactGram4_v5 18 35000 10431 1000 [3, 3, 5, 5, 15, 17] = true := by decide +kernel
private theorem g4v5Hi_3_ok : exactGram4_v5 18 35000 10431 1000 [3, 3, 5, 5, 13, 17] = true := by decide +kernel
private theorem g4v5Hi_4_ok : exactGram4_v5 18 35000 10431 1000 [3, 3, 5, 5, 15, 15] = true := by decide +kernel
private theorem g4v5Hi_5_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 5, 5, 17, 19] = true := by decide +kernel
private theorem g4v5Hi_6_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 3, 5, 17, 19] = true := by decide +kernel
private theorem g4v5Hi_7_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 5, 5, 15, 19] = true := by decide +kernel
private theorem g4v5Hi_8_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 3, 5, 15, 19] = true := by decide +kernel
private theorem g4v5Hi_9_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 5, 5, 13, 19] = true := by decide +kernel
private theorem g4v5Hi_10_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 5, 5, 17, 17] = true := by decide +kernel
private theorem g4v5Hi_11_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 3, 5, 17, 17] = true := by decide +kernel
private theorem g4v5Hi_12_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 5, 5, 15, 17] = true := by decide +kernel
private theorem g4v5Hi_13_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 5, 5, 13, 17] = true := by decide +kernel
private theorem g4v5Hi_14_ok : exactGram4_v5 19 35000 10431 1000 [3, 3, 5, 5, 15, 15] = true := by decide +kernel
private theorem g4v5Hi_15_ok : exactGram4_v5 19 30000 12008 1000 [3, 3, 5, 5, 17, 19] = true := by decide +kernel
private theorem g4v5Hi_16_ok : exactGram4_v5 19 30000 12008 1000 [3, 3, 3, 5, 17, 19] = true := by decide +kernel
private theorem g4v5Hi_17_ok : exactGram4_v5 19 30000 12008 1000 [3, 3, 5, 5, 15, 19] = true := by decide +kernel
private theorem g4v5Hi_18_ok : exactGram4_v5 19 30000 12008 1000 [3, 3, 3, 5, 15, 19] = true := by decide +kernel
private theorem g4v5Hi_19_ok : exactGram4_v5 19 30000 12008 1000 [3, 3, 5, 5, 13, 19] = true := by decide +kernel
private theorem g4v5Hi_20_ok : exactGram4_v5 19 30000 12008 1000 [3, 3, 5, 5, 17, 17] = true := by decide +kernel
private theorem g4v5Hi_21_ok : exactGram4_v5 19 30000 12008 1000 [3, 3, 3, 5, 17, 17] = true := by decide +kernel
private theorem g4v5Hi_22_ok : exactGram4_v5 19 30000 12008 1000 [3, 3, 5, 5, 15, 17] = true := by decide +kernel
private theorem g4v5Hi_23_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 5, 5, 19, 19] = true := by decide +kernel
private theorem g4v5Hi_24_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 3, 5, 19, 19] = true := by decide +kernel
private theorem g4v5Hi_25_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 5, 5, 17, 19] = true := by decide +kernel
private theorem g4v5Hi_26_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 3, 5, 17, 19] = true := by decide +kernel
private theorem g4v5Hi_27_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 5, 5, 15, 19] = true := by decide +kernel
private theorem g4v5Hi_28_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 3, 5, 15, 19] = true := by decide +kernel
private theorem g4v5Hi_29_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 5, 5, 13, 19] = true := by decide +kernel
private theorem g4v5Hi_30_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 5, 5, 17, 17] = true := by decide +kernel
private theorem g4v5Hi_31_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 3, 5, 17, 17] = true := by decide +kernel
private theorem g4v5Hi_32_ok : exactGram4_v5 20 30000 12008 1000 [3, 3, 5, 5, 15, 17] = true := by decide +kernel

/-! ## §2. Cell-Level `checkProfileSCConeV5Ultra` Certificates -/

def certsV5Hi_19_6_18 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 17], .branchA [(7, 30, [.active 0 0 [⟨13, 8366, false, 145, 0, 100⟩, ⟨17, 16085, false, 94, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5Hi_19_6_18 : List (List ℕ) := [[3, 3, 5, 5, 17, 17], [3, 3, 3, 5, 17, 17], [3, 3, 5, 5, 15, 17], [3, 3, 3, 7, 13, 17], [3, 3, 5, 5, 13, 17], [3, 3, 3, 7, 11, 17], [3, 3, 5, 5, 15, 15], [3, 3, 3, 7, 13, 15]]
theorem scCapV5Hi_19_6_18_ok : checkProfileSCConeV5Ultra 6 18 35000 10431 1000 certsV5Hi_19_6_18 (fun s => verifV5Hi_19_6_18.any (· == s)) = true := by decide +kernel
private lemma gRefV5Hi_19_6_18 : ∀ s : List ℕ, verifV5Hi_19_6_18.any (· == s) = true → s.prod ≤ 4 * 35000 ∧ ProfileRefuted 18 35000 10431 1000 s := by
  intro s hs
  simp only [verifV5Hi_19_6_18, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5Hi_0_ok
  · exact gram4_refuted (by omega) g4v5Hi_1_ok
  · exact gram4_refuted (by omega) g4v5Hi_2_ok
  · exact gram3_refuted (by omega) g3v5Hi_0_ok
  · exact gram4_refuted (by omega) g4v5Hi_3_ok
  · exact gram3_refuted (by omega) g3v5Hi_1_ok
  · exact gram4_refuted (by omega) g4v5Hi_4_ok
  · exact gram3_refuted (by omega) g3v5Hi_2_ok

def certsV5Hi_19_6_19 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 19], .branchA [(7, 30, [.infeasLow 0 502 165 100, .active 502 751 [⟨17, 14702, false, 130, 0, 100⟩] [⟨13, 9396, 0, 179, 101, 100⟩, ⟨17, 16116, 0, 115, 80, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 751 1000 [⟨13, 7188, false, 246, 132, 100⟩, ⟨17, 14702, false, 130, 0, 100⟩] [⟨13, 8800, 1, 221, 0, 100⟩, ⟨17, 15065, 0, 137, 34, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨13, 8882, false, 2188, 1062, 1000⟩, ⟨17, 14803, false, 131, 19, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 17], .branchA [(7, 30, [.active 0 0 [⟨13, 8366, false, 145, 0, 100⟩, ⟨17, 16085, false, 94, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5Hi_19_6_19 : List (List ℕ) := [[3, 3, 5, 5, 17, 19], [3, 3, 3, 5, 17, 19], [3, 3, 5, 5, 15, 19], [3, 3, 3, 5, 15, 19], [3, 3, 3, 7, 13, 19], [3, 3, 5, 5, 13, 19], [3, 3, 3, 7, 11, 19], [3, 3, 5, 5, 17, 17], [3, 3, 3, 5, 17, 17], [3, 3, 5, 5, 15, 17], [3, 3, 3, 7, 13, 17], [3, 3, 5, 5, 13, 17], [3, 3, 3, 7, 11, 17], [3, 3, 5, 5, 15, 15], [3, 3, 3, 7, 13, 15]]
theorem scCapV5Hi_19_6_19_ok : checkProfileSCConeV5Ultra 6 19 35000 10431 1000 certsV5Hi_19_6_19 (fun s => verifV5Hi_19_6_19.any (· == s)) = true := by decide +kernel
private lemma gRefV5Hi_19_6_19 : ∀ s : List ℕ, verifV5Hi_19_6_19.any (· == s) = true → s.prod ≤ 4 * 35000 ∧ ProfileRefuted 19 35000 10431 1000 s := by
  intro s hs
  simp only [verifV5Hi_19_6_19, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5Hi_5_ok
  · exact gram4_refuted (by omega) g4v5Hi_6_ok
  · exact gram4_refuted (by omega) g4v5Hi_7_ok
  · exact gram4_refuted (by omega) g4v5Hi_8_ok
  · exact gram3_refuted (by omega) g3v5Hi_3_ok
  · exact gram4_refuted (by omega) g4v5Hi_9_ok
  · exact gram3_refuted (by omega) g3v5Hi_4_ok
  · exact gram4_refuted (by omega) g4v5Hi_10_ok
  · exact gram4_refuted (by omega) g4v5Hi_11_ok
  · exact gram4_refuted (by omega) g4v5Hi_12_ok
  · exact gram3_refuted (by omega) g3v5Hi_5_ok
  · exact gram4_refuted (by omega) g4v5Hi_13_ok
  · exact gram3_refuted (by omega) g3v5Hi_6_ok
  · exact gram4_refuted (by omega) g4v5Hi_14_ok
  · exact gram3_refuted (by omega) g3v5Hi_7_ok

def certsV5Hi_20_6_19 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 19], .branchA [(5, 10, [.active 0 0 [⟨11, 9487, false, 135, 0, 100⟩, ⟨13, 12547, false, 99, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 5, 5, 5, 7, 19], .branchA [(5, 11, [.active 0 0 [⟨13, 12098, false, 120, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 13, 17], .branchA [(5, 10, [.active 0 0 [⟨11, 8995, false, 156, 0, 100⟩, ⟨13, 12120, false, 119, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 5, 11, 17], .branchA [(5, 10, [.active 0 0 [⟨11, 10475, false, 92, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 7, 17], .branchA [(7, 28, [.active 0 0 [⟨11, 7499, false, 108, 0, 100⟩, ⟨13, 12136, false, 74, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 5, 5, 15, 15], .branchA [(5, 11, [.active 0 0 [⟨11, 8829, false, 162, 0, 100⟩, ⟨13, 11988, false, 125, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 5, 13, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 10089, false, 108, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5Hi_20_6_19 : List (List ℕ) := [[3, 3, 5, 5, 17, 19], [3, 3, 3, 5, 17, 19], [3, 3, 5, 5, 15, 19], [3, 3, 3, 5, 15, 19], [3, 3, 5, 5, 13, 19], [3, 3, 3, 5, 13, 19], [3, 3, 3, 7, 9, 19], [3, 3, 5, 7, 7, 19], [3, 3, 5, 5, 17, 17], [3, 3, 3, 5, 17, 17], [3, 3, 5, 5, 15, 17], [3, 3, 3, 5, 15, 17], [3, 3, 3, 5, 15, 15]]
theorem scCapV5Hi_20_6_19_ok : checkProfileSCConeV5Ultra 6 19 30000 12008 1000 certsV5Hi_20_6_19 (fun s => verifV5Hi_20_6_19.any (· == s)) = true := by decide +kernel
private lemma gRefV5Hi_20_6_19 : ∀ s : List ℕ, verifV5Hi_20_6_19.any (· == s) = true → s.prod ≤ 4 * 30000 ∧ ProfileRefuted 19 30000 12008 1000 s := by
  intro s hs
  simp only [verifV5Hi_20_6_19, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5Hi_15_ok
  · exact gram4_refuted (by omega) g4v5Hi_16_ok
  · exact gram4_refuted (by omega) g4v5Hi_17_ok
  · exact gram4_refuted (by omega) g4v5Hi_18_ok
  · exact gram4_refuted (by omega) g4v5Hi_19_ok
  · exact gram3_refuted (by omega) g3v5Hi_8_ok
  · exact gram3_refuted (by omega) g3v5Hi_9_ok
  · exact g5Any_refuted (by omega) anchorsV5_20_ok (by decide +kernel)
  · exact gram4_refuted (by omega) g4v5Hi_20_ok
  · exact gram4_refuted (by omega) g4v5Hi_21_ok
  · exact gram4_refuted (by omega) g4v5Hi_22_ok
  · exact gram3_refuted (by omega) g3v5Hi_10_ok
  · exact gram3_refuted (by omega) g3v5Hi_11_ok

def certsV5Hi_20_6_20 : ProfileV3CertsExt := [
  ([3, 3, 5, 5, 11, 19], .branchA [(5, 10, [.active 0 0 [⟨11, 9487, false, 135, 0, 100⟩, ⟨13, 12547, false, 99, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 5, 5, 5, 7, 19], .branchA [(5, 11, [.active 0 0 [⟨13, 12098, false, 120, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([3, 3, 5, 5, 13, 17], .branchA [(5, 10, [.active 0 0 [⟨11, 8995, false, 156, 0, 100⟩, ⟨13, 12120, false, 119, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 5, 11, 17], .branchA [(5, 10, [.active 0 0 [⟨11, 10475, false, 92, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 5, 7, 7, 17], .branchA [(7, 28, [.active 0 0 [⟨11, 7499, false, 108, 0, 100⟩, ⟨13, 12136, false, 74, 0, 100⟩] [] (.k3 [(0, 2000, [(0, 1000, [])])])])]),
  ([3, 3, 5, 5, 15, 15], .branchA [(5, 11, [.active 0 0 [⟨11, 8829, false, 162, 0, 100⟩, ⟨13, 11988, false, 125, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [[0, 1]])])])])])]),
  ([3, 3, 5, 5, 13, 15], .branchA [(5, 10, [.active 0 0 [⟨11, 10089, false, 108, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]
def verifV5Hi_20_6_20 : List (List ℕ) := [[3, 3, 5, 5, 19, 19], [3, 3, 3, 5, 19, 19], [3, 3, 5, 5, 17, 19], [3, 3, 3, 5, 17, 19], [3, 3, 5, 5, 15, 19], [3, 3, 3, 5, 15, 19], [3, 3, 5, 5, 13, 19], [3, 3, 3, 5, 13, 19], [3, 3, 3, 7, 9, 19], [3, 3, 5, 7, 7, 19], [3, 3, 5, 5, 17, 17], [3, 3, 3, 5, 17, 17], [3, 3, 5, 5, 15, 17], [3, 3, 3, 5, 15, 17], [3, 3, 3, 5, 15, 15]]
theorem scCapV5Hi_20_6_20_ok : checkProfileSCConeV5Ultra 6 20 30000 12008 1000 certsV5Hi_20_6_20 (fun s => verifV5Hi_20_6_20.any (· == s)) = true := by decide +kernel
private lemma gRefV5Hi_20_6_20 : ∀ s : List ℕ, verifV5Hi_20_6_20.any (· == s) = true → s.prod ≤ 4 * 30000 ∧ ProfileRefuted 20 30000 12008 1000 s := by
  intro s hs
  simp only [verifV5Hi_20_6_20, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs
  rcases hs with ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gram4_refuted (by omega) g4v5Hi_23_ok
  · exact gram4_refuted (by omega) g4v5Hi_24_ok
  · exact gram4_refuted (by omega) g4v5Hi_25_ok
  · exact gram4_refuted (by omega) g4v5Hi_26_ok
  · exact gram4_refuted (by omega) g4v5Hi_27_ok
  · exact gram4_refuted (by omega) g4v5Hi_28_ok
  · exact gram4_refuted (by omega) g4v5Hi_29_ok
  · exact gram3_refuted (by omega) g3v5Hi_12_ok
  · exact gram3_refuted (by omega) g3v5Hi_13_ok
  · exact g5Any_refuted (by omega) anchorsV5_20_ok (by decide +kernel)
  · exact gram4_refuted (by omega) g4v5Hi_30_ok
  · exact gram4_refuted (by omega) g4v5Hi_31_ok
  · exact gram4_refuted (by omega) g4v5Hi_32_ok
  · exact gram3_refuted (by omega) g3v5Hi_14_ok
  · exact gram3_refuted (by omega) g3v5Hi_15_ok

/-! ## §3. Hadamard Fallback Helper & Stacked `HasCapSound` Exports -/

private lemma rankR_det_hadamard_v5Hi {a r : ℕ} (_hra : r + 1 ≤ a)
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

/-- High-`a` `r = 6` pure-kernel `SpecConeV5` cap table for `n = 19` (`k = 20`). -/
def scCapV5Hi_19_r6 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 18 => 35000
  | 6, 19 => 35000
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV5Hi_19_r6_sound_range : HasCapSoundRange 19 6 6 scCapV5Hi_19_r6 := by
  have hδ_lo : (10431 : ℝ) / (1000 : ℝ) ≤ rieszDelta 19 := by
    have h := rieszDelta_nineteen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 19 ≤ ((10433 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_nineteen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5Hi_19_r6 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 := by omega
  subst hrc
  by_cases ha18 : a = 18
  · subst ha18
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5Hi_19_6_18_ok) gRefV5Hi_19_6_18 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha19 : a = 19
  · subst ha19
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5Hi_19_6_19_ok) gRefV5Hi_19_6_19 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV5Hi_19_r6 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV5Hi_19_r6; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v5Hi hra hh_O hh_li

/-- Stacked `SpecConeV5` cap for `n = 19` (`k = 20`) including high-`a` `r = 6` upgrades. -/
def scCapConeV5Hi_19Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV5_19Full scCapV5Hi_19_r6

theorem scCapConeV5Hi_19Full_sound : HasCapSound 19 scCapConeV5Hi_19Full :=
  hasCapSound_minOnRange scCapConeV5_19Full_sound scCapV5Hi_19_r6_sound_range

theorem scCapConeV5Hi_19Full_le (r a : ℕ) : scCapConeV5Hi_19Full r a ≤ scCapConeV5_19Full r a :=
  minCapOnRange_le_base _ _ _ _ r a

/-- High-`a` `r = 6` pure-kernel `SpecConeV5` cap table for `n = 20` (`k = 21`). -/
def scCapV5Hi_20_r6 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 19 => 30000
  | 6, 20 => 30000
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV5Hi_20_r6_sound_range : HasCapSoundRange 20 6 6 scCapV5Hi_20_r6 := by
  have hδ_lo : (12008 : ℝ) / (1000 : ℝ) ≤ rieszDelta 20 := by
    have h := rieszDelta_twenty_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 20 ≤ ((12010 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_twenty_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5Hi_20_r6 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 := by omega
  subst hrc
  by_cases ha19 : a = 19
  · subst ha19
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5Hi_20_6_19_ok) gRefV5Hi_20_6_19 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha20 : a = 20
  · subst ha20
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) (checkProfileSCConeV5_of_ultra scCapV5Hi_20_6_20_ok) gRefV5Hi_20_6_20 hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV5Hi_20_r6 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV5Hi_20_r6; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v5Hi hra hh_O hh_li

/-- Stacked `SpecConeV5` cap for `n = 20` (`k = 21`) including high-`a` `r = 6` upgrades. -/
def scCapConeV5Hi_20Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV5_20Full scCapV5Hi_20_r6

theorem scCapConeV5Hi_20Full_sound : HasCapSound 20 scCapConeV5Hi_20Full :=
  hasCapSound_minOnRange scCapConeV5_20Full_sound scCapV5Hi_20_r6_sound_range

theorem scCapConeV5Hi_20Full_le (r a : ℕ) : scCapConeV5Hi_20Full r a ≤ scCapConeV5_20Full r a :=
  minCapOnRange_le_base _ _ _ _ r a

end LonelyRunner.RelationCapsSpecConeV5
