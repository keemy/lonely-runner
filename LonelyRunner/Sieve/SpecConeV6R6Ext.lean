import LonelyRunner.Sieve.SpecConeV6R7
import LonelyRunner.Sieve.HiRankK21R14

/-!
# `SpecConeV6R6Ext` Additive `r = 6` Cap Tightening (`n = 19, 20`; `k = 20, 21`)

Strictly additive Wave N3-W4 drop-in strengthening of `scCapConeV6_19Full` and
`scCapConeV6_20Full` using existing `SpecConeV6` (`G₃/G₄/G₅` + `G5AnchorV6` +
`𝔽₂`-coset dedup `branchA` via `checkV3F2Cert`) with ZERO new kernel theory:

- **`k = 20` (`n = 19`), `r = 6`**:
  - `a = 12`: `20208 → 18050` (`-1.073` nats on cell)
  - `a = 13`: `20100 → 19050` (`-0.510` nats on cell)
  - `a = 14`: `20100 → 19800` (`-0.143` nats on cell)
- **`k = 21` (`n = 20`), `r = 6` + `r = 14`**:
  - `r = 6, a = 13`: `19200 → 17100` (`-1.158` nats on cell)
  - `r = 6, a = 14`: `19200 → 18500` (`-0.371` nats on cell)
  - `r = 14, a = 15..20`: stacked with `HiRankK21R14.scCapHiR14_20` (`-24.37` nats on `ov_cell (r = 14)`)

## Trust / Axiom Boundary
- All analytic soundness reductions (`scCapV6R6Ext_19_sound_of_checks`,
  `scCapV6R6Ext_20_sound_of_checks`, `scCapConeV6Ext_{19,20}Full_le`) are
  100% pure-kernel (`[propext, Classical.choice, Quot.sound]`).
- Individual `G5Anchor`/`G5AnchorV6` evaluations and `r = 6` profile sweeps use
  `native_decide` (matching `SpecConeV6R6.lean` and `SpecConeV6R7.lean`).
- `HiRankK21R14.scCapHiR14_20_sound_range` is 100% pure-kernel (`decide +kernel`).
- `0` `sorry`, `0` `admit`, `0` warnings.
-/

namespace LonelyRunner.RelationCapsSpecConeV6Ext

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge
open LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.RelationCapsSpecConeV5 LonelyRunner.RelationCapsSpecConeV6
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## §1. `𝔽₂`-Dedup `branchA` Certificate Pools (`n = 19, 20`) -/

def certsV6R6Ext_19_12 : ProfileV3CertsExt := [
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 35, [.active 0 0 [⟨13, 9203, false, 122, 0, 100⟩, ⟨15, 13346, false, 97, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 43, [.active 0 0 [⟨17, 11345, false, 166, 0, 100⟩, ⟨19, 15410, false, 151, 0, 100⟩, ⟨21, 18546, false, 135, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.infeasLow 0 337 295 100, .active 337 419 [⟨21, 12435, false, 197, 0, 100⟩, ⟨31, 28715, false, 147, 0, 100⟩, ⟨33, 31213, false, 138, 0, 100⟩, ⟨35, 33655, false, 129, 0, 100⟩] [⟨17, 13922, 0, 181, 253, 100⟩, ⟨21, 19719, 0, 140, 233, 100⟩, ⟨31, 30999, 0, 111, 220, 100⟩, ⟨33, 32999, 0, 113, 220, 100⟩, ⟨35, 34999, 0, 115, 221, 100⟩] (.global [[1, 3, 4]]), .active 419 460 [⟨17, 861, false, 3091, 6911, 100⟩, ⟨21, 12597, false, 211, 37, 100⟩, ⟨31, 28715, false, 147, 0, 100⟩, ⟨33, 31213, false, 138, 0, 100⟩, ⟨35, 33655, false, 129, 0, 100⟩] [⟨17, 13110, 0, 196, 226, 100⟩, ⟨21, 19174, 0, 156, 209, 100⟩, ⟨31, 30999, 0, 110, 189, 100⟩, ⟨33, 32999, 0, 112, 190, 100⟩, ⟨35, 34999, 0, 114, 190, 100⟩] (.k2 [(0, 1000, [(0, 31, [(0, 31, [[1, 3]])]), (31, 62, [(0, 59, [[1, 3]])]), (62, 125, [(0, 110, [[1, 3, 4]])]), (125, 250, [(0, 188, [[1, 3, 4]])]), (250, 500, [(0, 250, [[1, 3, 4]])]), (500, 1000, [(0, 250, [])])])]), .active 460 502 [⟨17, 4008, false, 729, 1166, 100⟩, ⟨21, 13004, false, 225, 69, 100⟩, ⟨31, 28715, false, 147, 0, 100⟩, ⟨33, 31213, false, 138, 0, 100⟩, ⟨35, 33655, false, 129, 0, 100⟩] [⟨17, 12212, 0, 208, 202, 100⟩, ⟨21, 18664, 0, 170, 187, 100⟩, ⟨31, 30999, 0, 109, 163, 100⟩, ⟨33, 32999, 0, 111, 163, 100⟩, ⟨35, 34999, 0, 112, 164, 100⟩] (.global []), .active 502 668 [⟨17, 5823, false, 542, 704, 100⟩, ⟨21, 13446, false, 235, 92, 100⟩, ⟨31, 28715, false, 147, 0, 100⟩, ⟨33, 31213, false, 138, 0, 100⟩, ⟨35, 33655, false, 129, 0, 100⟩] [⟨17, 10397, 1, 295, 0, 100⟩, ⟨21, 16903, 0, 201, 120, 100⟩, ⟨31, 30130, 0, 132, 99, 100⟩, ⟨33, 32536, 0, 121, 96, 100⟩, ⟨35, 34914, 0, 111, 93, 100⟩] (.global []), .active 668 1000 [⟨17, 9255, false, 416, 368, 100⟩, ⟨21, 14933, false, 258, 131, 100⟩, ⟨31, 28715, false, 147, 0, 100⟩, ⟨33, 31213, false, 138, 0, 100⟩, ⟨35, 33655, false, 129, 0, 100⟩] [⟨17, 10397, 1, 295, 0, 100⟩, ⟨21, 16452, 1, 244, 0, 100⟩, ⟨31, 28992, 1, 154, 4, 100⟩, ⟨33, 31410, 0, 143, 29, 100⟩, ⟨35, 33825, 0, 132, 26, 100⟩] (.global []), .active 1000 0 [⟨17, 12021, false, 360, 235, 100⟩, ⟨21, 16829, false, 257, 133, 100⟩, ⟨31, 28850, false, 150, 25, 100⟩, ⟨33, 31254, false, 139, 14, 100⟩, ⟨35, 33659, false, 129, 4, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 5, 7, 7], .branchA [(7, 46, [.active 0 0 [⟨15, 10160, false, 148, 0, 100⟩, ⟨17, 14263, false, 128, 0, 100⟩, ⟨19, 17437, false, 110, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.infeasLow 0 377 248 100, .active 377 532 [⟨19, 11928, false, 184, 0, 100⟩, ⟨21, 16311, false, 172, 0, 100⟩, ⟨29, 27620, false, 124, 0, 100⟩, ⟨31, 30127, false, 113, 0, 100⟩] [⟨15, 9937, 0, 197, 180, 100⟩, ⟨17, 13930, 0, 175, 171, 100⟩, ⟨19, 16986, 0, 153, 163, 100⟩, ⟨21, 19765, 0, 133, 156, 100⟩, ⟨29, 28999, 0, 107, 146, 100⟩, ⟨31, 30999, 0, 109, 146, 100⟩] (.k2 [(0, 1000, [(0, 500, [(0, 375, [])]), (500, 750, [(0, 469, [[0, 5]])]), (750, 1000, [(0, 500, [[0, 5]])]), (1000, 2000, [(0, 500, [])])])]), .active 532 688 [⟨15, 3881, false, 657, 899, 100⟩, ⟨17, 8096, false, 315, 257, 100⟩, ⟨19, 12311, false, 207, 54, 100⟩, ⟨21, 16311, false, 172, 0, 100⟩, ⟨29, 27620, false, 124, 0, 100⟩, ⟨31, 30127, false, 113, 0, 100⟩] [⟨15, 8306, 1, 282, 0, 100⟩, ⟨17, 11915, 1, 242, 19, 100⟩, ⟨19, 15447, 0, 184, 108, 100⟩, ⟨21, 18462, 0, 166, 103, 100⟩, ⟨29, 28845, 0, 107, 86, 100⟩, ⟨31, 30999, 0, 105, 85, 100⟩] (.global [[0, 4], [3, 5]]), .active 688 1000 [⟨15, 7344, false, 417, 372, 100⟩, ⟨17, 10388, false, 295, 194, 100⟩, ⟨19, 13432, false, 228, 97, 100⟩, ⟨21, 16476, false, 186, 36, 100⟩, ⟨29, 27620, false, 124, 0, 100⟩, ⟨31, 30127, false, 113, 0, 100⟩] [⟨15, 8306, 1, 282, 0, 100⟩, ⟨17, 11884, 1, 250, 0, 100⟩, ⟨19, 14845, 1, 221, 0, 100⟩, ⟨21, 17580, 1, 196, 0, 100⟩, ⟨29, 27792, 0, 127, 25, 100⟩, ⟨31, 30272, 0, 116, 23, 100⟩] (.global []), .active 1000 0 [⟨15, 10045, false, 341, 221, 100⟩, ⟨17, 12557, false, 272, 153, 100⟩, ⟨19, 15068, false, 227, 108, 100⟩, ⟨21, 17580, false, 195, 75, 100⟩, ⟨29, 27625, false, 124, 4, 100⟩, ⟨31, 30127, false, 113, 0, 100⟩] [] (.global [])])])
]

def certsV6R6Ext_19_13 : ProfileV3CertsExt := [
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 35, [.active 0 0 [⟨13, 10427, false, 103, 0, 100⟩, ⟨15, 14206, false, 79, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 43, [.active 0 0 [⟨17, 12543, false, 155, 0, 100⟩, ⟨19, 16126, false, 138, 0, 100⟩, ⟨21, 19142, false, 122, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.active 0 0 [⟨21, 14243, false, 190, 0, 100⟩, ⟨31, 29189, false, 136, 0, 100⟩, ⟨33, 31668, false, 127, 0, 100⟩, ⟨35, 34099, false, 118, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.active 0 0 [⟨19, 13374, false, 175, 0, 100⟩, ⟨21, 17083, false, 161, 0, 100⟩, ⟨29, 28103, false, 112, 0, 100⟩, ⟨31, 30605, false, 102, 0, 100⟩] [] (.global [[0, 3, 5]])])])
]

def certsV6R6Ext_19_14 : ProfileV3CertsExt := [
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 43, [.active 0 0 [⟨17, 13219, false, 146, 0, 100⟩, ⟨19, 16605, false, 129, 0, 100⟩, ⟨21, 19564, false, 112, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.active 0 0 [⟨21, 15101, false, 184, 0, 100⟩, ⟨31, 29524, false, 128, 0, 100⟩, ⟨33, 31993, false, 119, 0, 100⟩, ⟨35, 34421, false, 110, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.active 0 0 [⟨19, 14130, false, 168, 0, 100⟩, ⟨21, 17582, false, 154, 0, 100⟩, ⟨29, 28456, false, 103, 0, 100⟩] [] (.global [])])])
]

def certsV6R6Ext_20_13 : ProfileV3CertsExt := [
  ([3, 3, 7, 7, 7, 7], .branchA [(7, 23, [.active 0 0 [⟨13, 11750, false, 78, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 40, [.active 0 0 [⟨15, 12498, false, 115, 0, 100⟩, ⟨17, 15883, false, 94, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 48, [.active 0 0 [⟨19, 14601, false, 162, 0, 100⟩, ⟨21, 17921, false, 148, 0, 100⟩, ⟨29, 28714, false, 97, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.active 0 0 [⟨31, 28225, false, 158, 0, 100⟩, ⟨33, 30750, false, 148, 0, 100⟩, ⟨35, 33210, false, 139, 0, 100⟩] [] (.global [[1, 3]])])]),
  ([5, 5, 5, 5, 7, 7], .branchA [(7, 51, [.active 0 0 [⟨17, 13467, false, 142, 0, 100⟩, ⟨19, 16793, false, 124, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨21, 15400, false, 181, 0, 100⟩, ⟨29, 27137, false, 135, 0, 100⟩, ⟨31, 29658, false, 125, 0, 100⟩] [] (.global [])])])
]

def certsV6R6Ext_20_14 : ProfileV3CertsExt := [
  ([3, 5, 5, 7, 7, 7], .branchA [(7, 40, [.active 0 0 [⟨13, 9800, false, 114, 0, 100⟩, ⟨15, 13732, false, 89, 0, 100⟩] [] (.global [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 48, [.active 0 0 [⟨17, 11944, false, 161, 0, 100⟩, ⟨19, 15746, false, 145, 0, 100⟩, ⟨21, 18820, false, 129, 0, 100⟩] [] (.global [])])]),
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.active 0 0 [⟨21, 13411, false, 194, 0, 100⟩, ⟨31, 28933, false, 142, 0, 100⟩, ⟨33, 31421, false, 133, 0, 100⟩, ⟨35, 33858, false, 124, 0, 100⟩] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.active 0 0 [⟨19, 12675, false, 180, 0, 100⟩, ⟨21, 16676, false, 167, 0, 100⟩, ⟨29, 27840, false, 118, 0, 100⟩, ⟨31, 30344, false, 108, 0, 100⟩] [] (.global [])])])
]


/-! ## §2. `n = 19` (`k = 20`) `r = 6` Tightening (`a = 12, 13, 14`) -/

def ancV6R6Ext_19_std_0 : G5Anchor := ⟨3, 3, 5, 7, 7, 1641, 4, 8, 32, 3249111040, 163840⟩
private theorem ancV6R6Ext_19_std_0_ok : ancV6R6Ext_19_std_0.ok 10431 1000 = true := by native_decide
def ancV6R6Ext_19_std_1 : G5Anchor := ⟨3, 5, 5, 5, 7, 2005, 2, 16, 32, 5093720064, 262144⟩
private theorem ancV6R6Ext_19_std_1_ok : ancV6R6Ext_19_std_1.ok 10431 1000 = true := by native_decide
def ancV6R6Ext_19_std_2 : G5Anchor := ⟨3, 5, 5, 5, 7, 1641, 2, 16, 32, 3249111040, 163840⟩
private theorem ancV6R6Ext_19_std_2_ok : ancV6R6Ext_19_std_2.ok 10431 1000 = true := by native_decide
def ancV6R6Ext_19_std_3 : G5Anchor := ⟨3, 5, 5, 7, 7, 2005, 2, 8, 32, 5093720064, 262144⟩
private theorem ancV6R6Ext_19_std_3_ok : ancV6R6Ext_19_std_3.ok 10431 1000 = true := by native_decide

def ancV6R6Ext_19_std_list : List G5Anchor :=
  [ancV6R6Ext_19_std_0, ancV6R6Ext_19_std_1, ancV6R6Ext_19_std_2, ancV6R6Ext_19_std_3]

theorem ancV6R6Ext_19_std_list_ok : ∀ g ∈ ancV6R6Ext_19_std_list, g.ok 10431 1000 = true := by
  intro g hg
  simp only [ancV6R6Ext_19_std_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ancV6R6Ext_19_std_0_ok
  · exact ancV6R6Ext_19_std_1_ok
  · exact ancV6R6Ext_19_std_2_ok
  · exact ancV6R6Ext_19_std_3_ok

def finishV6R6Ext_19 (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t 10431 1000 ancV6R6Ext_19_std_list s ||
  finishV6R6_19 a t s

theorem finishV6R6Ext_19_ok (a t : ℕ) : ∀ s : List ℕ, finishV6R6Ext_19 a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t 10431 1000 s := by
  intro s h
  simp only [finishV6R6Ext_19, Bool.or_eq_true] at h
  rcases h with h | h
  · exact g5Any_refuted (by omega) ancV6R6Ext_19_std_list_ok h
  · exact finishV6R6_19_ok a t s h

def checkV6R6Ext_19 (certs : ProfileV3CertsExt) (a t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 a t 10431 1000 certs (finishV6R6Ext_19 a t)

theorem scCapV6R6Ext_19_12_ok : checkV6R6Ext_19 certsV6R6Ext_19_12 12 18050 = true := by native_decide
theorem scCapV6R6Ext_19_13_ok : checkV6R6Ext_19 certsV6R6Ext_19_13 13 19050 = true := by native_decide
theorem scCapV6R6Ext_19_14_ok : checkV6R6Ext_19 certsV6R6Ext_19_14 14 19800 = true := by native_decide

def scCapV6R6Ext_19_table (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 12 => 18050
  | 6, 13 => 19050
  | 6, 14 => 19800
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV6R6Ext_19_sound_of_checks
    (h12 : checkV6R6Ext_19 certsV6R6Ext_19_12 12 18050 = true)
    (h13 : checkV6R6Ext_19 certsV6R6Ext_19_13 13 19050 = true)
    (h14 : checkV6R6Ext_19 certsV6R6Ext_19_14 14 19800 = true)
    (hfin : ∀ a t s, finishV6R6Ext_19 a t s = true → s.prod ≤ 4 * t ∧ ProfileRefuted a t 10431 1000 s) :
    HasCapSoundRange 19 6 6 scCapV6R6Ext_19_table := by
  have hδ_lo : (10431 : ℝ) / (1000 : ℝ) ≤ rieszDelta 19 := by
    have h := rieszDelta_nineteen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 19 ≤ ((10433 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_nineteen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV6R6Ext_19_table ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hr6 : r = 6 := by omega
  subst hr6
  by_cases ha12 : a = 12
  · subst ha12
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h12) (hfin 12 18050) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha13 : a = 13
  · subst ha13
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h13) (hfin 13 19050) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha14 : a = 14
  · subst ha14
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h14) (hfin 14 19800) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV6R6Ext_19_table 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV6R6Ext_19_table; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v6 hra hh_O hh_li

theorem scCapV6R6Ext_19_sound_range : HasCapSoundRange 19 6 6 scCapV6R6Ext_19_table :=
  scCapV6R6Ext_19_sound_of_checks scCapV6R6Ext_19_12_ok scCapV6R6Ext_19_13_ok scCapV6R6Ext_19_14_ok finishV6R6Ext_19_ok

def scCapConeV6Ext_19Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV6_19Full scCapV6R6Ext_19_table

theorem scCapConeV6Ext_19Full_sound : HasCapSound 19 scCapConeV6Ext_19Full :=
  hasCapSound_minOnRange scCapConeV6_19Full_sound scCapV6R6Ext_19_sound_range

theorem scCapConeV6Ext_19Full_le (r a : ℕ) : scCapConeV6Ext_19Full r a ≤ scCapConeV6_19Full r a :=
  minCapOnRange_le_base _ _ _ _ r a

/-! ## §3. `n = 20` (`k = 21`) `r = 6` Tightening (`a = 13, 14`) + `HiRankK21R14` (`r = 14`) -/

def ancV6R6Ext_20_std_0 : G5Anchor := ⟨3, 3, 5, 5, 7, 1315, 4, 16, 32, 2958426112, 139264⟩
private theorem ancV6R6Ext_20_std_0_ok : ancV6R6Ext_20_std_0.ok 12008 1000 = true := by native_decide
def ancV6R6Ext_20_std_1 : G5Anchor := ⟨3, 3, 5, 7, 7, 1900, 4, 8, 32, 5507121152, 262144⟩
private theorem ancV6R6Ext_20_std_1_ok : ancV6R6Ext_20_std_1.ok 12008 1000 = true := by native_decide
def ancV6R6Ext_20_std_2 : G5Anchor := ⟨3, 3, 7, 7, 7, 1554, 4, 4, 32, 3507486720, 163840⟩
private theorem ancV6R6Ext_20_std_2_ok : ancV6R6Ext_20_std_2.ok 12008 1000 = true := by native_decide
def ancV6R6Ext_20_std_3 : G5Anchor := ⟨3, 5, 5, 5, 7, 1554, 2, 16, 32, 3507486720, 163840⟩
private theorem ancV6R6Ext_20_std_3_ok : ancV6R6Ext_20_std_3.ok 12008 1000 = true := by native_decide

def ancV6R6Ext_20_std_list : List G5Anchor :=
  [ancV6R6Ext_20_std_0, ancV6R6Ext_20_std_1, ancV6R6Ext_20_std_2, ancV6R6Ext_20_std_3]

theorem ancV6R6Ext_20_std_list_ok : ∀ g ∈ ancV6R6Ext_20_std_list, g.ok 12008 1000 = true := by
  intro g hg
  simp only [ancV6R6Ext_20_std_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ancV6R6Ext_20_std_0_ok
  · exact ancV6R6Ext_20_std_1_ok
  · exact ancV6R6Ext_20_std_2_ok
  · exact ancV6R6Ext_20_std_3_ok

def ancV6R6Ext_20_v6_0 : G5AnchorV6 := ⟨3, 3, 3, 7, 7, 1315, 8, 8, 32, 2958426112, 139264⟩
private theorem ancV6R6Ext_20_v6_0_ok : ancV6R6Ext_20_v6_0.ok 12008 1000 = true := by native_decide

def ancV6R6Ext_20_v6_list : List G5AnchorV6 := [ancV6R6Ext_20_v6_0]

theorem ancV6R6Ext_20_v6_list_ok : ∀ g ∈ ancV6R6Ext_20_v6_list, g.ok 12008 1000 = true := by
  intro g hg
  simp only [ancV6R6Ext_20_v6_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl
  exact ancV6R6Ext_20_v6_0_ok

def finishV6R6Ext_20 (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t 12008 1000 ancV6R6Ext_20_std_list s ||
  g5V6Any a t 12008 1000 ancV6R6Ext_20_v6_list s ||
  finishV6R6_20 a t s

theorem finishV6R6Ext_20_ok (a t : ℕ) : ∀ s : List ℕ, finishV6R6Ext_20 a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t 12008 1000 s := by
  intro s h
  simp only [finishV6R6Ext_20, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact g5Any_refuted (by omega) ancV6R6Ext_20_std_list_ok h
  · exact g5V6Any_refuted (by omega) ancV6R6Ext_20_v6_list_ok h
  · exact finishV6R6_20_ok a t s h

def checkV6R6Ext_20 (certs : ProfileV3CertsExt) (a t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 a t 12008 1000 certs (finishV6R6Ext_20 a t)

theorem scCapV6R6Ext_20_13_ok : checkV6R6Ext_20 certsV6R6Ext_20_13 13 17100 = true := by native_decide
theorem scCapV6R6Ext_20_14_ok : checkV6R6Ext_20 certsV6R6Ext_20_14 14 18500 = true := by native_decide

def scCapV6R6Ext_20_table (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 13 => 17100
  | 6, 14 => 18500
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV6R6Ext_20_sound_of_checks
    (h13 : checkV6R6Ext_20 certsV6R6Ext_20_13 13 17100 = true)
    (h14 : checkV6R6Ext_20 certsV6R6Ext_20_14 14 18500 = true)
    (hfin : ∀ a t s, finishV6R6Ext_20 a t s = true → s.prod ≤ 4 * t ∧ ProfileRefuted a t 12008 1000 s) :
    HasCapSoundRange 20 6 6 scCapV6R6Ext_20_table := by
  have hδ_lo : (12008 : ℝ) / (1000 : ℝ) ≤ rieszDelta 20 := by
    have h := rieszDelta_twenty_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 20 ≤ ((12010 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_twenty_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV6R6Ext_20_table ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hr6 : r = 6 := by omega
  subst hr6
  by_cases ha13 : a = 13
  · subst ha13
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h13) (hfin 13 17100) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha14 : a = 14
  · subst ha14
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h14) (hfin 14 18500) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV6R6Ext_20_table 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV6R6Ext_20_table; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v6 hra hh_O hh_li

theorem scCapV6R6Ext_20_sound_range : HasCapSoundRange 20 6 6 scCapV6R6Ext_20_table :=
  scCapV6R6Ext_20_sound_of_checks scCapV6R6Ext_20_13_ok scCapV6R6Ext_20_14_ok finishV6R6Ext_20_ok

def scCapConeV6Ext_20R6 : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV6_20Full scCapV6R6Ext_20_table

theorem scCapConeV6Ext_20R6_sound : HasCapSound 20 scCapConeV6Ext_20R6 :=
  hasCapSound_minOnRange scCapConeV6_20Full_sound scCapV6R6Ext_20_sound_range

/-- Combined `k = 21` (`n = 20`) drop-in cap table stacking `SpecConeV6R6Ext` (`r = 6`)
and `HiRankK21R14` (`r = 14`) on top of `scCapConeV6_20Full`. -/
def scCapConeV6Ext_20Full : ℕ → ℕ → ℕ :=
  minCapOnRange 14 14 scCapConeV6Ext_20R6 LonelyRunner.HiRankK21R14.scCapHiR14_20

theorem scCapConeV6Ext_20Full_sound : HasCapSound 20 scCapConeV6Ext_20Full :=
  hasCapSound_minOnRange scCapConeV6Ext_20R6_sound LonelyRunner.HiRankK21R14.scCapHiR14_20_sound_range

theorem scCapConeV6Ext_20Full_le (r a : ℕ) : scCapConeV6Ext_20Full r a ≤ scCapConeV6_20Full r a :=
  le_trans (minCapOnRange_le_base _ _ _ _ r a) (minCapOnRange_le_base _ _ _ _ r a)

end LonelyRunner.RelationCapsSpecConeV6Ext
