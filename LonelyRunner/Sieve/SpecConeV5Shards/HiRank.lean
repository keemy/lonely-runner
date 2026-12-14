module

public import LonelyRunner.Sieve.SpecConeSound

@[expose] public section

/-!
# High-Rank (`r = 12, 13`) Pure-Kernel `SC` Gram-Determinant Caps (`n = 17..20`)

Verifies the `r = 12, 13` pure-kernel `scCap` rows for `n ∈ {17, 18, 19, 20}` using
`RelationCapsSpecCone.checkCapRowRangeConeUltra` (`decide +kernel`) and wraps them into
`SpecConeSound.HasCapSoundRange n 12 13` (`[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone LonelyRunner.SpecConeSound

/-- High-rank (`r = 12, 13`) pure-kernel `SC` cap table for `n = 17` (`k = 18`). -/
def scCapHi_17 (r a : ℕ) : ℕ :=
  match r with
  | 12 => lookupCap a [(13, 744837413463), (14, 1607173184331), (15, 5057797797195), (16, 5835920535225), (17, 23298085122481)]
  | 13 => lookupCap a [(14, 20893251396303), (15, 65751371363535), (16, 87538808028375), (17, 396067447082177)]
  | _ => 0

/-- High-rank (`r = 12, 13`) pure-kernel `SC` cap table for `n = 18` (`k = 19`). -/
def scCapHi_18 (r a : ℕ) : ℕ :=
  match r with
  | 12 => lookupCap a [(13, 744837413463), (14, 1314959878089), (15, 5057797797195), (16, 5835920535225), (17, 23298085122481), (18, 23298085122481)]
  | 13 => lookupCap a [(14, 17094478415157), (15, 65751371363535), (16, 87538808028375), (17, 396067447082177), (18, 396067447082177)]
  | _ => 0

/-- High-rank (`r = 12, 13`) pure-kernel `SC` cap table for `n = 19` (`k = 20`). -/
def scCapHi_19 (r a : ℕ) : ℕ :=
  match r with
  | 12 => lookupCap a [(13, 744837413463), (14, 1229457398481), (15, 5057797797195), (16, 5835920535225), (17, 23298085122481), (18, 23298085122481), (19, 23298085122481)]
  | 13 => lookupCap a [(14, 15982946180253), (15, 65751371363535), (16, 87538808028375), (17, 396067447082177), (18, 396067447082177), (19, 442663617327139)]
  | _ => 0

/-- High-rank (`r = 12, 13`) pure-kernel `SC` cap table for `n = 20` (`k = 21`). -/
def scCapHi_20 (r a : ℕ) : ℕ :=
  match r with
  | 12 => lookupCap a [(13, 744837413463), (14, 1195479479337), (15, 5057797797195), (16, 5835920535225), (17, 23298085122481), (18, 23298085122481), (19, 23298085122481), (20, 23298085122481)]
  | 13 => lookupCap a [(14, 15541233231381), (15, 65751371363535), (16, 87538808028375), (17, 396067447082177), (18, 396067447082177), (19, 442663617327139), (20, 442663617327139)]
  | _ => 0

theorem scCapHi_17_r12_ok : checkCapRowRangeConeUltra 17 12 7581 1000 scCapHi_17 = true := by decide +kernel
theorem scCapHi_17_r13_ok : checkCapRowRangeConeUltra 17 13 7581 1000 scCapHi_17 = true := by decide +kernel

theorem scCapHi_18_r12_ok : checkCapRowRangeConeUltra 18 12 8956 1000 scCapHi_18 = true := by decide +kernel
theorem scCapHi_18_r13_ok : checkCapRowRangeConeUltra 18 13 8956 1000 scCapHi_18 = true := by decide +kernel

theorem scCapHi_19_r12_ok : checkCapRowRangeConeUltra 19 12 10431 1000 scCapHi_19 = true := by decide +kernel
theorem scCapHi_19_r13_ok : checkCapRowRangeConeUltra 19 13 10431 1000 scCapHi_19 = true := by decide +kernel

theorem scCapHi_20_r12_ok : checkCapRowRangeConeUltra 20 12 12008 1000 scCapHi_20 = true := by decide +kernel
theorem scCapHi_20_r13_ok : checkCapRowRangeConeUltra 20 13 12008 1000 scCapHi_20 = true := by decide +kernel

private lemma checkProfileSCCone_of_rowRangeConeUltra {n r dNum dDen a : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hrow : checkCapRowRangeConeUltra n r dNum dDen capFn = true) (hra : r + 1 ≤ a) (han : a ≤ n) :
    checkProfileSCCone r a (capFn r a) dNum dDen = true := by
  unfold checkCapRowRangeConeUltra checkCapARangeConeUltra at hrow
  have ha : a ∈ (List.range (n + 1)).drop (r + 1) := by
    refine List.mem_iff_getElem.mpr ⟨a - (r + 1), by simp; omega, ?_⟩
    simp; omega
  exact checkProfileSCCone_of_ultra (List.all_eq_true.mp hrow a ha)

private theorem hasCapSoundRange_hi {n dNum dDen : ℕ} (hn : 2 ≤ n) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n) (cap : ℕ → ℕ → ℕ)
    (hr12 : checkCapRowRangeConeUltra n 12 dNum dDen cap = true)
    (hr13 : checkCapRowRangeConeUltra n 13 dNum dDen cap = true) :
    HasCapSoundRange n 12 13 cap := by
  refine hasCapSoundRange_of_rankR_det hn (by omega) (le_trans (by positivity) hδ) cap ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hchk : checkProfileSCCone r a (cap r a) dNum dDen = true := by
    have hcases : r = 12 ∨ r = 13 := by omega
    rcases hcases with rfl | rfl
    · exact checkProfileSCCone_of_rowRangeConeUltra hr12 hra han
    · exact checkProfileSCCone_of_rowRangeConeUltra hr13 hra han
  exact rankR_profile_det_le_of_checkCone (by omega) hra hdNum hdDen hchk hδ
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

theorem scCapHi_17_sound_range : HasCapSoundRange 17 12 13 scCapHi_17 :=
  hasCapSoundRange_hi (by omega) (by omega) (by omega)
    (by have h := rieszDelta_seventeen_ge; push_cast at h; exact h)
    scCapHi_17 scCapHi_17_r12_ok scCapHi_17_r13_ok

theorem scCapHi_18_sound_range : HasCapSoundRange 18 12 13 scCapHi_18 :=
  hasCapSoundRange_hi (by omega) (by omega) (by omega)
    (by have h := rieszDelta_eighteen_ge; push_cast at h; exact h)
    scCapHi_18 scCapHi_18_r12_ok scCapHi_18_r13_ok

theorem scCapHi_19_sound_range : HasCapSoundRange 19 12 13 scCapHi_19 :=
  hasCapSoundRange_hi (by omega) (by omega) (by omega)
    (by have h := rieszDelta_nineteen_ge; push_cast at h; exact h)
    scCapHi_19 scCapHi_19_r12_ok scCapHi_19_r13_ok

theorem scCapHi_20_sound_range : HasCapSoundRange 20 12 13 scCapHi_20 :=
  hasCapSoundRange_hi (by omega) (by omega) (by omega)
    (by have h := rieszDelta_twenty_ge; push_cast at h; exact h)
    scCapHi_20 scCapHi_20_r12_ok scCapHi_20_r13_ok

end LonelyRunner.RelationCapsSpecConeV5
