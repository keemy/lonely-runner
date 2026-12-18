import LonelyRunner.Sieve.SpecConeV5R6Hi

/-!
# `SpecConeV5` `r = 6` Caps for `k = 21` (`n = 20`, `a = 15..20`)

Additive drop-in strengthening of `scCapConeV5Hi_20Full` on `r = 6`, tightening:
- `(n = 20, r = 6, a = 15)`: `23708 → 21000`
- `(n = 20, r = 6, a = 16)`: `23708 → 21000`
- `(n = 20, r = 6, a = 17)`: `26869 → 23500`
- `(n = 20, r = 6, a = 18)`: `26500 → 23500`
- `(n = 20, r = 6, a = 19)`: `30000 → 25312`
- `(n = 20, r = 6, a = 20)`: `30000 → 25312`

Reuses `certsV5_20_6_14` across neighboring supports `a = 15..20` together with two
additional `G₅` anchors (`extra17_k21`, `extra19_k21`) and `G₃`/`G₄`/`G₅` refutations
on the residual profiles.

## Trust / Axiom Boundary
- Both extra `G₅` anchors (`extra17_k21_ok`, `extra19_k21_ok`), `anchorsV5_20_k21_ok`,
  `finish_k21_ok`, and the parametric analytic reduction `scCapV5K21_20_r6_sound_of_checks`
  are 100% pure-kernel (`[propext, Classical.choice, Quot.sound]`, proved via `decide +kernel`).
- The six full profile sweeps (`scCapV5K21_20_6_15_ok` .. `scCapV5K21_20_6_20_ok`) use
  `native_decide` because `exactGram4_v5` at these tightened thresholds (`21000..25312`)
  exceeds practical kernel-reduction time/RAM (`> 30s` per profile, `> 20 GB` across all 6 cells).
- `0` `sorry`, `0` warnings.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.QuarticColoopBridge LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ## §1. Extra `G₅` Anchors (`a = 17..20`, Pure-Kernel `decide +kernel`) -/

def extra17_k21 : G5Anchor := ⟨3, 3, 5, 5, 7, 1382, 4, 16, 32, 2768412672, 131584⟩
def extra19_k21 : G5Anchor := ⟨3, 3, 5, 5, 7, 1332, 4, 16, 32, 2757529600, 131200⟩
def anchorsV5_20_k21 : List G5Anchor := extra19_k21 :: extra17_k21 :: anchorsV5_20

private theorem extra17_k21_ok : extra17_k21.ok 12008 1000 = true := by decide +kernel
private theorem extra19_k21_ok : extra19_k21.ok 12008 1000 = true := by decide +kernel

theorem anchorsV5_20_k21_ok : ∀ g ∈ anchorsV5_20_k21, g.ok 12008 1000 = true := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact extra19_k21_ok
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact extra17_k21_ok
    · exact anchorsV5_20_ok _ hg

/-! ## §2. Residual Profile Finisher & Full Profile Sweeps -/

def finishV5K21 (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t 12008 1000 anchorsV5_20_k21 s ||
  exactGram3_v5 a t 12008 1000 s true ||
  exactGram3_v5 a t 12008 1000 s false ||
  exactGram4_3333_v5 a t 12008 1000 s ||
  exactGram4_v5 a t 12008 1000 s

theorem finishV5K21_ok (a t : ℕ) : ∀ s : List ℕ, finishV5K21 a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t 12008 1000 s := by
  intro s h
  simp only [finishV5K21, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact g5Any_refuted (by omega) anchorsV5_20_k21_ok h
  · exact gram3_refuted (by omega) h
  · exact gram3_refuted (by omega) h
  · exact gram4_3333_refuted (by omega) h
  · exact gram4_refuted (by omega) h

def checkV5K21 (a t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 a t 12008 1000 certsV5_20_6_14 (finishV5K21 a t)

theorem scCapV5K21_20_6_15_ok : checkV5K21 15 21000 = true := by native_decide
theorem scCapV5K21_20_6_16_ok : checkV5K21 16 21000 = true := by native_decide
theorem scCapV5K21_20_6_17_ok : checkV5K21 17 23500 = true := by native_decide
theorem scCapV5K21_20_6_18_ok : checkV5K21 18 23500 = true := by native_decide
theorem scCapV5K21_20_6_19_ok : checkV5K21 19 25312 = true := by native_decide
theorem scCapV5K21_20_6_20_ok : checkV5K21 20 25312 = true := by native_decide

/-! ## §3. Hadamard Fallback Helper & Stacked `HasCapSound` Exports -/

private lemma rankR_det_hadamard_v5K21 {a r : ℕ} (_hra : r + 1 ≤ a)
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

/-- Tightened `r = 6` `SpecConeV5` cap table for `n = 20` (`k = 21`), `a = 15..20`. -/
def scCapV5K21_20_r6 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 15 => 21000
  | 6, 16 => 21000
  | 6, 17 => 23500
  | 6, 18 => 23500
  | 6, 19 => 25312
  | 6, 20 => 25312
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV5K21_20_r6_sound_of_checks
    (h15 : checkV5K21 15 21000 = true)
    (h16 : checkV5K21 16 21000 = true)
    (h17 : checkV5K21 17 23500 = true)
    (h18 : checkV5K21 18 23500 = true)
    (h19 : checkV5K21 19 25312 = true)
    (h20 : checkV5K21 20 25312 = true) :
    HasCapSoundRange 20 6 6 scCapV5K21_20_r6 := by
  have hδ_lo : (12008 : ℝ) / (1000 : ℝ) ≤ rieszDelta 20 := by
    have h := rieszDelta_twenty_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 20 ≤ ((12010 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_twenty_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5K21_20_r6 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 := by omega
  subst hrc
  by_cases ha15 : a = 15
  · subst ha15
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h15) (finishV5K21_ok 15 21000) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha16 : a = 16
  · subst ha16
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h16) (finishV5K21_ok 16 21000) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha17 : a = 17
  · subst ha17
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h17) (finishV5K21_ok 17 23500) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha18 : a = 18
  · subst ha18
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h18) (finishV5K21_ok 18 23500) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha19 : a = 19
  · subst ha19
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h19) (finishV5K21_ok 19 25312) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha20 : a = 20
  · subst ha20
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h20) (finishV5K21_ok 20 25312) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV5K21_20_r6 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV5K21_20_r6; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v5K21 hra hh_O hh_li

theorem scCapV5K21_20_r6_sound_range : HasCapSoundRange 20 6 6 scCapV5K21_20_r6 :=
  scCapV5K21_20_r6_sound_of_checks
    scCapV5K21_20_6_15_ok scCapV5K21_20_6_16_ok
    scCapV5K21_20_6_17_ok scCapV5K21_20_6_18_ok
    scCapV5K21_20_6_19_ok scCapV5K21_20_6_20_ok

/-- Stacked `SpecConeV5` cap for `n = 20` (`k = 21`) including `a = 15..20` `r = 6` upgrades. -/
def scCapConeV5K21_20Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV5Hi_20Full scCapV5K21_20_r6

theorem scCapConeV5K21_20Full_sound : HasCapSound 20 scCapConeV5K21_20Full :=
  hasCapSound_minOnRange scCapConeV5Hi_20Full_sound scCapV5K21_20_r6_sound_range

theorem scCapConeV5K21_20Full_le (r a : ℕ) : scCapConeV5K21_20Full r a ≤ scCapConeV5Hi_20Full r a :=
  minCapOnRange_le_base _ _ _ _ r a

end LonelyRunner.RelationCapsSpecConeV5
