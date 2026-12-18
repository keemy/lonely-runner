import LonelyRunner.Sieve.SpecConeV5R6Hi

/-!
# `SpecConeV5` `r = 6` Caps for `k = 19` (`n = 18`, `a = 15, 17`)

Additive drop-in strengthening of `scCapConeV5_18Full` on `r = 6`, tightening:
- `(n = 18, r = 6, a = 15)`: `32567 → 32058`
- `(n = 18, r = 6, a = 17)`: `51540 → 48318`

Reuses neighboring-support `SpecConeV5` certificates (`certsV5_18_6_13..16`) together with
`G₃`/`G₄`/`G₅` refutations on the residual profiles (Round 8 §§4–5).

## Trust / Axiom Boundary
- `finishV5K19_ok`, `anchorsV5_18_ok`, and the parametric analytic reduction
  `scCapV5K19_18_r6_sound_of_checks` are 100% pure-kernel (`[propext, Classical.choice, Quot.sound]`).
- The two full profile sweeps (`scCapV5K19_18_6_15_ok`, `scCapV5K19_18_6_17_ok`) use
  `native_decide` (matching `SpecConeV5R6K21`).
- `0` `sorry`, `0` warnings.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.QuarticColoopBridge LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ## §1. Residual Profile Finisher & Full Profile Sweeps -/

def finishV5K19 (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t 8956 1000 anchorsV5_18 s ||
  exactGram3_v5 a t 8956 1000 s true ||
  exactGram3_v5 a t 8956 1000 s false ||
  exactGram4_3333_v5 a t 8956 1000 s ||
  exactGram4_v5 a t 8956 1000 s

theorem finishV5K19_ok (a t : ℕ) : ∀ s : List ℕ, finishV5K19 a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t 8956 1000 s := by
  intro s h
  simp only [finishV5K19, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact g5Any_refuted (by omega) anchorsV5_18_ok h
  · exact gram3_refuted (by omega) h
  · exact gram3_refuted (by omega) h
  · exact gram4_3333_refuted (by omega) h
  · exact gram4_refuted (by omega) h

def checkV5K19_15 (t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 15 t 8956 1000
    (certsV5_18_6_13 ++ certsV5_18_6_14 ++ certsV5_18_6_15 ++ certsV5_18_6_16)
    (finishV5K19 15 t)

def checkV5K19_17 (t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 17 t 8956 1000 certsV5_18_6_16 (finishV5K19 17 t)

theorem scCapV5K19_18_6_15_ok : checkV5K19_15 32058 = true := by native_decide
theorem scCapV5K19_18_6_17_ok : checkV5K19_17 48318 = true := by native_decide

/-! ## §2. Hadamard Fallback Helper & Stacked `HasCapSound` Exports -/

private lemma rankR_det_hadamard_v5K19 {a r : ℕ} (_hra : r + 1 ≤ a)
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

/-- Tightened `r = 6` `SpecConeV5` cap table for `n = 18` (`k = 19`), `a = 15, 17`. -/
def scCapV5K19_18_r6 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 15 => 32058
  | 6, 17 => 48318
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV5K19_18_r6_sound_of_checks
    (h15 : checkV5K19_15 32058 = true)
    (h17 : checkV5K19_17 48318 = true) :
    HasCapSoundRange 18 6 6 scCapV5K19_18_r6 := by
  have hδ_lo : (8956 : ℝ) / (1000 : ℝ) ≤ rieszDelta 18 := by
    have h := rieszDelta_eighteen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 18 ≤ ((8958 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_eighteen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5K19_18_r6 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 := by omega
  subst hrc
  by_cases ha15 : a = 15
  · subst ha15
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h15) (finishV5K19_ok 15 32058) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha17 : a = 17
  · subst ha17
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h17) (finishV5K19_ok 17 48318) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV5K19_18_r6 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV5K19_18_r6; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v5K19 hra hh_O hh_li

theorem scCapV5K19_18_r6_sound_range : HasCapSoundRange 18 6 6 scCapV5K19_18_r6 :=
  scCapV5K19_18_r6_sound_of_checks scCapV5K19_18_6_15_ok scCapV5K19_18_6_17_ok

/-- Stacked `SpecConeV5` cap for `n = 18` (`k = 19`) including `a = 15, 17` `r = 6` upgrades. -/
def scCapConeV5K19_18Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV5_18Full scCapV5K19_18_r6

theorem scCapConeV5K19_18Full_sound : HasCapSound 18 scCapConeV5K19_18Full :=
  hasCapSound_minOnRange scCapConeV5_18Full_sound scCapV5K19_18_r6_sound_range

theorem scCapConeV5K19_18Full_le (r a : ℕ) : scCapConeV5K19_18Full r a ≤ scCapConeV5_18Full r a :=
  minCapOnRange_le_base _ _ _ _ r a

end LonelyRunner.RelationCapsSpecConeV5
