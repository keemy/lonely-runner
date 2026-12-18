import LonelyRunner.Sieve.SpecConeV5R6Hi

/-!
# `SpecConeV5` `k = 20` (`n = 19`) Rank-6 High-`a` Cap Tightening (`SpecConeV5R6K20`)

Additive strengthening of `scCapConeV5Hi_19Full` on `r = 6`, using neighboring-support
`ProfileV3CertsExt` reuse plus one extra `[3, 3, 7, 7, 7]` `G₅` anchor (`detMin = 1500`):
- `(n = 19, r = 6, a = 15)`: `27389 → 24000`
- `(n = 19, r = 6, a = 16)`: `27389 → 24000`
- `(n = 19, r = 6, a = 17)`: `31042 → 26000`
- `(n = 19, r = 6, a = 18)`: `35000 → 28500`
- `(n = 19, r = 6, a = 19)`: `35000 → 28500`

The analytic reduction is pure-kernel (zero `sorry`); the extra `G₅` anchor
(`anchorV5_19_k20_extra`) and the five profile-sweep checks use `native_decide`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.QuarticColoopBridge LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## §1. Extra `[3, 3, 7, 7, 7]` `G₅` Anchor (`detMin = 1500`) -/

def anchorV5_19_k20_extra : G5Anchor :=
  { d0 := 3, d1 := 3, d2 := 7, d3 := 7, d4 := 7, detMin := 1500,
    b3 := 4, b5 := 4, b7 := 32, abTail := 3249111040, mkTail := 163840 }

theorem anchorV5_19_k20_extra_ok : anchorV5_19_k20_extra.ok 10431 1000 = true := by
  native_decide

def anchorsV5_19_k20 : List G5Anchor :=
  anchorV5_19_k20_extra :: anchorsV5_19

theorem anchorsV5_19_k20_ok : ∀ g ∈ anchorsV5_19_k20, g.ok 10431 1000 = true := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg'
  · exact anchorV5_19_k20_extra_ok
  · exact anchorsV5_19_ok g hg'

/-! ## §2. Pooled Neighboring-Support Certificates and `G₃`/`G₄`/`G₅` Finisher -/

def certsV5K20_19_pool : ProfileV3CertsExt :=
  certsV5_19_6_13 ++ certsV5_19_6_15 ++ certsV5_19_6_17 ++ certsV5Hi_19_6_18 ++ certsV5Hi_19_6_19

def finishV5K20_19 (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t 10431 1000 anchorsV5_19_k20 s ||
  exactGram3_v5 a t 10431 1000 s true ||
  exactGram3_v5 a t 10431 1000 s false ||
  exactGram4_v5 a t 10431 1000 s

theorem finishV5K20_19_ok (a t : ℕ) : ∀ s : List ℕ, finishV5K20_19 a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t 10431 1000 s := by
  intro s h
  simp only [finishV5K20_19, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact g5Any_refuted (by omega) anchorsV5_19_k20_ok h
  · exact gram3_refuted (by omega) h
  · exact gram3_refuted (by omega) h
  · exact gram4_refuted (by omega) h

def checkV5K20_19 (a t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 a t 10431 1000 certsV5K20_19_pool (finishV5K20_19 a t)

theorem scCapV5K20_19_6_15_ok : checkV5K20_19 15 24000 = true := by native_decide
theorem scCapV5K20_19_6_16_ok : checkV5K20_19 16 24000 = true := by native_decide
theorem scCapV5K20_19_6_17_ok : checkV5K20_19 17 26000 = true := by native_decide
theorem scCapV5K20_19_6_18_ok : checkV5K20_19 18 28500 = true := by native_decide
theorem scCapV5K20_19_6_19_ok : checkV5K20_19 19 28500 = true := by native_decide

/-! ## §3. Soundness Assembly -/

private lemma rankR_det_hadamard_v5K20 {a r : ℕ} (_hra : r + 1 ≤ a)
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

/-- Tightened `r = 6, a = 15..19` `SpecConeV5` overlay for `n = 19` (`k = 20`). -/
def scCapV5K20_19_r6 (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 15 => 24000
  | 6, 16 => 24000
  | 6, 17 => 26000
  | 6, 18 => 28500
  | 6, 19 => 28500
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV5K20_19_r6_sound_range : HasCapSoundRange 19 6 6 scCapV5K20_19_r6 := by
  have hδ_lo : (10431 : ℝ) / (1000 : ℝ) ≤ rieszDelta 19 := by
    have h := rieszDelta_nineteen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 19 ≤ ((10433 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_nineteen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5K20_19_r6 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 := by omega
  subst hrc
  by_cases ha15 : a = 15
  · subst ha15
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra scCapV5K20_19_6_15_ok) (finishV5K20_19_ok 15 24000)
      hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha16 : a = 16
  · subst ha16
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra scCapV5K20_19_6_16_ok) (finishV5K20_19_ok 16 24000)
      hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha17 : a = 17
  · subst ha17
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra scCapV5K20_19_6_17_ok) (finishV5K20_19_ok 17 26000)
      hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha18 : a = 18
  · subst ha18
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra scCapV5K20_19_6_18_ok) (finishV5K20_19_ok 18 28500)
      hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha19 : a = 19
  · subst ha19
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra scCapV5K20_19_6_19_ok) (finishV5K20_19_ok 19 28500)
      hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV5K20_19_r6 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV5K20_19_r6; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v5K20 hra hh_O hh_li

/-- Stacked `SpecConeV5` cap for `n = 19` (`k = 20`) including `a = 15..19` `r = 6` upgrades. -/
def scCapConeV5K20_19Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV5Hi_19Full scCapV5K20_19_r6

theorem scCapConeV5K20_19Full_sound : HasCapSound 19 scCapConeV5K20_19Full :=
  hasCapSound_minOnRange scCapConeV5Hi_19Full_sound scCapV5K20_19_r6_sound_range

theorem scCapConeV5K20_19Full_le (r a : ℕ) :
    scCapConeV5K20_19Full r a ≤ scCapConeV5Hi_19Full r a :=
  minCapOnRange_le_base _ _ _ _ r a

end LonelyRunner.RelationCapsSpecConeV5
