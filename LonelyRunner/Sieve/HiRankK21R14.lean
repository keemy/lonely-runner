module

public import LonelyRunner.Sieve.SpecConeSound

@[expose] public section

/-!
# High-Rank (`r = 14`) Pure-Kernel `SC` Gram-Determinant Cap for `k = 21` (`n = 20`)

Strictly additive module (zero edits to existing `.lean` files) verifying the `r = 14`
pure-kernel `SC` cap row for `n = 20` (`k = 21`, `a = 15..20`) via
`RelationCapsSpecCone.checkCapRowRangeConeUltra` (`decide +kernel`) and wrapping it into
`SpecConeSound.HasCapSoundRange 20 14 14` (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `native_decide`).

Tightens `(n = 20, r = 14, a = 15..20)` by `62×`–`1706×` below the Hadamard fallback
`19^14 = 799,006,685,782,884,121`:
- `a = 15`: `468,163,596,102,345` (`1706.7×` reduction)
- `a = 16`: `723,265,084,998,885` (`1104.7×` reduction)
- `a = 17`: `2,598,367,458,869,325` (`307.5×` reduction)
- `a = 18`: `2,944,816,453,385,235` (`271.3×` reduction)
- `a = 19`: `3,291,265,447,901,145` (`242.8×` reduction)
- `a = 20`: `12,844,887,451,171,875` (`62.2×` reduction)

This enables raising `k = 21`'s overflow threshold from `r_hi = 14` to `r_hi = 15`,
dropping the `ov_cell` wall by `-24.37` nats (`698.79 -> 674.42`).
-/

namespace LonelyRunner.HiRankK21R14

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone LonelyRunner.SpecConeSound

/-- High-rank (`r = 14`) pure-kernel `SC` cap table for `n = 20` (`k = 21`). -/
def scCapHiR14_20 (r a : ℕ) : ℕ :=
  match r with
  | 14 => lookupCap a
      [(15, 468163596102345), (16, 723265084998885), (17, 2598367458869325),
       (18, 2944816453385235), (19, 3291265447901145), (20, 12844887451171875)]
  | _ => 0

theorem scCapHiR14_20_r14_ok :
    checkCapRowRangeConeUltra 20 14 12008 1000 scCapHiR14_20 = true := by
  decide +kernel

private lemma checkProfileSCCone_of_rowRangeConeUltra {n r dNum dDen a : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hrow : checkCapRowRangeConeUltra n r dNum dDen capFn = true) (hra : r + 1 ≤ a) (han : a ≤ n) :
    checkProfileSCCone r a (capFn r a) dNum dDen = true := by
  unfold checkCapRowRangeConeUltra checkCapARangeConeUltra at hrow
  have ha : a ∈ (List.range (n + 1)).drop (r + 1) := by
    refine List.mem_iff_getElem.mpr ⟨a - (r + 1), by simp; omega, ?_⟩
    simp; omega
  exact checkProfileSCCone_of_ultra (List.all_eq_true.mp hrow a ha)

theorem scCapHiR14_20_sound_range : HasCapSoundRange 20 14 14 scCapHiR14_20 := by
  have hδ : (12008 : ℝ) / (1000 : ℝ) ≤ rieszDelta 20 := by
    have h := rieszDelta_twenty_ge; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ) scCapHiR14_20 ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hr14 : r = 14 := by omega
  subst hr14
  have hchk : checkProfileSCCone 14 a (scCapHiR14_20 14 a) 12008 1000 = true :=
    checkProfileSCCone_of_rowRangeConeUltra scCapHiR14_20_r14_ok hra han
  exact rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega) hchk hδ
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

end LonelyRunner.HiRankK21R14
