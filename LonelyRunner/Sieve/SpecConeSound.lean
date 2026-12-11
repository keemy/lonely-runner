module

public import LonelyRunner.Sieve.QuarticColoopBridge
public import LonelyRunner.Sieve.RelationCapsSpecConeV3

@[expose] public section

/-!
# Pure-Kernel Spectral-Cone (`SpecCone` & `SpecConeV3`) Soundness Wrappers (`k = 12..21`)

Proves pure-kernel soundness bridges connecting:
- `RelationCapsSpecCone.rankR_det_le_scCapCone{12..16}` (`k = 13..17`, `n = 12..16`), and
- `RelationCapsSpecConeV3.rankR_det_le_scCapConeV3_{15..20}` (`k = 16..21`, `n = 15..20`),

to `QuarticColoopBridge.HasCapSound` and bounded-rank `HasCapSoundRange` / `HasCapSoundUpTo`.

## Architectural Note on Overflow Ranks (`r > r_hi`)
`QuarticColoopBridge.HasCapSound n cap` quantifies over **all** `r, a : ℕ` (including overflow
ranks `r > 9` for `n = 12..16` and `r > 11` for `n = 17..20`), whereas the raw tables
`scCapCone{12..16}` / `scCapConeV3_{15..20}` return `0` for `r > r_hi` (and `scCapCone12` also
returns `0` at `r = 2`, where `rieszDelta 12 ≈ 2.230 < 3` does not eliminate `r = 2` via Riesz
alone). Therefore this module exports **both**:
1. Exact bounded-rank soundness (`HasCapSoundRange` / `HasCapSoundUpTo`) for the unmodified
   `RelationCapsSpecCone.scCapCone{12..16}` and `RelationCapsSpecConeV3.scCapConeV3_{15..20}`,
   with small ranks (`r ≤ 2` for `n = 13..14`, `r ≤ 3` for `n = 15..20`) eliminated unconditionally
   via `FlagDispatch.no_greedy_odd_rank_le_two` and `FlagDispatch.no_greedy_odd_rank_three`; and
2. Full `QuarticColoopBridge.HasCapSound n` wrappers (`hadamardCap 11`, `scCapCone{12..16}Full`,
   `scCapConeV3_{15..20}Full`) that agree identically with `scCapCone*` / `scCapConeV3_*` on every
   active cell and use the unconditional Hadamard cap `a ^ r` on overflow ranks.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `native_decide`, and zero warnings.
-/

namespace LonelyRunner.SpecConeSound

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.GenumCaps
open LonelyRunner.FlagDispatch
open LonelyRunner.QuarticColoopBridge
open LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV3

/-! ## §1  Bounded-Rank Soundness Predicates & Support-Restriction Bridge -/

section BoundedAndBridge

/-- Bounded-rank variant of `QuarticColoopBridge.HasCapSound`, asserting soundness of `cap r a`
for all greedy odd-ternary bases of rank `r ∈ [r_lo, r_hi]`. -/
def HasCapSoundRange (n r_lo r_hi : ℕ) (cap : ℕ → ℕ → ℕ) : Prop :=
  ∀ (v : Fin n → ℕ), (∀ i, 0 < v i) → Function.Injective v → ¬ HasLR v →
    ∀ (r a : ℕ) (h : Fin r → Fin n → ℤ),
      r_lo ≤ r → r ≤ r_hi →
      IsGreedyOddBasis v h →
      (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = a →
      cap r a ≠ 0 ∧
      ∃ (b : Fin r → Fin n → ℤ),
        LinearIndependent ℝ (fun k => vecR (b k)) ∧
        (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
        Submodule.span ℝ (Set.range fun k => vecR (b k)) =
          Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
        (gramMat (fun k => vecR (b k))).det ≤ (cap r a : ℝ)

/-- Upper-bounded variant of `QuarticColoopBridge.HasCapSound`, asserting soundness of `cap r a`
for all ranks `r ≤ r_hi` (including automatic elimination of small ranks `r < r_lo`). -/
abbrev HasCapSoundUpTo (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ) : Prop :=
  HasCapSoundRange n 0 r_hi cap

theorem hasCapSoundRange_of_hasCapSound {n r_lo r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    (h : HasCapSound n cap) : HasCapSoundRange n r_lo r_hi cap :=
  fun v hv_pos hv_inj hce r a h_bas _ _ hh hsupp =>
    h v hv_pos hv_inj hce r a h_bas hh hsupp

theorem hasCapSoundRange_min {n r_lo r_hi : ℕ} {cap₁ cap₂ : ℕ → ℕ → ℕ}
    (h1 : HasCapSoundRange n r_lo r_hi cap₁) (h2 : HasCapSoundRange n r_lo r_hi cap₂) :
    HasCapSoundRange n r_lo r_hi (fun r a => min (cap₁ r a) (cap₂ r a)) := by
  intro v hv_pos hv_inj hce r a h hrlo hrhi hh hsupp
  dsimp only
  by_cases hle : cap₁ r a ≤ cap₂ r a
  · rw [min_eq_left hle]; exact h1 v hv_pos hv_inj hce r a h hrlo hrhi hh hsupp
  · rw [min_eq_right (Nat.le_of_not_le hle)]; exact h2 v hv_pos hv_inj hce r a h hrlo hrhi hh hsupp

theorem hasCapSoundUpTo_min {n r_hi : ℕ} {cap₁ cap₂ : ℕ → ℕ → ℕ}
    (h1 : HasCapSoundUpTo n r_hi cap₁) (h2 : HasCapSoundUpTo n r_hi cap₂) :
    HasCapSoundUpTo n r_hi (fun r a => min (cap₁ r a) (cap₂ r a)) :=
  hasCapSoundRange_min h1 h2

theorem hasCapSoundRange_of_hasRelationCellCaps {n r_lo r_hi : ℕ} {caps : List CellCapEntry}
    {fallback : ℕ → ℕ → ℕ}
    (hcaps : HasRelationCellCaps n caps) (hfb : HasCapSoundRange n r_lo r_hi fallback) :
    HasCapSoundRange n r_lo r_hi (capFromList caps fallback) := by
  intro v hv_pos hv_inj hce r a h hrlo hrhi hh hsupp
  unfold capFromList
  cases hopt : cellMaxg? caps r a with
  | none =>
    simpa using hfb v hv_pos hv_inj hce r a h hrlo hrhi hh hsupp
  | some m =>
    have hmem : ⟨r, a, m⟩ ∈ caps := mem_of_cellMaxg?_eq_some hopt
    simpa using hcaps v hv_pos hv_inj hce ⟨r, a, m⟩ hmem h hh hsupp

theorem hasCapSoundUpTo_of_hasRelationCellCaps {n r_hi : ℕ} {caps : List CellCapEntry}
    {fallback : ℕ → ℕ → ℕ}
    (hcaps : HasRelationCellCaps n caps) (hfb : HasCapSoundUpTo n r_hi fallback) :
    HasCapSoundUpTo n r_hi (capFromList caps fallback) :=
  hasCapSoundRange_of_hasRelationCellCaps hcaps hfb

/-- Unconditional elimination of rank `r = 0` whenever `2 ≤ n` and `0 < rieszDelta n`. -/
theorem no_greedy_odd_rank_zero {n : ℕ} (hn : 2 ≤ n)
    (hδ_pos : 0 < rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v)
    {h : Fin 0 → Fin n → ℤ} (hh : IsGreedyOddBasis v h) : False := by
  have hriesz := riesz_odd_sub_even_gt_delta hn hv_pos hce
  have hO_empty : (ternaryRels v).filter (fun z => Odd (l1Weight z)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hsp := hh.2.2.2.1 x hx
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hsp
    have hx0 : x = 0 := by
      funext i
      have hi := congrFun hsp i
      exact Int.cast_eq_zero.mp hi
    have hodd := (Finset.mem_filter.mp hx).2
    rw [hx0, l1Weight_zero] at hodd
    exact Nat.not_odd_zero hodd
  have heven_nn :
      0 ≤ ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
    Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (by positivity)
  rw [hO_empty, Finset.sum_empty] at hriesz
  linarith

/-- Support characterization: `s ∈ suppSub (span_ℚ h)` iff `∃ k, h k s ≠ 0`. -/
private theorem mem_suppSub_span_range_iff {n r : ℕ} (h : Fin r → Fin n → ℤ) (s : Fin n) :
    s ∈ suppSub (Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k))) ↔
      ∃ k : Fin r, h k s ≠ 0 := by
  simp only [suppSub, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy_span, hy_ne⟩
    by_contra hall
    push Not at hall
    have hy0 : y s = 0 := by
      refine Submodule.span_induction (p := fun z _ => z s = 0) ?_ ?_ ?_ ?_ hy_span
      · rintro _ ⟨k, rfl⟩; simp [vecQ, hall k]
      · simp
      · intro z₁ z₂ _ _ h1 h2; simp [h1, h2]
      · intro c z _ hz; simp [hz]
    exact hy_ne hy0
  · rintro ⟨k, hk⟩
    refine ⟨vecQ (h k), Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    simpa [vecQ] using hk

/-- Extension-by-zero along `S : Finset (Fin n)` preserves `span_ℝ` equality. -/
private theorem extendFromSupport_span_eq {n a r : ℕ}
    (S : Finset (Fin n)) (hcard : S.card = a)
    (b_sub h_sub : Fin r → Fin a → ℤ) (h : Fin r → Fin n → ℤ)
    (hraw_zero_out : ∀ (k : Fin r) (s : Fin n), s ∉ S → h k s = 0)
    (hh_sub_eq : ∀ (k : Fin r) (i : Fin a), h_sub k i = h k (S.orderEmbOfFin hcard i))
    (hspan_sub : Submodule.span ℝ (Set.range fun k : Fin r => vecR (b_sub k)) =
      Submodule.span ℝ (Set.range fun k : Fin r => vecR (h_sub k))) :
    Submodule.span ℝ (Set.range fun k : Fin r => vecR (extendFromSupport S hcard (b_sub k))) =
      Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k)) := by
  let E : (Fin a → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y s => if hs : s ∈ S then y ((S.orderIsoOfFin hcard).symm ⟨s, hs⟩) else 0
      map_add' := fun y₁ y₂ => by
        funext s; by_cases hs : s ∈ S <;> simp [hs]
      map_smul' := fun c y => by
        funext s; by_cases hs : s ∈ S <;> simp [hs] }
  have hEb : ∀ k : Fin r, E (vecR (b_sub k)) = vecR (extendFromSupport S hcard (b_sub k)) := by
    intro k; funext s
    by_cases hs : s ∈ S
    · simp [E, vecR, extendFromSupport, hs]
    · simp [E, vecR, extendFromSupport, hs]
  have hEh : ∀ k : Fin r, E (vecR (h_sub k)) = vecR (h k) := by
    intro k; funext s
    by_cases hs : s ∈ S
    · have hval : (S.orderEmbOfFin hcard) ((S.orderIsoOfFin hcard).symm ⟨s, hs⟩) = s := by
        change ((S.orderIsoOfFin hcard) ((S.orderIsoOfFin hcard).symm ⟨s, hs⟩)).1 = s
        simp
      simp only [E, LinearMap.coe_mk, AddHom.coe_mk, hs, ↓reduceDIte, vecR, hh_sub_eq, hval]
    · simp only [E, LinearMap.coe_mk, AddHom.coe_mk, hs, ↓reduceDIte, vecR, hraw_zero_out k s hs,
        Int.cast_zero]
  have hmap_b :
      Submodule.map E (Submodule.span ℝ (Set.range fun k : Fin r => vecR (b_sub k))) =
        Submodule.span ℝ (Set.range fun k : Fin r => vecR (extendFromSupport S hcard (b_sub k))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1; ext x; simp [Function.comp, hEb]
  have hmap_h :
      Submodule.map E (Submodule.span ℝ (Set.range fun k : Fin r => vecR (h_sub k))) =
        Submodule.span ℝ (Set.range fun k : Fin r => vecR (h k)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1; ext x; simp [Function.comp, hEh]
  rw [← hmap_b, hspan_sub, hmap_h]

/-- Support-restriction lemma for any `IsGreedyOddBasis v h` with `1 ≤ r` and `0 ≤ rieszDelta n`:
restricting `v` and `h` to `S = suppSub (span_ℚ h)` (`S.card = a`) preserves all greedy-basis
hypotheses, yields `r + 1 ≤ a ≤ n`, full support `hh_full`, and the restricted Riesz inequality. -/
private theorem greedy_odd_basis_support_restrict {n r a : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r)
    (hδ_nn : 0 ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (hh : IsGreedyOddBasis v h)
    (hsupp : (suppSub (Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))).card = a) :
    let S : Finset (Fin n) := suppSub (Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    let emb : Fin a ↪o Fin n := S.orderEmbOfFin hsupp
    let v_sub : Fin a → ℕ := fun i => v (emb i)
    let h_sub : Fin r → Fin a → ℤ := fun k i => h k (emb i)
    r + 1 ≤ a ∧ a ≤ n ∧
    (∀ i, 0 < v_sub i) ∧ Function.Injective v_sub ∧
    (rieszDelta n <
      (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) ∧
    (∀ k : Fin r, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z))) ∧
    LinearIndependent ℚ (fun k : Fin r => vecQ (h_sub k)) ∧
    (∀ k₁ k₂ : Fin r, k₁ ≤ k₂ → l1Weight (h_sub k₁) ≤ l1Weight (h_sub k₂)) ∧
    (∀ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h_sub k))) ∧
    (∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h_sub ⟨k.1, by omega⟩)) →
      l1Weight (h_sub j) ≤ l1Weight x) ∧
    (∀ i : Fin a, ∃ k : Fin r, h_sub k i ≠ 0) ∧
    (∀ (k : Fin r) (s : Fin n), s ∉ S → h k s = 0) := by
  classical
  intro S emb v_sub h_sub
  obtain ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := hh
  have hraw_zero_out : ∀ (k : Fin r) (s : Fin n), s ∉ S → h k s = 0 := by
    intro k s hs
    by_contra hne
    exact hs ((mem_suppSub_span_range_iff h s).mpr ⟨k, hne⟩)
  have hspan_zero_out : ∀ {x : Fin n → ℤ},
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)) →
      ∀ s ∉ S, x s = 0 := by
    intro x hx s hs
    have hq : vecQ x s = 0 := by
      refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
      · simp
      · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
      · intro c y _ hy; simp [hy]
    exact Int.cast_eq_zero.mp hq
  have hO_zero_out : ∀ {x : Fin n → ℤ},
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
    fun hx => hspan_zero_out (hh_span _ hx)
  have hext_restrict : ∀ {x : Fin n → ℤ}, (∀ s ∉ S, x s = 0) →
      extendFromSupport S hsupp (fun i => x (emb i)) = x := by
    intro x hx
    funext s
    by_cases hs : s ∈ S
    · unfold extendFromSupport
      simp only [hs, ↓reduceDIte]
      have hval : emb ((S.orderIsoOfFin hsupp).symm ⟨s, hs⟩) = s := by
        change ((S.orderIsoOfFin hsupp) ((S.orderIsoOfFin hsupp).symm ⟨s, hs⟩)).1 = s
        simp
      rw [hval]
    · rw [extendFromSupport_apply_notMem S hsupp _ hs, hx s hs]
  have hrestrict_ext : ∀ (y : Fin a → ℤ),
      (fun i => extendFromSupport S hsupp y (emb i)) = y := fun y => by
    funext i; exact extendFromSupport_apply_emb S hsupp y i
  have hext_mem_ter : ∀ {y : Fin a → ℤ},
      y ∈ ternaryRels v_sub ↔ extendFromSupport S hsupp y ∈ ternaryRels v := by
    intro y
    rw [mem_ternaryRels, mem_ternaryRels, extendFromSupport_dot_eq S hsupp y v]
    constructor
    · rintro ⟨hbox, hdot⟩
      refine ⟨fun s => ?_, hdot⟩
      by_cases hs : s ∈ S
      · unfold extendFromSupport; simp only [hs, ↓reduceDIte]; exact hbox _
      · rw [extendFromSupport_apply_notMem S hsupp y hs]; exact Or.inr (Or.inl rfl)
    · rintro ⟨hbox, hdot⟩
      refine ⟨fun i => ?_, hdot⟩
      have h1 := hbox (emb i)
      rwa [extendFromSupport_apply_emb S hsupp y i] at h1
  have hv_sub_pos : ∀ i, 0 < v_sub i := fun i => hv_pos (emb i)
  have hv_sub_inj : Function.Injective v_sub := fun i₁ i₂ heq => emb.injective (hv_inj heq)
  have hh_sub_li : LinearIndependent ℚ (fun k : Fin r => vecQ (h_sub k)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    refine Fintype.linearIndependent_iff.mp hh_li c ?_; funext s
    by_cases hs : s ∈ S
    · let i := (S.orderIsoOfFin hsupp).symm ⟨s, hs⟩
      have hval : emb i = s := by
        change ((S.orderIsoOfFin hsupp) ((S.orderIsoOfFin hsupp).symm ⟨s, hs⟩)).1 = s; simp
      have hi := congrFun hc i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ, h_sub, hval] using hi
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ]
      exact Finset.sum_eq_zero fun k _ => by simp [hraw_zero_out k s hs]
  have hh_sub_O : ∀ k : Fin r, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) := by
    intro k; have hk := hh_O k
    have heq : extendFromSupport S hsupp (h_sub k) = h k := hext_restrict (hraw_zero_out k)
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hext_mem_ter.mpr (heq.symm ▸ hk.1), ?_⟩
    rw [← extendFromSupport_l1Weight S hsupp (h_sub k), heq]; exact hk.2
  have hwt_sub_eq : ∀ k : Fin r, l1Weight (h_sub k) = l1Weight (h k) := fun k => by
    rw [← extendFromSupport_l1Weight S hsupp (h_sub k), hext_restrict (hraw_zero_out k)]
  have hRa : r + 1 ≤ a := by
    have hr_le_a : r ≤ a := by
      have hle := hh_sub_li.fintype_card_le_finrank
      simpa [Module.finrank_pi, Fintype.card_fin] using hle
    have ha_pos : 0 < a := by omega
    let f : Option (Fin r) → (Fin a → ℚ) := fun o =>
      match o with | none => fun i => (v_sub i : ℚ) | some k => vecQ (h_sub k)
    have hf_li : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hdot_v : c none * (∑ i : Fin a, (v_sub i : ℚ) ^ 2) = 0 := by
        have h0 : ∑ i : Fin a, (∑ o : Option (Fin r), c o * f o i) * (v_sub i : ℚ) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi := congrFun hc i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          rw [hi, zero_mul]
        have hsplit : ∑ i : Fin a, (∑ o : Option (Fin r), c o * f o i) * (v_sub i : ℚ) =
            c none * (∑ i : Fin a, (v_sub i : ℚ) ^ 2) +
            ∑ k : Fin r, c (some k) * (∑ i : Fin a, (h_sub k i : ℚ) * (v_sub i : ℚ)) := by
          simp_rw [Fintype.sum_option, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by simp [f, sq]; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by simp [f, vecQ]; ring
        have horth_k : ∀ k : Fin r, ∑ i : Fin a, (h_sub k i : ℚ) * (v_sub i : ℚ) = 0 := fun k => by
          have hZ := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_sub_O k)).1).2
          have hQ : ((∑ i : Fin a, h_sub k i * (v_sub i : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hZ
          simpa [Int.cast_sum, Int.cast_mul] using hQ
        rw [hsplit] at h0; simp only [horth_k, mul_zero, Finset.sum_const_zero, add_zero] at h0; exact h0
      have hv2_pos : (0 : ℚ) < ∑ i : Fin a, (v_sub i : ℚ) ^ 2 :=
        Finset.sum_pos (fun i _ => sq_pos_of_pos (Nat.cast_pos.mpr (hv_sub_pos i))) ⟨⟨0, ha_pos⟩, Finset.mem_univ _⟩
      have hc_none : c none = 0 := (mul_eq_zero.mp hdot_v).resolve_right hv2_pos.ne'
      have hc_some : ∀ k : Fin r, c (some k) = 0 := by
        refine Fintype.linearIndependent_iff.mp hh_sub_li (fun k => c (some k)) ?_; funext i
        have hi := congrFun hc i
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_option, hc_none] using hi
      intro o; cases o with | none => exact hc_none | some k => exact hc_some k
    have hcard_le := hf_li.fintype_card_le_finrank
    simp only [Fintype.card_option, Fintype.card_fin, Module.finrank_pi] at hcard_le; omega
  have ha_le : a ≤ n := by
    rw [← hsupp]; exact (Finset.card_le_univ S).trans (by simp)
  have hriesz := riesz_odd_sub_even_gt_delta hn hv_pos hce
  have hodd_sum_eq :
      ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
      ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
    refine Finset.sum_bij (fun x _ => fun i => x (emb i))
      (fun x hx => by
        rw [Finset.mem_filter] at hx ⊢
        have heq := hext_restrict (hO_zero_out (Finset.mem_filter.mpr hx))
        refine ⟨hext_mem_ter.mpr (heq.symm ▸ hx.1), ?_⟩
        rw [← extendFromSupport_l1Weight S hsupp (fun i => x (emb i)), heq]; exact hx.2)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        rw [← hext_restrict (hO_zero_out hx₁), ← hext_restrict (hO_zero_out hx₂), heq])
      (fun y hy => by
        rw [Finset.mem_filter] at hy
        refine ⟨extendFromSupport S hsupp y, ?_, hrestrict_ext y⟩
        rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩)
      (fun x hx => by
        rw [← extendFromSupport_l1Weight S hsupp (fun i => x (emb i)), hext_restrict (hO_zero_out hx)])
  have heven_sum_le :
      ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
      ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S hsupp)
    have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
      intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
    have hEq_img :
        ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
        ∑ x ∈ imgE, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      rw [Finset.sum_image (fun y₁ _ y₂ _ heq => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, heq])]
      exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
    rw [hEq_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
  have hriesz_sub :
      rieszDelta n <
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
  have hspan_iff : ∀ (m_k : ℕ) (hm_k : m_k ≤ r) (y : Fin a → ℤ),
      vecQ y ∈ Submodule.span ℚ (Set.range fun k : Fin m_k => vecQ (h_sub ⟨k.1, by omega⟩)) ↔
      vecQ (extendFromSupport S hsupp y) ∈
        Submodule.span ℚ (Set.range fun k : Fin m_k => vecQ (h ⟨k.1, by omega⟩)) := by
    intro m_k hm_k y; rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; funext s
      by_cases hs : s ∈ S
      · let i := (S.orderIsoOfFin hsupp).symm ⟨s, hs⟩
        have hval : emb i = s := by
          change ((S.orderIsoOfFin hsupp) ((S.orderIsoOfFin hsupp).symm ⟨s, hs⟩)).1 = s; simp
        have hi := congrFun hc i
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h_sub, extendFromSupport, hs, hval] using hi
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ,
          extendFromSupport_apply_notMem S hsupp y hs, Int.cast_zero]
        exact Finset.sum_eq_zero fun k _ => by simp [hraw_zero_out ⟨k.1, by omega⟩ s hs]
    · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; funext i
      have hi := congrFun hc (emb i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h_sub] at hi ⊢
      rwa [extendFromSupport_apply_emb S hsupp y i] at hi
  refine ⟨hRa, ha_le, hv_sub_pos, hv_sub_inj, hriesz_sub, hh_sub_O, hh_sub_li,
    fun k₁ k₂ h12 => by rw [hwt_sub_eq k₁, hwt_sub_eq k₂]; exact hh_mono k₁ k₂ h12,
    fun y hy => by
      rw [Finset.mem_filter] at hy
      exact (hspan_iff r le_rfl y).mpr (hh_span _ (by
        rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩)),
    fun j y hy hnot => by
      rw [Finset.mem_filter] at hy
      have hmem_O : extendFromSupport S hsupp y ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
        rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩
      rw [hwt_sub_eq j, ← extendFromSupport_l1Weight S hsupp y]
      exact hh_greedy j _ hmem_O (fun hm => hnot ((hspan_iff j.1 j.isLt.le y).mpr hm)),
    fun i => (mem_suppSub_span_range_iff h (emb i)).mp (Finset.orderEmbOfFin_mem S hsupp i),
    hraw_zero_out⟩

/-- Master bridge: turns any full-support Gram-determinant theorem `rankR_det` for
`r_lo ≤ r ≤ r_hi` (`1 ≤ r_lo`, `r + 1 ≤ a ≤ n`) into `HasCapSoundRange n r_lo r_hi cap`. -/
theorem hasCapSoundRange_of_rankR_det {n r_lo r_hi : ℕ} (hn : 2 ≤ n) (hr_lo1 : 1 ≤ r_lo)
    (hδ_nn : 0 ≤ rieszDelta n) (cap : ℕ → ℕ → ℕ)
    (hrank : ∀ {a r : ℕ}, r_lo ≤ r → r ≤ r_hi → r + 1 ≤ a → a ≤ n →
      ∀ {v : Fin a → ℕ}, (∀ i, 0 < v i) → Function.Injective v →
      (rieszDelta n <
        (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) →
      ∀ {h : Fin r → Fin a → ℤ},
        (∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))) →
        LinearIndependent ℚ (fun k => vecQ (h k)) →
        (∀ k₁ k₂ : Fin r, k₁ ≤ k₂ → l1Weight (h k₁) ≤ l1Weight (h k₂)) →
        (∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
          vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k))) →
        (∀ (j : Fin r) (x : Fin a → ℤ),
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
          l1Weight (h j) ≤ l1Weight x) →
        (∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) →
        ∃ (b : Fin r → Fin a → ℤ),
          LinearIndependent ℝ (fun k => vecR (b k)) ∧
          (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
          Submodule.span ℝ (Set.range fun k => vecR (b k)) =
            Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
          (gramMat (fun k => vecR (b k))).det ≤ (cap r a : ℝ)) :
    HasCapSoundRange n r_lo r_hi cap := by
  intro v hv_pos hv_inj hce r a h hrlo hrhi hh hsupp
  have hr1 : 1 ≤ r := le_trans hr_lo1 hrlo
  let S : Finset (Fin n) := suppSub (Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
  have hres := greedy_odd_basis_support_restrict hn hr1 hδ_nn hv_pos hv_inj hce hh hsupp
  obtain ⟨hRa, ha_le, hv_sub_pos, hv_sub_inj, hriesz_sub, hh_sub_O, hh_sub_li,
    hh_sub_mono, hh_sub_span, hh_sub_greedy, hh_sub_full, hraw_zero_out⟩ := hres
  obtain ⟨b_sub, hb_sub_li, hb_sub_v, hb_sub_span, hb_sub_det⟩ :=
    hrank hrlo hrhi hRa ha_le hv_sub_pos hv_sub_inj hriesz_sub
      hh_sub_O hh_sub_li hh_sub_mono hh_sub_span hh_sub_greedy hh_sub_full
  have hcap_pos : 0 < cap r a := by
    have hposR : (0 : ℝ) < (cap r a : ℝ) :=
      lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sub_li) hb_sub_det
    exact_mod_cast hposR
  have hext := extend_dual_basis_from_support S hsupp v b_sub hb_sub_li hb_sub_v
  refine ⟨hcap_pos.ne', fun k => extendFromSupport S hsupp (b_sub k), hext.1, hext.2.1, ?_, ?_⟩
  · exact extendFromSupport_span_eq S hsupp b_sub (fun k i => h k (S.orderEmbOfFin hsupp i)) h
      hraw_zero_out (fun _ _ => rfl) hb_sub_span
  · rw [gramMat_eq_mul_transpose (fun k => vecR (extendFromSupport S hsupp (b_sub k)))]
    exact hext.2.2.2.1.trans_le hb_sub_det

/-- Upgrades `HasCapSoundRange n 3 r_hi cap` to `HasCapSoundUpTo n r_hi cap` whenever
`3 ≤ rieszDelta n` (eliminating `r = 0, 1, 2` unconditionally). -/
theorem hasCapSoundUpTo_of_ge3 {n r_hi : ℕ} (hn : 2 ≤ n)
    (hδ3 : (3 : ℝ) ≤ rieszDelta n) {cap : ℕ → ℕ → ℕ}
    (h3 : HasCapSoundRange n 3 r_hi cap) :
    HasCapSoundUpTo n r_hi cap := by
  intro v hv_pos hv_inj hce r a h _ hrhi hh hsupp
  by_cases hr3 : 3 ≤ r
  · exact h3 v hv_pos hv_inj hce r a h hr3 hrhi hh hsupp
  · by_cases hr0 : r = 0
    · subst hr0
      exact False.elim (no_greedy_odd_rank_zero hn (by linarith) hv_pos hce hh)
    · have hr1 : 1 ≤ r := by omega
      have hres := greedy_odd_basis_support_restrict hn hr1 (by linarith) hv_pos hv_inj hce hh hsupp
      obtain ⟨hRa, _, hv_sub_pos, hv_sub_inj, hriesz_sub, hh_sub_O, hh_sub_li, _, hh_sub_span, _⟩ := hres
      exact False.elim (no_greedy_odd_rank_le_two hr1 (by omega) (by omega)
        hv_sub_pos hv_sub_inj hδ3 hriesz_sub hh_sub_O hh_sub_li hh_sub_span)

/-- Upgrades `HasCapSoundRange n 4 r_hi cap` to `HasCapSoundUpTo n r_hi cap` whenever
`14 / 3 ≤ rieszDelta n` (eliminating `r = 0, 1, 2, 3` unconditionally). -/
theorem hasCapSoundUpTo_of_ge4 {n r_hi : ℕ} (hn : 2 ≤ n)
    (hδ : (14 : ℝ) / 3 ≤ rieszDelta n) {cap : ℕ → ℕ → ℕ}
    (h4 : HasCapSoundRange n 4 r_hi cap) :
    HasCapSoundUpTo n r_hi cap := by
  intro v hv_pos hv_inj hce r a h _ hrhi hh hsupp
  by_cases hr4 : 4 ≤ r
  · exact h4 v hv_pos hv_inj hce r a h hr4 hrhi hh hsupp
  · by_cases hr0 : r = 0
    · subst hr0
      exact False.elim (no_greedy_odd_rank_zero hn (by linarith) hv_pos hce hh)
    · have hr1 : 1 ≤ r := by omega
      have hres := greedy_odd_basis_support_restrict hn hr1 (by linarith) hv_pos hv_inj hce hh hsupp
      obtain ⟨hRa, _, hv_sub_pos, hv_sub_inj, hriesz_sub, hh_sub_O, hh_sub_li,
        hh_sub_mono, hh_sub_span, hh_sub_greedy, _⟩ := hres
      by_cases hr3 : r = 3
      · subst hr3
        exact False.elim (no_greedy_odd_rank_three (by omega)
          hv_sub_pos hv_sub_inj hδ hriesz_sub hh_sub_O hh_sub_li hh_sub_mono hh_sub_span hh_sub_greedy)
      · exact False.elim (no_greedy_odd_rank_le_two hr1 (by omega) (by omega)
          hv_sub_pos hv_sub_inj (by linarith) hriesz_sub hh_sub_O hh_sub_li hh_sub_span)

end BoundedAndBridge

/-! ## §2  Universal Hadamard Overflow Cap & Full `QuarticColoopBridge.HasCapSound` Wrappers -/

section HadamardAndOverflow

/-- Universal Hadamard cap `a ^ r` on valid cells `r + 1 ≤ a ≤ n`, `0` elsewhere. -/
def hadamardCap (n r a : ℕ) : ℕ :=
  if r + 1 ≤ a ∧ a ≤ n then a ^ r else 0

/-- For any `2 ≤ n` with `0 < rieszDelta n`, `hadamardCap n` is unconditionally sound for ALL `r, a`. -/
theorem hadamardCap_sound {n : ℕ} (hn : 2 ≤ n) (hδ_pos : 0 < rieszDelta n) :
    HasCapSound n (hadamardCap n) := by
  intro v hv_pos hv_inj hce r a h hh hsupp
  by_cases hr0 : r = 0
  · subst hr0
    exact False.elim (no_greedy_odd_rank_zero hn hδ_pos hv_pos hce hh)
  · have hr1 : 1 ≤ r := by omega
    have hres := greedy_odd_basis_support_restrict hn hr1 (le_of_lt hδ_pos) hv_pos hv_inj hce hh hsupp
    obtain ⟨hRa, ha_le, _, _, _, _, _, _, _, _, _, hraw_zero_out⟩ := hres
    have hval : hadamardCap n r a = a ^ r := by
      simp [hadamardCap, hRa, ha_le]
    have ha_pos : 0 < a := by omega
    rw [hval]
    refine ⟨pow_ne_zero r ha_pos.ne', h, linearIndependent_real_of_rat hh.2.1,
      fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh.1 k)).1).2, rfl, ?_⟩
    have hhad := gramMat_det_le_prod_normSq (fun k : Fin r => vecR (h k))
    have hterm : ∀ k : Fin r, normSq (vecR (h k)) ≤ (a : ℝ) := fun k => by
      let S := suppSub (Submodule.span ℚ (Set.range fun j : Fin r => vecQ (h j)))
      have htern := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh.1 k)).1).1
      unfold normSq dotVec vecR
      have hsum_S :
          ∑ s : Fin n, (h k s : ℝ) * (h k s : ℝ) = ∑ s ∈ S, (h k s : ℝ) * (h k s : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun s _ hs => ?_
        simp [hraw_zero_out k s hs]
      rw [hsum_S]
      calc ∑ s ∈ S, (h k s : ℝ) * (h k s : ℝ)
          ≤ ∑ _s ∈ S, (1 : ℝ) := Finset.sum_le_sum fun s _ => by
            rcases htern s with hs | hs | hs <;> simp [hs]
        _ = (S.card : ℝ) := by simp
        _ = (a : ℝ) := by rw [hsupp]
    have hprod_le : (∏ k : Fin r, normSq (vecR (h k))) ≤ (a : ℝ) ^ r := by
      calc ∏ k : Fin r, normSq (vecR (h k))
          ≤ ∏ _k : Fin r, (a : ℝ) :=
            prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
        _ = (a : ℝ) ^ r := by simp
    exact hhad.trans (by exact_mod_cast hprod_le)

/-- Combines a bounded-rank cap `cap` on `r_lo ≤ r ≤ r_hi` with `hadamardCap n` outside `[r_lo, r_hi]`. -/
def capWithOverflow (n r_lo r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (r a : ℕ) : ℕ :=
  if r_lo ≤ r ∧ r ≤ r_hi then cap r a else hadamardCap n r a

/-- Combines an upper-bounded cap `cap` on `r ≤ r_hi` with `hadamardCap n` for `r > r_hi`. -/
def capWithOverflowUpTo (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (r a : ℕ) : ℕ :=
  if r ≤ r_hi then cap r a else hadamardCap n r a

theorem hasCapSound_of_range {n r_lo r_hi : ℕ} (hn : 2 ≤ n) (hδ_pos : 0 < rieszDelta n)
    {cap : ℕ → ℕ → ℕ} (h : HasCapSoundRange n r_lo r_hi cap) :
    HasCapSound n (capWithOverflow n r_lo r_hi cap) := by
  intro v hv_pos hv_inj hce r a h_bas hh hsupp
  unfold capWithOverflow
  split_ifs with hr
  · exact h v hv_pos hv_inj hce r a h_bas hr.1 hr.2 hh hsupp
  · exact hadamardCap_sound hn hδ_pos v hv_pos hv_inj hce r a h_bas hh hsupp

theorem hasCapSound_of_upTo {n r_hi : ℕ} (hn : 2 ≤ n) (hδ_pos : 0 < rieszDelta n)
    {cap : ℕ → ℕ → ℕ} (h : HasCapSoundUpTo n r_hi cap) :
    HasCapSound n (capWithOverflowUpTo n r_hi cap) := by
  intro v hv_pos hv_inj hce r a h_bas hh hsupp
  unfold capWithOverflowUpTo
  split_ifs with hr
  · exact h v hv_pos hv_inj hce r a h_bas (Nat.zero_le r) hr hh hsupp
  · exact hadamardCap_sound hn hδ_pos v hv_pos hv_inj hce r a h_bas hh hsupp

end HadamardAndOverflow

/-! ## §3  Concrete Pure-Kernel Soundness Theorems (`n = 11..20`, `k = 12..21`) -/

section ConcreteSoundness

/-- Rational lower bound `rieszDelta 11 ≥ 1464 / 1000` (`k = 12`). -/
theorem rieszDelta_eleven_ge : (((1464 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 11 := by
  refine rieszDelta_ge_of_hi (n := 11) (x_hi := 6283186 / 12000000) (d_lo := 1464 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

/-- Full `HasCapSound 11` witness for `StagedCellsW17Quartic12` (`k = 12`, `n = 11`, Track `P`). -/
theorem hadamardCap11_sound : HasCapSound 11 (hadamardCap 11) :=
  hadamardCap_sound (by omega) (by have h := rieszDelta_eleven_ge; push_cast at h; linarith)

/-! ### `RelationCapsSpecCone.scCapCone{12..16}` Bounded-Rank Soundness -/

/-- Pure-kernel bounded-rank soundness (`3 ≤ r ≤ 9`) for `RelationCapsSpecCone.scCapCone12` (`k = 13`). -/
theorem scCapCone12_sound_range : HasCapSoundRange 12 3 9 RelationCapsSpecCone.scCapCone12 :=
  hasCapSoundRange_of_rankR_det (by omega) (by omega)
    (by have h := RelationCapsSpecCone.rieszDelta_twelve_ge; push_cast at h; linarith)
    RelationCapsSpecCone.scCapCone12
    @RelationCapsSpecCone.rankR_det_le_scCapCone12

/-- Pure-kernel soundness (`r ≤ 9`, with `r ≤ 2` eliminated) for `RelationCapsSpecCone.scCapCone13` (`k = 14`). -/
theorem scCapCone13_sound_upTo : HasCapSoundUpTo 13 9 RelationCapsSpecCone.scCapCone13 :=
  hasCapSoundUpTo_of_ge3 (by omega)
    (by have h := rieszDelta_thirteen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_thirteen_ge; push_cast at h; linarith)
      RelationCapsSpecCone.scCapCone13
      @RelationCapsSpecCone.rankR_det_le_scCapCone13)

/-- Pure-kernel soundness (`r ≤ 9`, with `r ≤ 2` eliminated) for `RelationCapsSpecCone.scCapCone14` (`k = 15`). -/
theorem scCapCone14_sound_upTo : HasCapSoundUpTo 14 9 RelationCapsSpecCone.scCapCone14 :=
  hasCapSoundUpTo_of_ge3 (by omega)
    (by have h := rieszDelta_fourteen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_fourteen_ge; push_cast at h; linarith)
      RelationCapsSpecCone.scCapCone14
      @RelationCapsSpecCone.rankR_det_le_scCapCone14)

/-- Pure-kernel soundness (`r ≤ 9`, with `r ≤ 3` eliminated) for `RelationCapsSpecCone.scCapCone15` (`k = 16`). -/
theorem scCapCone15_sound_upTo : HasCapSoundUpTo 15 9 RelationCapsSpecCone.scCapCone15 :=
  hasCapSoundUpTo_of_ge4 (by omega)
    (by have h := rieszDelta_fifteen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_fifteen_ge; push_cast at h; linarith)
      RelationCapsSpecCone.scCapCone15
      @RelationCapsSpecCone.rankR_det_le_scCapCone15)

/-- Pure-kernel soundness (`r ≤ 9`, with `r ≤ 3` eliminated) for `RelationCapsSpecCone.scCapCone16` (`k = 17`). -/
theorem scCapCone16_sound_upTo : HasCapSoundUpTo 16 9 RelationCapsSpecCone.scCapCone16 :=
  hasCapSoundUpTo_of_ge4 (by omega)
    (by have h := rieszDelta_sixteen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_sixteen_ge; push_cast at h; linarith)
      RelationCapsSpecCone.scCapCone16
      @RelationCapsSpecCone.rankR_det_le_scCapCone16)

/-! ### `RelationCapsSpecConeV3.scCapConeV3_{15..20}` Bounded-Rank Soundness -/

/-- Pure-kernel soundness (`r ≤ 9`, with `r ≤ 3` eliminated) for `RelationCapsSpecConeV3.scCapConeV3_15` (`k = 16`). -/
theorem scCapConeV3_15_sound_upTo : HasCapSoundUpTo 15 9 RelationCapsSpecConeV3.scCapConeV3_15 :=
  hasCapSoundUpTo_of_ge4 (by omega)
    (by have h := rieszDelta_fifteen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_fifteen_ge; push_cast at h; linarith)
      RelationCapsSpecConeV3.scCapConeV3_15
      @RelationCapsSpecConeV3.rankR_det_le_scCapConeV3_15)

/-- Pure-kernel soundness (`r ≤ 9`, with `r ≤ 3` eliminated) for `RelationCapsSpecConeV3.scCapConeV3_16` (`k = 17`). -/
theorem scCapConeV3_16_sound_upTo : HasCapSoundUpTo 16 9 RelationCapsSpecConeV3.scCapConeV3_16 :=
  hasCapSoundUpTo_of_ge4 (by omega)
    (by have h := rieszDelta_sixteen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_sixteen_ge; push_cast at h; linarith)
      RelationCapsSpecConeV3.scCapConeV3_16
      @RelationCapsSpecConeV3.rankR_det_le_scCapConeV3_16)

/-- Pure-kernel soundness (`r ≤ 11`, with `r ≤ 3` eliminated) for `RelationCapsSpecConeV3.scCapConeV3_17` (`k = 18`). -/
theorem scCapConeV3_17_sound_upTo : HasCapSoundUpTo 17 11 RelationCapsSpecConeV3.scCapConeV3_17 :=
  hasCapSoundUpTo_of_ge4 (by omega)
    (by have h := rieszDelta_seventeen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_seventeen_ge; push_cast at h; linarith)
      RelationCapsSpecConeV3.scCapConeV3_17
      @RelationCapsSpecConeV3.rankR_det_le_scCapConeV3_17)

/-- Pure-kernel soundness (`r ≤ 11`, with `r ≤ 3` eliminated) for `RelationCapsSpecConeV3.scCapConeV3_18` (`k = 19`). -/
theorem scCapConeV3_18_sound_upTo : HasCapSoundUpTo 18 11 RelationCapsSpecConeV3.scCapConeV3_18 :=
  hasCapSoundUpTo_of_ge4 (by omega)
    (by have h := rieszDelta_eighteen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_eighteen_ge; push_cast at h; linarith)
      RelationCapsSpecConeV3.scCapConeV3_18
      @RelationCapsSpecConeV3.rankR_det_le_scCapConeV3_18)

/-- Pure-kernel soundness (`r ≤ 11`, with `r ≤ 3` eliminated) for `RelationCapsSpecConeV3.scCapConeV3_19` (`k = 20`). -/
theorem scCapConeV3_19_sound_upTo : HasCapSoundUpTo 19 11 RelationCapsSpecConeV3.scCapConeV3_19 :=
  hasCapSoundUpTo_of_ge4 (by omega)
    (by have h := rieszDelta_nineteen_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_nineteen_ge; push_cast at h; linarith)
      RelationCapsSpecConeV3.scCapConeV3_19
      @RelationCapsSpecConeV3.rankR_det_le_scCapConeV3_19)

/-- Pure-kernel soundness (`r ≤ 11`, with `r ≤ 3` eliminated) for `RelationCapsSpecConeV3.scCapConeV3_20` (`k = 21`). -/
theorem scCapConeV3_20_sound_upTo : HasCapSoundUpTo 20 11 RelationCapsSpecConeV3.scCapConeV3_20 :=
  hasCapSoundUpTo_of_ge4 (by omega)
    (by have h := rieszDelta_twenty_ge; push_cast at h; linarith)
    (hasCapSoundRange_of_rankR_det (by omega) (by omega)
      (by have h := rieszDelta_twenty_ge; push_cast at h; linarith)
      RelationCapsSpecConeV3.scCapConeV3_20
      @RelationCapsSpecConeV3.rankR_det_le_scCapConeV3_20)

/-! ### Full `QuarticColoopBridge.HasCapSound` Overflow-Completed Wrappers (`n = 12..20`) -/

def scCapCone12Full : ℕ → ℕ → ℕ := capWithOverflow 12 3 9 RelationCapsSpecCone.scCapCone12
def scCapCone13Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 13 9 RelationCapsSpecCone.scCapCone13
def scCapCone14Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 14 9 RelationCapsSpecCone.scCapCone14
def scCapCone15Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 15 9 RelationCapsSpecCone.scCapCone15
def scCapCone16Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 16 9 RelationCapsSpecCone.scCapCone16

def scCapConeV3_15Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 15 9 RelationCapsSpecConeV3.scCapConeV3_15
def scCapConeV3_16Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 16 9 RelationCapsSpecConeV3.scCapConeV3_16
def scCapConeV3_17Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 17 11 RelationCapsSpecConeV3.scCapConeV3_17
def scCapConeV3_18Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 18 11 RelationCapsSpecConeV3.scCapConeV3_18
def scCapConeV3_19Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 19 11 RelationCapsSpecConeV3.scCapConeV3_19
def scCapConeV3_20Full : ℕ → ℕ → ℕ := capWithOverflowUpTo 20 11 RelationCapsSpecConeV3.scCapConeV3_20

theorem scCapCone12Full_sound : HasCapSound 12 scCapCone12Full :=
  hasCapSound_of_range (by omega)
    (by have h := RelationCapsSpecCone.rieszDelta_twelve_ge; push_cast at h; linarith)
    scCapCone12_sound_range

theorem scCapCone13Full_sound : HasCapSound 13 scCapCone13Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_thirteen_ge; push_cast at h; linarith)
    scCapCone13_sound_upTo

theorem scCapCone14Full_sound : HasCapSound 14 scCapCone14Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_fourteen_ge; push_cast at h; linarith)
    scCapCone14_sound_upTo

theorem scCapCone15Full_sound : HasCapSound 15 scCapCone15Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_fifteen_ge; push_cast at h; linarith)
    scCapCone15_sound_upTo

theorem scCapCone16Full_sound : HasCapSound 16 scCapCone16Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_sixteen_ge; push_cast at h; linarith)
    scCapCone16_sound_upTo

theorem scCapConeV3_15Full_sound : HasCapSound 15 scCapConeV3_15Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_fifteen_ge; push_cast at h; linarith)
    scCapConeV3_15_sound_upTo

theorem scCapConeV3_16Full_sound : HasCapSound 16 scCapConeV3_16Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_sixteen_ge; push_cast at h; linarith)
    scCapConeV3_16_sound_upTo

theorem scCapConeV3_17Full_sound : HasCapSound 17 scCapConeV3_17Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_seventeen_ge; push_cast at h; linarith)
    scCapConeV3_17_sound_upTo

theorem scCapConeV3_18Full_sound : HasCapSound 18 scCapConeV3_18Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_eighteen_ge; push_cast at h; linarith)
    scCapConeV3_18_sound_upTo

theorem scCapConeV3_19Full_sound : HasCapSound 19 scCapConeV3_19Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_nineteen_ge; push_cast at h; linarith)
    scCapConeV3_19_sound_upTo

theorem scCapConeV3_20Full_sound : HasCapSound 20 scCapConeV3_20Full :=
  hasCapSound_of_upTo (by omega)
    (by have h := rieszDelta_twenty_ge; push_cast at h; linarith)
    scCapConeV3_20_sound_upTo

end ConcreteSoundness

end LonelyRunner.SpecConeSound
