module

public import LonelyRunner.Sieve.SpecConeSound

@[expose] public section

/-!
# `SpecConeV3` Profile Bridge (Generalized Copy for `SpecConeV5`)

Verbatim copy of the private `SpecConeV3` profile-enumeration bridge from
`RelationCapsSpecConeV3` (whose helper lemmas are `private` there and therefore not importable),
generalized so that each profile leaf may additionally be discharged by an extra `SpecConeV5`
certifier. No frozen file is modified.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3

private lemma foldl_mul_eq_prod_sc (l : List ℕ) : l.foldl (· * ·) 1 = l.prod := by
  have h1 : ∀ (xs : List ℕ) (init : ℕ), xs.foldl (· * ·) init = init * xs.prod := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x t ih => intro init; rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]
  rw [h1, one_mul]

private lemma list_prod_le_pow_sc (l : List ℕ) (M : ℕ) (hM : ∀ w ∈ l, w ≤ M) :
    l.prod ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hM w (by simp)) (ih (fun u hu => hM u (by simp [hu])))

private lemma list_sum_le_mul_sc (l : List ℕ) (M : ℕ) (hM : ∀ w ∈ l, w ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    have hle := hM w (by simp)
    have ih' := ih (fun u hu => hM u (by simp [hu]))
    omega

private lemma normSq_eq_l1Weight_of_ternary_sc {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) :
    normSq (vecR x) = (l1Weight x : ℝ) := by
  unfold normSq dotVec l1Weight vecR
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hx i with h | h | h <;> simp [h]

private lemma ternary_eq_zero_of_l1Weight_le_two_sc {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {z : Fin a → ℤ} (hz : z ∈ ternaryRels v) (hw : l1Weight z ≤ 2) : z = 0 := by
  have hbox := (mem_ternaryRels.mp hz).1
  have horth := (mem_ternaryRels.mp hz).2
  by_contra hne
  have hex : ∃ i, z i ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hi1 : (z i).natAbs = 1 := by rcases hbox i with h | h | h <;> simp_all
  have hother : ∑ j ∈ Finset.univ.erase i, (z j).natAbs ≤ 1 := by
    have hsum := Finset.add_sum_erase Finset.univ (fun j => (z j).natAbs) (Finset.mem_univ i)
    unfold l1Weight at hw; omega
  by_cases h0 : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 0
  · have hzj : ∀ j ≠ i, z j = 0 := fun j hj => by
      have hle := Finset.single_le_sum (f := fun k => (z k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      exact Int.natAbs_eq_zero.mp (by omega)
    have hsum1 : ∑ j : Fin a, z j * (v j : ℤ) = z i * (v i : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hz0 : ∑ j ∈ Finset.univ.erase i, z j * (v j : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hzj j (Finset.ne_of_mem_erase hj), zero_mul]
      rw [hz0, add_zero]
    rw [hsum1] at horth
    have hvi : (v i : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (ne_of_gt (hv_pos i))
    rcases mul_eq_zero.mp horth with hz_zero | hv_zero
    · exact hi hz_zero
    · exact hvi hv_zero
  · have h1 : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 1 := by omega
    obtain ⟨j, hj, hzj_pos⟩ : ∃ j ∈ Finset.univ.erase i, 0 < (z j).natAbs := by
      by_contra hall; push Not at hall
      have : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 0 :=
        Finset.sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (by have := hall k hk; omega)
      omega
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hj1 : (z j).natAbs = 1 := by rcases hbox j with h | h | h <;> simp_all
    have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, z k = 0 := fun k hk => by
      have hsum_j := Finset.add_sum_erase (Finset.univ.erase i) (fun m => (z m).natAbs) hj
      have hk_le := Finset.single_le_sum (f := fun m => (z m).natAbs) (fun _ _ => Nat.zero_le _) hk
      exact Int.natAbs_eq_zero.mp (by omega)
    have hsum2 : ∑ k : Fin a, z k * (v k : ℤ) = z i * (v i : ℤ) + z j * (v j : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
      have hz0 : ∑ k ∈ (Finset.univ.erase i).erase j, z k * (v k : ℤ) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hrest k hk, zero_mul]
      rw [hz0, add_zero]
    rw [hsum2] at horth
    have hvi_pos : 0 < v i := hv_pos i
    have hvj_pos : 0 < v j := hv_pos j
    have hv_ne : v i ≠ v j := fun heq => hji (hv_inj heq).symm
    rcases hbox i with hi' | hi' | hi' <;> rcases hbox j with hj' | hj' | hj' <;>
      simp [hi', hj'] at hi hj1 horth <;> omega

private lemma filter_le_length_iff_mono_sc {r : ℕ} (sFn : Fin r → ℕ)
    (hs_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → sFn k1 ≤ sFn k2) (w : ℕ) :
    let jw := ((List.ofFn sFn).filter (· ≤ w)).length
    jw ≤ r ∧ ∀ k : Fin r, k.1 < jw ↔ sFn k ≤ w := by
  classical
  let s := List.ofFn sFn
  set jw := (s.filter (· ≤ w)).length
  have hjw_le : jw ≤ r := by
    have h1 := List.length_filter_le (fun x => decide (x ≤ w)) s
    simpa [s, List.length_ofFn] using h1
  have hlen_eq : jw = (Finset.univ.filter fun k : Fin r => sFn k ≤ w).card := by
    have hs_eq : s = (List.finRange r).map sFn := by
      apply List.ext_getElem (by simp [s])
      intro i hi1 hi2; simp [s]
    dsimp only [jw]
    rw [hs_eq, List.filter_map, List.length_map]
    change ((List.finRange r).filter fun k => decide (sFn k ≤ w)).length = _
    have hnodup : ((List.finRange r).filter (fun k => decide (sFn k ≤ w))).Nodup :=
      (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext k; simp
  refine ⟨hjw_le, fun k => ?_⟩
  let A := Finset.univ.filter fun m : Fin r => sFn m ≤ w
  have hA_down : ∀ m1 m2 : Fin r, m1 ≤ m2 → m2 ∈ A → m1 ∈ A := fun m1 m2 hle hm2 => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm2 ⊢
    exact le_trans (hs_mono m1 m2 hle) hm2
  have hk_lt_r : k.1 < r := k.2
  constructor
  · intro hk_lt
    by_contra hk_gt
    have hsub : A ⊆ Finset.univ.filter (fun m : Fin r => m.1 < k.1) := fun m hm => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hmk; push Not at hmk
      have hmem : k ∈ A := hA_down k m (Fin.mk_le_mk.mpr hmk) hm
      exact hk_gt (Finset.mem_filter.mp hmem).2
    have hcard_le : A.card ≤ k.1 := by
      have h1 : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card = k.1 := by
        have hbij : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card = (Finset.univ : Finset (Fin k.1)).card :=
          Finset.card_bij (fun m hm => (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin k.1))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        simpa using hbij
      exact le_trans (Finset.card_le_card hsub) (le_of_eq h1)
    rw [hlen_eq] at hk_lt; dsimp only [A] at hcard_le; omega
  · intro hsk
    have hsub : Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1) ⊆ A := fun m hm =>
      hA_down m k (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hm).2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk⟩)
    have hcard_ge : k.1 + 1 ≤ A.card := by
      have h1 : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card = k.1 + 1 := by
        have hbij : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card = (Finset.univ : Finset (Fin (k.1 + 1))).card :=
          Finset.card_bij (fun m hm => (⟨m.1, by have := (Finset.mem_filter.mp hm).2; omega⟩ : Fin (k.1 + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by have hb := b.2; have hk := k.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have hb := b.2; omega⟩, rfl⟩)
        simpa using hbij
      exact le_trans (le_of_eq h1.symm) (Finset.card_le_card hsub)
    rw [hlen_eq]; dsimp only [A] at hcard_ge; omega

private lemma odd_ternary_prefix_le_two_pow_sc {a r : ℕ} {v : Fin a → ℕ}
    {h : Fin r → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0)
    (S : Finset (Fin a → ℤ))
    (hS_odd : ∀ x ∈ S, x ∈ ternaryRels v ∧ Odd (l1Weight x))
    (hS_uniq : ∀ x ∈ S, ∀ y ∈ S, suppVec x = suppVec y → x = y ∨ x = -y)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r)
    (hS_span : ∀ x ∈ S, vecQ x ∈ Submodule.span ℚ
      (Set.range fun k : Fin j => vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩))) :
    S.card ≤ 2 ^ j := by
  let hjf : Fin j → Fin a → ℤ := fun k => h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩
  have hjf_li : LinearIndependent ℚ (fun k => vecQ (hjf k)) :=
    hh_li.comp (fun k : Fin j => (⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩ : Fin r))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  exact odd_ternary_in_span_card_le_two_pow hj1 (v := v) (h := hjf)
    hjf_li (fun k => hh_orth ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩) S hS_odd hS_span hS_uniq

private lemma foldl_max_ge_mem_sc {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hge : ∀ (xs : List ℕ) (z : ℕ), z ≤ xs.foldl max z := by
        intro xs; induction xs with
        | nil => intro z; exact le_rfl
        | cons a as iha => intro z; rw [List.foldl_cons]; exact le_trans (le_max_left z a) (iha _)
      exact le_trans (le_max_right init x) (hge ys _)
    · exact ih hmem

private lemma hyperplane_div_mono_sc {b0 b1 c1 c2 q : ℕ}
    (hb : b1 ≤ b0) (hc2 : 1 ≤ c2) (hc12 : c2 ≤ c1)
    (hq : q * 2 ^ (c1 - 1) + (2 ^ (c1 - 1) - 1) * b0 ≤ (2 ^ c1 - 1) * b1) :
    q * 2 ^ (c2 - 1) + (2 ^ (c2 - 1) - 1) * b0 ≤ (2 ^ c2 - 1) * b1 := by
  set m := 2 ^ (c1 - c2)
  have hm1 : 1 ≤ m := Nat.one_le_pow _ 2 (by omega)
  have hp1 : 2 ^ (c1 - 1) = m * 2 ^ (c2 - 1) := by
    dsimp only [m]; rw [← pow_add]; congr 1; omega
  have hp2 : 2 ^ c1 = 2 * 2 ^ (c1 - 1) := by
    conv_lhs => rw [show c1 = (c1 - 1) + 1 by omega, pow_succ, mul_comm]
  have hp2' : 2 ^ c2 = 2 * 2 ^ (c2 - 1) := by
    conv_lhs => rw [show c2 = (c2 - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hp2] at hq
  rw [hp2']
  have hp_pos1 : 1 ≤ 2 ^ (c1 - 1) := Nat.one_le_pow _ 2 (by omega)
  have hp_pos2 : 1 ≤ 2 ^ (c2 - 1) := Nat.one_le_pow _ 2 (by omega)
  zify [hp_pos1, hp_pos2, show 1 ≤ 2 * 2 ^ (c1 - 1) by omega, show 1 ≤ 2 * 2 ^ (c2 - 1) by omega] at hq ⊢
  have hp1z : (2 : ℤ) ^ (c1 - 1) = (m : ℤ) * (2 : ℤ) ^ (c2 - 1) := by exact_mod_cast hp1
  rw [hp1z] at hq
  have hbz : (b1 : ℤ) ≤ (b0 : ℤ) := by exact_mod_cast hb
  have hm1z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
  have hd : (m : ℤ) * ((q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
      2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ)) ≤ (b0 : ℤ) - (b1 : ℤ) := by linarith
  by_cases hneg : (q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
      2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ) ≤ 0
  · linarith
  · push Not at hneg
    have h1 : (q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
        2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ) ≤
        (m : ℤ) * ((q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
          2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ)) := by nlinarith
    linarith

private lemma hyperplaneCapFromB01_mono_sc {b0 b1 c1 c2 : ℕ} (hb : b1 ≤ b0) (hle : c2 ≤ c1) :
    hyperplaneCapFromB01 c1 b0 b1 ≤ hyperplaneCapFromB01 c2 b0 b1 := by
  unfold hyperplaneCapFromB01
  by_cases hc2 : c2 = 0
  · subst hc2
    by_cases hc1 : c1 = 0
    · subst hc1; simp
    · simp only [beq_self_eq_true, ↓reduceIte, hc1, beq_iff_eq]
      exact le_trans (min_le_left _ _) hb
  · have hc1 : c1 ≠ 0 := by omega
    simp only [hc1, hc2, beq_iff_eq, ↓reduceIte]
    refine le_min (min_le_left _ _) ?_
    set d1 := min c1 20
    set d2 := min c2 20
    have hd2 : 1 ≤ d2 := by omega
    have hd12 : d2 ≤ d1 := by omega
    set q := ((2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0) / 2 ^ (d1 - 1)
    by_cases hsub : (2 ^ (d1 - 1) - 1) * b0 ≤ (2 ^ d1 - 1) * b1
    · have hq_mul : q * 2 ^ (d1 - 1) ≤ (2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0 :=
        Nat.div_mul_le_self ((2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0) (2 ^ (d1 - 1))
      have hq_ineq : q * 2 ^ (d1 - 1) + (2 ^ (d1 - 1) - 1) * b0 ≤ (2 ^ d1 - 1) * b1 := by omega
      have hq2 := hyperplane_div_mono_sc hb hd2 hd12 hq_ineq
      have hq2' : q * 2 ^ (d2 - 1) ≤ (2 ^ d2 - 1) * b1 - (2 ^ (d2 - 1) - 1) * b0 := by omega
      have hdiv := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity : 2 ^ (d2 - 1) ≠ 0))).mpr hq2'
      exact le_trans (min_le_right _ _) hdiv
    · have hq0 : q = 0 := by
        dsimp only [q]
        have hzero : (2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0 = 0 := by omega
        rw [hzero]; simp
      exact le_trans (min_le_right _ _) (by rw [hq0]; exact Nat.zero_le _)

private lemma card_powersetCard_even_inter_sc {a u : ℕ} (T : Finset (Fin a)) :
    ((Finset.univ : Finset (Fin a)).powersetCard u |>.filter
      fun S => Even (S ∩ T).card).card = codim1Sum a u T.card := by
  classical
  set k := T.card
  let A := ((Finset.univ : Finset (Fin a)).powersetCard u).filter fun S => Even (S ∩ T).card
  let fib : ℕ → Finset (Finset (Fin a)) := fun i =>
    A.filter fun S => (S ∩ T).card = 2 * i
  have hpart : A = (Finset.range (min k u / 2 + 1)).biUnion fib := by
    ext S; simp only [A, fib, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hSu, hEv⟩
      obtain ⟨m, hm⟩ := hEv
      have hle_k : (S ∩ T).card ≤ k := Finset.card_le_card Finset.inter_subset_right
      have hle_u : (S ∩ T).card ≤ u := hSu ▸ Finset.card_le_card Finset.inter_subset_left
      refine ⟨m, by omega, ⟨hSu, ⟨m, hm⟩⟩, by omega⟩
    · rintro ⟨_, _, ⟨hSu, hEv⟩, _⟩; exact ⟨hSu, hEv⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (min k u / 2 + 1) : Set ℕ) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j)
    rw [Finset.disjoint_left]; intro S h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hfib_card : ∀ i ∈ Finset.range (min k u / 2 + 1),
      (fib i).card = Nat.choose k (2 * i) * Nat.choose (a - k) (u - 2 * i) := by
    intro i hi
    have hi_le : 2 * i ≤ u := by have := Finset.mem_range.mp hi; omega
    let B := T.powersetCard (2 * i) ×ˢ (Finset.univ \ T).powersetCard (u - 2 * i)
    have hcardB : B.card = Nat.choose k (2 * i) * Nat.choose (a - k) (u - 2 * i) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
      have hc : (Finset.univ \ T).card = a - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
      rw [hc]
    rw [← hcardB]
    have hsplit_union : ∀ S : Finset (Fin a), (S ∩ T) ∪ (S \ T) = S := fun S => by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
    · intro S hS
      have hSA := (Finset.mem_filter.mp hS).1
      have hSt := (Finset.mem_filter.mp hS).2
      have hSu := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSA).1).2
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hSt⟩, ⟨fun x hx => by
        rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ x, hx.2⟩, ?_⟩⟩
      have hdisjST : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hsum := Finset.card_union_of_disjoint hdisjST
      rw [hsplit_union S, hSu, hSt] at hsum; dsimp only; omega
    · intro S1 _ S2 _ heq
      have h1 : S1 ∩ T = S2 ∩ T := congrArg Prod.fst heq
      have h2 : S1 \ T = S2 \ T := congrArg Prod.snd heq
      rw [← hsplit_union S1, ← hsplit_union S2, h1, h2]
    · rintro ⟨P, Q⟩ hPQ
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hPQ
      rcases hPQ with ⟨⟨hPT, hPcard⟩, ⟨hQT, hQcard⟩⟩
      have hdisjPQ : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ =>
        (Finset.mem_sdiff.mp (hQT hxQ)).2 (hPT hxP)
      have hint : (P ∪ Q) ∩ T = P := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxQ, hxT⟩
          · exact hxP
          · exact absurd hxT (Finset.mem_sdiff.mp (hQT hxQ)).2
        · intro hxP; exact ⟨Or.inl hxP, hPT hxP⟩
      have hsdiff : (P ∪ Q) \ T = Q := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxQ, hxT⟩
          · exact absurd (hPT hxP) hxT
          · exact hxQ
        · intro hxQ; exact ⟨Or.inr hxQ, (Finset.mem_sdiff.mp (hQT hxQ)).2⟩
      refine ⟨P ∪ Q, ?_, Prod.ext hint hsdiff⟩
      simp only [fib, A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisjPQ, hPcard, hQcard]; omega
      · rw [hint, hPcard]; exact ⟨i, by omega⟩
      · rw [hint, hPcard]
  change A.card = codim1Sum a u k
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card]
  unfold codim1Sum
  induction (min k u / 2 + 1) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

private lemma card_supps_le_hyperplaneOddWtCap_sc {a r j u : ℕ} {v : Fin a → ℕ}
    {h : Fin r → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) (hja : j ≤ a) (hu_odd : Odd u)
    (Ku : Finset (Fin a → ℤ))
    (hKu_ter : ∀ x ∈ Ku, x ∈ ternaryRels v ∧ l1Weight x = u)
    (hKu_span : ∀ x ∈ Ku, vecQ x ∈ Submodule.span ℚ
      (Set.range fun k : Fin j => vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩))) :
    (Ku.image supp).card ≤ hyperplaneOddWtCap a (a - j) u := by
  classical
  set supps := Ku.image supp
  set b0 := Nat.choose a u
  set b1 := min (maxWtCodim1 a u) b0
  have hsupps_sub : supps ⊆ (Finset.univ : Finset (Fin a)).powersetCard u := by
    intro S hS; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hKu_ter x hx).1).1)]
    exact (hKu_ter x hx).2
  have hsupps_le_b0 : supps.card ≤ b0 := by simpa [b0] using Finset.card_le_card hsupps_sub
  by_cases hcod0 : a - j = 0
  · unfold hyperplaneOddWtCap hyperplaneCapFromB01; simp [hcod0]; exact hsupps_le_b0
  by_cases hemp : supps = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hne : supps.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
  obtain ⟨S0, hS0⟩ := hne
  obtain ⟨x0, hx0, _⟩ := Finset.mem_image.mp hS0
  have hua : u ≤ a := by
    have := (Finset.mem_powersetCard.mp (hsupps_sub hS0)).2
    have hle := Finset.card_le_card (Finset.subset_univ S0)
    simpa [this] using hle
  let hjf : Fin j → Fin a → ℤ := fun k => h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩
  have hjf_li : LinearIndependent ℚ (fun k => vecQ (hjf k)) :=
    hh_li.comp (fun k : Fin j => (⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩ : Fin r))
      (fun a1 b1 hab => Fin.ext (by simpa using congrArg Fin.val hab))
  obtain ⟨b, _, _, _, _, _, _, hsat, _, _⟩ := exists_saturated_basis_with_index hja hjf_li
    (fun k => hh_orth ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩)
  let L : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin j → ZMod 2) :=
    { toFun := fun w k => ∑ i : Fin a, w i * (b k i : ZMod 2)
      map_add' := fun w1 w2 => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let Kperp : Submodule (ZMod 2) (Fin a → ZMod 2) := LinearMap.ker L
  set C := Module.finrank (ZMod 2) Kperp
  have hC_ge : a - j ≤ C := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 2) (Fin a → ZMod 2) = a := by simp
    have hrng : Module.finrank (ZMod 2) (LinearMap.range L) ≤ j := by
      have h1 := Submodule.finrank_le (LinearMap.range L); simpa using h1
    have hker : Module.finrank (ZMod 2) (LinearMap.ker L) = C := rfl
    omega
  have hC_pos : 1 ≤ C := by omega
  let U : Finset (Fin a → ZMod 2) := Finset.univ.filter fun w => w ∈ Kperp
  have hU_card : U.card = 2 ^ C := by
    have h1 : U.card = Fintype.card Kperp := by rw [Fintype.card_subtype]
    rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := Kperp)]; simp [C]
  have h0_mem_U : (0 : Fin a → ZMod 2) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Kperp.zero_mem⟩
  have hU_erase_card : (U.erase 0).card = 2 ^ C - 1 := by rw [Finset.card_erase_of_mem h0_mem_U, hU_card]
  have horth_supp : ∀ x ∈ Ku, ∀ w ∈ U, ∑ i ∈ supp x, w i = 0 := by
    intro x hx w hw
    have hwK : w ∈ Kperp := (Finset.mem_filter.mp hw).2
    obtain ⟨c, hc⟩ := hsat x (hKu_span x hx)
    have hsum1 : ∑ i ∈ supp x, w i = ∑ i : Fin a, w i * (x i : ZMod 2) := by
      unfold supp; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (mem_ternaryRels.mp (hKu_ter x hx).1).1 i with h1 | h1 | h1 <;> simp [h1]
    rw [hsum1]
    have hsum2 : ∑ i : Fin a, w i * (x i : ZMod 2) =
        ∑ k : Fin j, (c k : ZMod 2) * (∑ i : Fin a, w i * (b k i : ZMod 2)) := by
      have hxi : ∀ i : Fin a, (x i : ZMod 2) = ∑ k : Fin j, (c k : ZMod 2) * (b k i : ZMod 2) := fun i => by
        have h1 := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1]; push_cast; rfl
      calc ∑ i : Fin a, w i * (x i : ZMod 2)
          = ∑ i : Fin a, ∑ k : Fin j, (c k : ZMod 2) * (w i * (b k i : ZMod 2)) :=
            Finset.sum_congr rfl fun i _ => by rw [hxi i, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin j, ∑ i : Fin a, (c k : ZMod 2) * (w i * (b k i : ZMod 2)) := Finset.sum_comm
        _ = ∑ k : Fin j, (c k : ZMod 2) * (∑ i : Fin a, w i * (b k i : ZMod 2)) :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hsum2]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk0 : L w k = 0 := congrFun (LinearMap.mem_ker.mp hwK) k
    change (c k : ZMod 2) * L w k = 0; rw [hk0, mul_zero]
  have h1_not_U : (fun _ : Fin a => (1 : ZMod 2)) ∉ U := by
    intro h1U
    have h0 := horth_supp x0 hx0 (fun _ => 1) h1U
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
    have hcard0 : (supp x0).card = u := by
      rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hKu_ter x0 hx0).1).1)]
      exact (hKu_ter x0 hx0).2
    rw [hcard0] at h0; obtain ⟨m, rfl⟩ := hu_odd; push_cast at h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add] at h0; exact one_ne_zero h0
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hadd2 : ∀ z : ZMod 2, z + z = 0 := by decide
  let AllU := (Finset.univ : Finset (Fin a)).powersetCard u
  have hH_le_b1 : ∀ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card ≤ b1 := by
    intro w hw
    have hwU := (Finset.mem_erase.mp hw).2
    have hw0 := (Finset.mem_erase.mp hw).1
    have hw1 : w ≠ fun _ => 1 := fun heq => h1_not_U (heq ▸ hwU)
    let Tw := Finset.univ.filter fun i : Fin a => w i ≠ 0
    have hk_pos : 1 ≤ Tw.card := by
      have hex : ∃ i, w i ≠ 0 := by by_contra hno; push Not at hno; exact hw0 (funext hno)
      obtain ⟨i, hi⟩ := hex
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hk_lt : Tw.card < a := by
      have hex : ∃ i, w i = 0 := by
        by_contra hno; push Not at hno
        apply hw1; funext i
        rcases hz2 (w i) with h0 | h1
        · exact absurd h0 (hno i)
        · exact h1
      obtain ⟨i, hi⟩ := hex
      have hss : Tw ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by
          have hmem : i ∈ Tw := heq.symm ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp hmem).2 hi⟩
      simpa using Finset.card_lt_card hss
    have heq_fil : (AllU.filter fun S => ∑ i ∈ S, w i = 0) =
        AllU.filter fun S => Even (S ∩ Tw).card := by
      ext S; simp only [Finset.mem_filter]
      have hsum_eq : ∑ i ∈ S, w i = ((S ∩ Tw).card : ZMod 2) := by
        have h1 : ∑ i ∈ S, w i = ∑ i ∈ S ∩ Tw, (1 : ZMod 2) := by
          rw [← Finset.sum_subset Finset.inter_subset_left]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hwi := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
            rcases hz2 (w i) with h0 | h1
            · exact absurd h0 hwi
            · exact h1
          · intro i hi hnot; by_contra hne0
            exact hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩)
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      constructor <;> rintro ⟨hS, hcond⟩ <;> refine ⟨hS, ?_⟩
      · rw [hsum_eq, ZMod.natCast_eq_zero_iff] at hcond; exact even_iff_two_dvd.mpr hcond
      · rw [hsum_eq, ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp hcond
    refine le_min ?_ (by simpa [AllU, b0] using Finset.card_le_card (Finset.filter_subset _ AllU))
    rw [heq_fil, card_powersetCard_even_inter_sc Tw]
    unfold maxWtCodim1
    have hcond_f : (a ≤ 1 || u > a) = false := by
      simp [decide_eq_false (by omega : ¬ a ≤ 1), decide_eq_false (by omega : ¬ u > a)]
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    have hmem : codim1Sum a u Tw.card ∈ ((List.range (a - 1)).map fun i => codim1Sum a u (i + 1)) := by
      rw [List.mem_map]; exact ⟨Tw.card - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    exact foldl_max_ge_mem_sc hmem
  have hsupps_le_b1 : supps.card ≤ b1 := by
    have hUne : (U.erase 0).Nonempty := Finset.card_pos.mp (by
      rw [hU_erase_card]; have : 2 ≤ 2 ^ C := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hC_pos); omega)
    obtain ⟨w, hw⟩ := hUne
    have hsub : supps ⊆ AllU.filter fun S => ∑ i ∈ S, w i = 0 := fun S hS => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨hsupps_sub hS, horth_supp x hx w (Finset.mem_erase.mp hw).2⟩
    exact le_trans (Finset.card_le_card hsub) (hH_le_b1 w hw)
  let P := ((U.erase 0) ×ˢ AllU).filter fun p => ∑ i ∈ p.2, p.1 i = 0
  have hP_upper : P.card ≤ (2 ^ C - 1) * b1 := by
    have h1 : P.card = ∑ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card := by
      have hbi : P = (U.erase 0).biUnion fun w => (AllU.filter fun S => ∑ i ∈ S, w i = 0).image (fun S => (w, S)) := by
        ext ⟨w, S⟩; simp [P]; tauto
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ => Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
      · intro w1 _ w2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    rw [h1]
    calc ∑ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card
        ≤ ∑ _w ∈ U.erase 0, b1 := Finset.sum_le_sum hH_le_b1
      _ = (2 ^ C - 1) * b1 := by rw [Finset.sum_const, smul_eq_mul, hU_erase_card]
  have hP_lower : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ P.card := by
    have h1 : P.card = ∑ S ∈ AllU, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      have hbi : P = AllU.biUnion fun S => ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).image (fun w => (w, S)) := by
        ext ⟨w, S⟩; simp [P]; tauto
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun S _ => Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
      · intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.snd heq).symm
    have hfib_in : ∀ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card = 2 ^ C - 1 := by
      intro S hS; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.filter_true_of_mem fun w hw => horth_supp x hx w (Finset.mem_erase.mp hw).2, hU_erase_card]
    have hfib_any : ∀ S ∈ AllU, 2 ^ (C - 1) - 1 ≤ ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      intro S _
      by_cases hall : ∀ w ∈ U, ∑ i ∈ S, w i = 0
      · rw [Finset.filter_true_of_mem fun w hw => hall w (Finset.mem_erase.mp hw).2, hU_erase_card]
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : C - 1 ≤ C); omega
      · push Not at hall; obtain ⟨w0, hw0U, hw0ne⟩ := hall
        have hw0_1 : ∑ i ∈ S, w0 i = 1 := by rcases hz2 (∑ i ∈ S, w0 i) with h | h; exact absurd h hw0ne; exact h
        let U0 := U.filter fun w => ∑ i ∈ S, w i = 0
        let U1 := U.filter fun w => ∑ i ∈ S, w i = 1
        have hdisj01 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun w h1 h2 => by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact zero_ne_one e2
        have hunion01 : U0 ∪ U1 = U := by
          ext w; simp only [U0, U1, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases hz2 (∑ i ∈ S, w i) with hs | hs; exact Or.inl ⟨h, hs⟩; exact Or.inr ⟨h, hs⟩
        have hcard_eq : U0.card = U1.card := by
          refine Finset.card_bij (fun w _ => w + w0) ?_ ?_ ?_
          · intro w hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Kperp.add_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_filter.mp hw0U).2⟩, ?_⟩
            simp only [Pi.add_apply, Finset.sum_add_distrib, (Finset.mem_filter.mp hw).2, hw0_1, zero_add]
          · intro w1 _ w2 _ heq; exact add_right_cancel heq
          · intro w hw
            refine ⟨w + w0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Kperp.add_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_filter.mp hw0U).2⟩, ?_⟩, ?_⟩
            · simp only [Pi.add_apply, Finset.sum_add_distrib, (Finset.mem_filter.mp hw).2, hw0_1]; decide
            · funext i; simp only [Pi.add_apply]; rw [add_assoc, hadd2 (w0 i), add_zero]
        have hU0_card : U0.card = 2 ^ (C - 1) := by
          have hsum := Finset.card_union_of_disjoint hdisj01
          rw [hunion01, hU_card, hcard_eq] at hsum
          have hp2 : 2 ^ C = 2 * 2 ^ (C - 1) := by conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        have h0_U0 : (0 : Fin a → ZMod 2) ∈ U0 := Finset.mem_filter.mpr ⟨h0_mem_U, by simp⟩
        have heq_er : (U.erase 0).filter (fun w => ∑ i ∈ S, w i = 0) = U0.erase 0 := by
          ext w; simp only [U0, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq_er, Finset.card_erase_of_mem h0_U0, hU0_card]
    rw [h1]
    have hsplitA : AllU = supps ∪ (AllU \ supps) := (Finset.union_sdiff_of_subset hsupps_sub).symm
    have hsum_split : ∑ S ∈ AllU, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card =
        (∑ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card) +
        (∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card) := by
      conv_lhs => rw [hsplitA]
      exact Finset.sum_union Finset.disjoint_sdiff
    rw [hsum_split]
    have hAllU_card : AllU.card = b0 := by
      dsimp only [AllU, b0]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsdiff_card : (AllU \ supps).card = b0 - supps.card := by
      rw [Finset.card_sdiff_of_subset hsupps_sub, hAllU_card]
    have hsum1 : ∑ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card =
        supps.card * (2 ^ C - 1) := by rw [Finset.sum_congr rfl hfib_in, Finset.sum_const, smul_eq_mul]
    have hsum2 : (b0 - supps.card) * (2 ^ (C - 1) - 1) ≤
        ∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      calc (b0 - supps.card) * (2 ^ (C - 1) - 1)
          = ∑ _S ∈ AllU \ supps, (2 ^ (C - 1) - 1) := by rw [Finset.sum_const, smul_eq_mul, hsdiff_card]
        _ ≤ ∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card :=
            Finset.sum_le_sum fun S hS => hfib_any S (Finset.mem_sdiff.mp hS).1
    have hp2 : 2 ^ C = 2 * 2 ^ (C - 1) := by conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
    have hp_pos : 1 ≤ 2 ^ (C - 1) := Nat.one_le_pow _ 2 (by omega)
    have hstep : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 =
        supps.card * (2 ^ C - 1) + (b0 - supps.card) * (2 ^ (C - 1) - 1) := by
      rw [hp2]; zify [hsupps_le_b0, hp_pos, show 1 ≤ 2 * 2 ^ (C - 1) by omega]; ring
    omega
  have hmain : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ (2 ^ C - 1) * b1 :=
    le_trans hP_lower hP_upper
  unfold hyperplaneOddWtCap hyperplaneCapFromB01
  simp only [hcod0, beq_iff_eq, ↓reduceIte]
  refine le_min hsupps_le_b1 ?_
  set c := min (a - j) 20
  have hred := hyperplane_div_mono_sc (min_le_right _ _ : b1 ≤ b0) (by omega : 1 ≤ c) (by omega : c ≤ C) hmain
  have hred' : supps.card * 2 ^ (c - 1) ≤ (2 ^ c - 1) * b1 - (2 ^ (c - 1) - 1) * b0 :=
    Nat.le_sub_of_add_le hred
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity : 2 ^ (c - 1) ≠ 0))).mpr hred'

private lemma card_K_le_cumKBound_sc {a r : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (K : Finset (Fin a → ℤ))
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (w : ℕ) :
    (K.filter fun x => l1Weight x ≤ w).card ≤
      cumKBound a (List.ofFn fun k => l1Weight (h k)) w := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let sFn : Fin r → ℕ := fun k => l1Weight (h k)
  let s : List ℕ := List.ofFn sFn
  have hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0 :=
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
  have hO_ge3 : ∀ x ∈ O, 3 ≤ l1Weight x := fun x hx => by
    by_contra hlt
    have h0 := ternary_eq_zero_of_l1Weight_le_two_sc hv_pos hv_inj (Finset.mem_filter.mp hx).1 (by omega)
    have ho := (Finset.mem_filter.mp hx).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
  have hprefix_span : ∀ u (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ u →
      ∀ (ju : ℕ) (hju_eq : ju = ((List.ofFn sFn).filter (· ≤ u)).length) (hju_le : ju ≤ r),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin ju =>
          vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩)) := by
    intro u x hxO hxu ju hju_eq hju_le
    obtain ⟨_, hju_iff⟩ := filter_le_length_iff_mono_sc sFn hh_mono u
    by_cases hju_r : ju = r
    · have hsp := hh_span x hxO
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp
      refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩
      rw [← hc]
      refine Finset.sum_bij (fun k _ => (⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · have hju_lt : ju < r := by omega
      by_contra hnmem
      have hgre := hh_greedy ⟨ju, hju_lt⟩ x hxO (by intro hmem; apply hnmem; simpa using hmem)
      have hnot_lt : ¬ (⟨ju, hju_lt⟩ : Fin r).1 < ju := by simp
      have hgt : u < sFn ⟨ju, hju_lt⟩ := by
        by_contra hle
        have hlt := (hju_iff ⟨ju, hju_lt⟩).mpr (by omega)
        rw [← hju_eq] at hlt; exact hnot_lt hlt
      change sFn ⟨ju, hju_lt⟩ ≤ l1Weight x at hgre; omega
  have hK_empty_of_zero : ∀ u, (s.filter (· ≤ u)).length = 0 →
      (K.filter fun x => l1Weight x ≤ u) = ∅ := by
    intro u hu0; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    have hxO := hK_sub (Finset.mem_filter.mp hx).1
    have hsp := hprefix_span u x hxO (Finset.mem_filter.mp hx).2 0 hu0.symm (Nat.zero_le r)
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp; obtain ⟨c, hc⟩ := hsp
    have hx0' : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun (by rw [← hc]; simp : vecQ x = 0) i)
    have hge3 := hO_ge3 x hxO; rw [hx0'] at hge3; simp [l1Weight] at hge3
  unfold cumKBound
  set jw := (s.filter (· ≤ w)).length with hjw_eq
  have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
  dsimp only
  by_cases hj0 : jw = 0
  · change (K.filter fun x => l1Weight x ≤ w).card ≤ if jw == 0 then 0 else _
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    rw [hK_empty_of_zero w hj0, Finset.card_empty]
  change (K.filter fun x => l1Weight x ≤ w).card ≤ if jw == 0 then 0 else _
  simp only [hj0, beq_iff_eq, ↓reduceIte]
  have hjw_pos : 1 ≤ jw := Nat.pos_of_ne_zero hj0
  let Kw := K.filter fun x => l1Weight x ≤ w
  have hle_2pow : Kw.card ≤ 2 ^ jw :=
    odd_ternary_prefix_le_two_pow_sc hh_li hh_orth Kw
      (fun x hx => let hxO := hK_sub (Finset.mem_filter.mp hx).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
      (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      jw hjw_pos hjw_le
      (fun x hx => hprefix_span w x (hK_sub (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2 jw hjw_eq hjw_le)
  let ws := (List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc u => acc + f u) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let layerFn : ℕ → ℕ := fun u =>
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have hfold_eq : ws.foldl (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 =
      (ws.map layerFn).sum := by
    have heq_f : (fun acc u =>
        let ju := (s.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) =
        (fun acc u => acc + layerFn u) := by
      funext acc u; dsimp only [layerFn]; split_ifs <;> omega
    rw [heq_f, hfold_add, zero_add]
  have hlayer_bd : ∀ i ∈ Finset.range ((w - 1) / 2),
      (K.filter fun x => l1Weight x = 2 * i + 3).card ≤ layerFn (2 * i + 3) := by
    intro i _
    let u := 2 * i + 3
    let Ku := K.filter fun x => l1Weight x = u
    set ju := (s.filter (· ≤ u)).length with hju_eq
    change Ku.card ≤ if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
    by_cases hju0 : ju = 0
    · simp only [hju0, beq_self_eq_true, ↓reduceIte]
      have hemp : Ku = ∅ := by
        have hsub : Ku ⊆ K.filter (fun x => l1Weight x ≤ u) := fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, le_of_eq (Finset.mem_filter.mp hx).2⟩
        rw [hK_empty_of_zero u hju0] at hsub; exact Finset.subset_empty.mp hsub
      rw [hemp, Finset.card_empty]
    simp only [hju0, beq_iff_eq, ↓reduceIte]
    have hju_pos : 1 ≤ ju := Nat.pos_of_ne_zero hju0
    have hju_le : ju ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono u).1
    have hra : r ≤ a := by have h1 := hh_li.fintype_card_le_finrank; simp at h1; exact h1
    refine le_min ?_ ?_
    · exact odd_ternary_prefix_le_two_pow_sc hh_li hh_orth Ku
        (fun x hx => let hxO := hK_sub (Finset.mem_filter.mp hx).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
        (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        ju hju_pos hju_le
        (fun x hx => hprefix_span u x (hK_sub (Finset.mem_filter.mp hx).1)
          (le_of_eq (Finset.mem_filter.mp hx).2) ju hju_eq hju_le)
    · let supps := Ku.image supp
      have hpart : Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; constructor
          · intro hx; exact Finset.mem_biUnion.mpr ⟨supp x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
          · intro hx; obtain ⟨S, _, hx_fil⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hx_fil).1
        · intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x hx1 hx2; exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hfib : ∀ S ∈ supps, (Ku.filter fun x => supp x = S).card ≤ 2 := fun S hS => by
        obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hS
        have hsub : (Ku.filter fun x => supp x = supp x0) ⊆ ({x0, -x0} : Finset (Fin a → ℤ)) := by
          intro y hy
          have hyK := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hy_supp := (Finset.mem_filter.mp hy).2
          have hsv : suppVec y = suppVec (x0 : Fin a → ℤ) := by
            funext idx
            have hy_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hyK)).1).1 idx
            have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx0).1)).1).1 idx
            have heq_mem : idx ∈ supp y ↔ idx ∈ supp x0 := by rw [hy_supp]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at heq_mem
            rcases hy_ter with h1 | h1 | h1 <;> rcases hx_ter with h2 | h2 | h2 <;> simp_all [suppVec]
          rcases hK_uniq y hyK x0 (Finset.mem_filter.mp hx0).1 hsv with rfl | rfl <;> simp
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hsupps_le : supps.card ≤ hyperplaneOddWtCap a (a - ju) u :=
        card_supps_le_hyperplaneOddWtCap_sc hh_li hh_orth hju_pos hju_le (le_trans hju_le hra)
          ⟨i + 1, by dsimp [u]; omega⟩ Ku
          (fun x hx => ⟨(Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx).1)).1, (Finset.mem_filter.mp hx).2⟩)
          (fun x hx => hprefix_span u x (hK_sub (Finset.mem_filter.mp hx).1)
            (le_of_eq (Finset.mem_filter.mp hx).2) ju hju_eq hju_le)
      calc Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := hpart
        _ ≤ ∑ _S ∈ supps, 2 := Finset.sum_le_sum hfib
        _ = 2 * supps.card := by simp [mul_comm]
        _ ≤ 2 * hyperplaneOddWtCap a (a - ju) u := Nat.mul_le_mul_left 2 hsupps_le
  have hKw_sub : Kw ⊆ (Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3 := by
    intro x hx
    have hxK := (Finset.mem_filter.mp hx).1; have hxw := (Finset.mem_filter.mp hx).2
    have hxO := hK_sub hxK; have hge3 := hO_ge3 x hxO
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hxO).2
    exact Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hxK, by omega⟩⟩
  have hsum_map : (ws.map layerFn).sum = ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := by
    dsimp only [ws]; rw [List.map_map]
    induction ((w - 1) / 2) with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp [Function.comp_def]
  have hle_sup : Kw.card ≤ (ws.map layerFn).sum := by
    rw [hsum_map]
    calc Kw.card ≤ ((Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3).card :=
          Finset.card_le_card hKw_sub
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), (K.filter fun x => l1Weight x = 2 * i + 3).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := Finset.sum_le_sum hlayer_bd
  dsimp only [s, sFn, ws] at hfold_eq; simp only [beq_iff_eq] at hfold_eq; rw [hfold_eq]
  exact le_min hle_2pow hle_sup

private lemma pascalRow_len_sc (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascalRow, pascalStep, ih]

private lemma pascalRow_getD_sc (n k : ℕ) : (pascalRow n).getD k 0 = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ k => simp [pascalRow]
  | succ n ih =>
    simp only [pascalRow, pascalStep]
    have hlen : (pascalRow n).length = n + 1 := pascalRow_len_sc n
    have hget : ∀ (l1 l2 : List ℕ) (m : ℕ), l1.length = l2.length →
        (List.zipWith (· + ·) l1 l2).getD m 0 = l1.getD m 0 + l2.getD m 0 := by
      intro l1; induction l1 with
      | nil => intro l2 m hl; cases l2 <;> simp_all
      | cons a l1 ih1 =>
        intro l2 m hl; cases l2 with
        | nil => simp at hl
        | cons b l2 =>
          cases m with
          | zero => simp
          | succ m => simpa using ih1 l2 m (by simpa using hl)
    rw [hget _ _ k (by simp [hlen])]
    have hL : (pascalRow n ++ [0]).getD k 0 = (pascalRow n).getD k 0 := by
      by_cases hk : k < n + 1
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlen, hk]
      · have h1 : (pascalRow n).length ≤ k := by omega
        by_cases hk1 : k = n + 1
        · subst hk1; simp [List.getD_eq_getElem?_getD, hlen]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h1,
            List.getElem?_eq_none (by simp; omega : ([0] : List ℕ).length ≤ k - (pascalRow n).length),
            List.getElem?_eq_none h1]
    rw [hL]
    cases k with
    | zero =>
      have h0 := ih 0; rw [Nat.choose_zero_right] at h0; simpa [List.getD_eq_getElem?_getD] using h0
    | succ k =>
      rw [List.getD_cons_succ, ih (k + 1), ih k, ← Nat.succ_eq_add_one k, Nat.choose_succ_succ n k]; omega

private lemma pascalTable_getD_sc (a n k : ℕ) (hn : n ≤ a) :
    ((pascalTable a).getD n []).getD k 0 = Nat.choose n k := by
  unfold pascalTable
  have hget : ((List.range (a + 1)).map pascalRow).getD n [] = pascalRow n := by
    simp [List.getD_eq_getElem?_getD, show n < a + 1 by omega]
  rw [hget, pascalRow_getD_sc]

private lemma maxWtCodim1Fast_eq_sc (a w : ℕ) :
    maxWtCodim1Fast (pascalTable a) a w = maxWtCodim1 a w := by
  unfold maxWtCodim1Fast maxWtCodim1
  split_ifs with h
  · rfl
  · congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi_lt : i < a - 1 := List.mem_range.mp hi
    unfold codim1SumFast codim1Sum; dsimp only; congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [pascalTable_getD_sc a (i + 1) (2 * j) (by omega),
        pascalTable_getD_sc a (a - (i + 1)) (w - 2 * j) (by omega)]

private def supSumPrefixSC (a : ℕ) (s : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun i =>
    let u := 2 * i + 3
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)).sum

private lemma r6AbelSum_eq_map_sum_sc (nOdd dNum dDen : ℕ) (M : ℕ → ℕ) :
    ((List.range ((nOdd - 1) / 2)).map fun i =>
      let w := 2 * i + 3
      M w * abelWeightCoeff nOdd dNum dDen w).sum =
    r6AbelSum nOdd dNum dDen M := by
  unfold r6AbelSum
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc w => acc + f w) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let f : ℕ → ℕ := fun w => M w * abelWeightCoeff nOdd dNum dDen w
  have heq : (fun acc w => if w < nOdd then acc + M w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
        else acc + M w * (dNum + w * dDen)) = fun acc w => acc + f w := by
    funext acc w; dsimp only [f, abelWeightCoeff]; split_ifs <;> ring_nf
  dsimp only; rw [heq, hfold_add, zero_add, List.map_map]; rfl

private lemma cumKBound_eq_supSum_sc (a : ℕ) (s : List ℕ) (k : ℕ) :
    cumKBound a s (2 * k + 3) =
      let jw := (s.filter (· ≤ 2 * k + 3)).length
      if jw == 0 then 0 else min (2 ^ jw) (supSumPrefixSC a s (k + 1)) := by
  unfold cumKBound supSumPrefixSC
  have h1 : (2 * k + 3 - 1) / 2 = k + 1 := by omega
  rw [h1]
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc u => acc + f u) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let f : ℕ → ℕ := fun u =>
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have heq : (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) =
      fun acc u => acc + f u := by
    funext acc u; dsimp only [f]; split_ifs <;> omega
  dsimp only; rw [heq, hfold_add, zero_add, List.map_map]; rfl

private lemma list_range_drop_cons_sc {n k : ℕ} (hk : k < n) :
    (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
  have hklen : k < (List.range n).length := by simp [hk]
  rw [← List.getElem_cons_drop hklen]; simp

private lemma cumKBound_mono_filter_sc (a : ℕ) {s1 s2 : List ℕ}
    (hs : ∀ u, (s1.filter (· ≤ u)).length ≤ (s2.filter (· ≤ u)).length) (w : ℕ) :
    cumKBound a s1 w ≤ cumKBound a s2 w := by
  unfold cumKBound
  have hfold_mono : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ) (i1 i2 : ℕ),
      i1 ≤ i2 → (∀ x, f1 x ≤ f2 x) →
      l.foldl (fun acc u => acc + f1 u) i1 ≤ l.foldl (fun acc u => acc + f2 u) i2 := by
    intro l f1 f2; induction l with
    | nil => intro i1 i2 hi _; exact hi
    | cons x xs ih => intro i1 i2 hi hf; exact ih _ _ (Nat.add_le_add hi (hf x)) hf
  let f1 : ℕ → ℕ := fun u =>
    let ju := (s1.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  let f2 : ℕ → ℕ := fun u =>
    let ju := (s2.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have hf : ∀ u, f1 u ≤ f2 u := fun u => by
    dsimp only [f1, f2]; have hu := hs u
    by_cases h1 : (s1.filter (· ≤ u)).length = 0
    · simp [h1]
    · have h2 : (s2.filter (· ≤ u)).length ≠ 0 := by omega
      simp only [h1, h2, beq_iff_eq, ↓reduceIte]
      exact min_le_min (Nat.pow_le_pow_right (by omega) hu)
        (Nat.mul_le_mul_left 2 (hyperplaneCapFromB01_mono_sc (min_le_right _ _) (Nat.sub_le_sub_left hu a)))
  have hsup1 : ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
      let ju := (s1.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 ≤
      ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
        let ju := (s2.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 := by
    have he1 : (fun acc u => let ju := (s1.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) = fun acc u => acc + f1 u := by
      funext acc u; dsimp only [f1]; split_ifs <;> omega
    have he2 : (fun acc u => let ju := (s2.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) = fun acc u => acc + f2 u := by
      funext acc u; dsimp only [f2]; split_ifs <;> omega
    rw [he1, he2]; exact hfold_mono _ f1 f2 0 0 le_rfl hf
  by_cases hw1 : (s1.filter (· ≤ w)).length = 0
  · simp [hw1]
  · have hw2 : (s2.filter (· ≤ w)).length ≠ 0 := by have := hs w; omega
    simp only [hw1, hw2, beq_iff_eq, ↓reduceIte]
    simp only [beq_iff_eq] at hsup1
    exact min_le_min (Nat.pow_le_pow_right (by omega) (hs w)) hsup1

private lemma filter_append_replicate_three_sc {rem : ℕ} (w : ℕ) (hw : 3 ≤ w) (acc : List ℕ) (u : ℕ) :
    (((List.replicate rem 3 ++ (w :: acc)).filter (· ≤ u)).length) ≤
      (((List.replicate (rem + 1) 3 ++ acc).filter (· ≤ u)).length) := by
  simp only [List.filter_append, List.length_append, List.filter_cons, List.replicate_succ]
  by_cases hwu : w ≤ u
  · have h3u : 3 ≤ u := by omega
    simp [hwu, h3u]; omega
  · simp only [hwu, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp

private lemma r6AbelSum_mono_sc {nOdd dNum dDen : ℕ} {M1 M2 : ℕ → ℕ}
    (hM : ∀ w, M1 w ≤ M2 w) :
    r6AbelSum nOdd dNum dDen M1 ≤ r6AbelSum nOdd dNum dDen M2 := by
  unfold r6AbelSum
  have hfold : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ) (i1 i2 : ℕ),
      i1 ≤ i2 → (∀ x, f1 x ≤ f2 x) →
      l.foldl (fun acc w => acc + f1 w) i1 ≤ l.foldl (fun acc w => acc + f2 w) i2 := by
    intro l f1 f2; induction l with
    | nil => intro i1 i2 hi _; exact hi
    | cons x xs ih => intro i1 i2 hi hf; exact ih _ _ (Nat.add_le_add hi (hf x)) hf
  let f1 : ℕ → ℕ := fun w => M1 w * abelWeightCoeff nOdd dNum dDen w
  let f2 : ℕ → ℕ := fun w => M2 w * abelWeightCoeff nOdd dNum dDen w
  have he1 : (fun acc w => if w < nOdd then acc + M1 w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
      else acc + M1 w * (dNum + w * dDen)) = fun acc w => acc + f1 w := by
    funext acc w; dsimp only [f1, abelWeightCoeff]; split_ifs <;> ring_nf
  have he2 : (fun acc w => if w < nOdd then acc + M2 w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
      else acc + M2 w * (dNum + w * dDen)) = fun acc w => acc + f2 w := by
    funext acc w; dsimp only [f2, abelWeightCoeff]; split_ifs <;> ring_nf
  dsimp only; rw [he1, he2]
  exact hfold _ f1 f2 0 0 le_rfl fun w => Nat.mul_le_mul_right _ (hM w)

private lemma wt3ConeScan_le (jw w3m sMax w T p : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), wt3ConeScan jw w3m sMax w T p l cur ≤ cur
  | [], _ => le_rfl
  | (q100, cap) :: rest, cur => by
    unfold wt3ConeScan; split_ifs with hle _
    · exact wt3ConeScan_le jw w3m sMax w T p rest cur
    · omega
    · exact wt3ConeScan_le jw w3m sMax w T p rest cur

private lemma wt3ConeCap_le (jw w3 w3m sMax w T p : ℕ) :
    wt3ConeCap jw w3 w3m sMax w T p ≤ w3 := by
  unfold wt3ConeCap
  split_ifs
  · exact le_rfl
  · dsimp only
    cases (coneWt3Table jw).getLast? with
    | none => exact le_rfl
    | some pLo =>
      rcases pLo with ⟨qLo, capLo⟩
      dsimp only
      split_ifs
      · exact wt3ConeScan_le jw w3m sMax w T p _ w3
      · exact le_rfl

private lemma wt5ConeScan_le (jw w5m sMax w T p : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), wt5ConeScan jw w5m sMax w T p l cur ≤ cur
  | [], _ => le_rfl
  | (q100, cap) :: rest, cur => by
    unfold wt5ConeScan; split_ifs with hle _
    · exact wt5ConeScan_le jw w5m sMax w T p rest cur
    · omega
    · exact wt5ConeScan_le jw w5m sMax w T p rest cur

private lemma wt5ConeCap_le (jw w5 w5m sMax w T p : ℕ) :
    wt5ConeCap jw w5 w5m sMax w T p ≤ w5 := by
  unfold wt5ConeCap; split_ifs
  · exact le_rfl
  · exact Nat.zero_le _
  · exact min_le_left _ _
  · exact wt5ConeScan_le jw w5m sMax w T p _ w5
  · exact le_rfl

private def coneAccSum (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  acc.1 + acc.2.1 + acc.2.2.2.1 + acc.2.2.2.2.2

private lemma coneAccSum_merge (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ) :
    coneAccSum (mergeConeAcc a b m) = coneAccSum a + m * coneAccSum b := by
  rcases a with ⟨a1, a3, a3m, a5, a5m, ao⟩
  rcases b with ⟨b1, b3, b3m, b5, b5m, bo⟩
  simp only [mergeConeAcc, coneAccSum]; ring

private lemma countOddSpecConeAux_sum_le_r6 (s : List ℕ) :
    ∀ (L rem w T p suppK sumSC2 : ℕ) (par allUnit : Bool),
      coneAccSum (countOddSpecConeAux s L rem w T p suppK sumSC2 par allUnit) ≤
        r6CountOddAux s L rem w T p par := by
  induction s with
  | nil =>
    intro L rem w T p suppK sumSC2 par allUnit
    unfold countOddSpecConeAux r6CountOddAux
    cases par
    · simp [coneAccSum]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [coneAccSum]
  | cons si rest ih =>
    intro L rem w T p suppK sumSC2 par allUnit
    unfold countOddSpecConeAux r6CountOddAux
    have hloop : ∀ (fuel c : ℕ) (accC : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (accR : ℕ),
        coneAccSum accC ≤ accR →
        coneAccSum (countOddSpecConeLoop si rest L rem w T p suppK sumSC2 par allUnit
          (fun rem' sK' sSC' par' u' => countOddSpecConeAux rest L rem' w T p sK' sSC' par' u')
          fuel c accC) ≤
        r6CountLoop (fun r par' => r6CountOddAux rest L r w T p par') L si rem w T p par fuel c accR := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ hle; exact hle
      | succ fuel ihL =>
        intro c accC accR hle
        unfold countOddSpecConeLoop r6CountLoop
        dsimp only
        split_ifs
        · refine ihL (c + 1) _ _ ?_
          rw [coneAccSum_merge]
          exact Nat.add_le_add hle (Nat.mul_le_mul_left 2 (ih L _ w T p _ _ _ _))
        · exact hle
    exact hloop rem 1 _ _ (ih L rem w T p suppK sumSC2 par allUnit)

private lemma countOddSpecCone_le_r6 (s : List ℕ) (L w T p : ℕ) :
    countOddSpecCone s L w T p ≤ r6CountOddAux s L (1000 * w) w T p false := by
  unfold countOddSpecCone
  dsimp only
  split_ifs with h0
  · exact Nat.zero_le _
  · rcases hres : countOddSpecConeAux s L (1000 * w) w T p 0 0 false true with ⟨c1, w3, w3m, w5, w5m, co⟩
    dsimp only
    have h3 := wt3ConeCap_le s.length w3 w3m (s.getD (s.length - 1) 0) w T p
    have h5 := wt5ConeCap_le s.length w5 w5m (s.getD (s.length - 1) 0) w T p
    have hsum := countOddSpecConeAux_sum_le_r6 s L (1000 * w) w T p 0 0 false true
    rw [hres] at hsum
    dsimp only [coneAccSum] at hsum
    omega

private lemma peelLe_eq (w : ℕ) (sRem : List ℕ) (hs : sRem.Pairwise (· ≤ ·)) (acc : ℕ) :
    (peelLe w sRem acc).1 = acc + (sRem.filter (· ≤ w)).length ∧
    (peelLe w sRem acc).2 = sRem.filter (fun x => !(decide (x ≤ w))) := by
  induction sRem generalizing acc with
  | nil => simp [peelLe]
  | cons x xs ih =>
    have hx_le : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hs).1
    have hxs : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hs).2
    unfold peelLe
    by_cases hxw : x ≤ w
    · simp only [hxw, ↓reduceIte, List.filter_cons, decide_true, List.length_cons, Bool.not_true]
      obtain ⟨h1, h2⟩ := ih hxs (acc + 1)
      exact ⟨by omega, h2⟩
    · simp only [hxw, ↓reduceIte, List.filter_cons, decide_false, Bool.not_false]
      have hfil0 : xs.filter (· ≤ w) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := hx_le y hy; simp; omega
      have hfil1 : xs.filter (fun y => !(decide (y ≤ w))) = xs :=
        List.filter_eq_self.mpr fun y hy => by have := hx_le y hy; simp; omega
      simp [hfil0, hfil1]

private lemma filter_step_le_length (s : List ℕ) {wPrev w : ℕ} (hle : wPrev ≤ w) :
    (s.filter (· ≤ wPrev)).length +
      ((s.filter (fun x => !(decide (x ≤ wPrev)))).filter (· ≤ w)).length =
    (s.filter (· ≤ w)).length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ≤ wPrev
    · have h2 : x ≤ w := le_trans h1 hle
      simp only [h1, h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases h2 : x ≤ w
      · simp only [h1, h2, decide_false, decide_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.filter_cons]
        omega
      · simp only [h1, h2, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        exact ih

private lemma filter_step_gt_eq (s : List ℕ) {wPrev w : ℕ} (hle : wPrev ≤ w) :
    (s.filter (fun x => !(decide (x ≤ wPrev)))).filter (fun x => !(decide (x ≤ w))) =
    s.filter (fun x => !(decide (x ≤ w))) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ≤ wPrev
    · have h2 : x ≤ w := le_trans h1 hle
      simp [h1, h2, ih]
    · by_cases h2 : x ≤ w
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]

private lemma mkOddPrecompUltra_caps_getD (r a w ju : ℕ) (hju : ju ≤ r) :
    (((List.range (r + 1)).map fun j =>
        if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
          (((pascalTable a).getD a []).getD w 0)
          (min (maxWtCodim1Fast (pascalTable a) a w) (((pascalTable a).getD a []).getD w 0)))).getD ju 0) =
      if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) w) := by
  have hlt : ju < r + 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  change (if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneCapFromB01 (a - ju)
    (((pascalTable a).getD a []).getD w 0)
    (min (maxWtCodim1Fast (pascalTable a) a w) (((pascalTable a).getD a []).getD w 0)))) = _
  rw [pascalTable_getD_sc a a w le_rfl, maxWtCodim1Fast_eq_sc a w]; split_ifs <;> rfl

private lemma abelPureKUltra_sound_aux {r a nOdd dNum dDen rhs : ℕ} {s : List ℕ}
    (hs_len : s.length ≤ r) (hs_sort : s.Pairwise (· ≤ ·)) :
    ∀ m k sRem juPrev supAcc abelAcc,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      abelPureKUltra rhs ((mkOddPrecompUltra r a nOdd dNum dDen).drop k) sRem juPrev supAcc abelAcc = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        cumKBound a s w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
  intro m; induction m with
  | zero =>
    intro k sRem juPrev supAcc abelAcc hkm _ _ _ hret
    have hk : (nOdd - 1) / 2 ≤ k := by omega
    rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
    rw [List.drop_eq_nil_of_le (by simpa using hk)]
    simp only [abelPureKUltra, decide_eq_true_eq] at hret
    simpa using hret
  | succ m ih =>
    intro k sRem juPrev supAcc abelAcc hkm hsRem hjuPrev hsup hret
    have hk_lt : k < (nOdd - 1) / 2 := by omega
    have hdropR := list_range_drop_cons_sc hk_lt
    have hdropP : (mkOddPrecompUltra r a nOdd dNum dDen).drop k =
        (2 * k + 3,
          (List.range (r + 1)).map (fun j =>
            if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
              (((pascalTable a).getD a []).getD (2 * k + 3) 0)
              (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3))
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)))),
          abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
          (mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1) := by
      dsimp only [mkOddPrecompUltra]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
    rw [hdropP] at hret; unfold abelPureKUltra at hret
    rw [hdropR, List.map_cons, List.sum_cons]
    have hsRem_sort : sRem.Pairwise (· ≤ ·) := hsRem ▸ hs_sort.filter _
    obtain ⟨hpeel1, hpeel2⟩ := peelLe_eq (2 * k + 3) sRem hsRem_sort 0
    rcases hpeel_eq : peelLe (2 * k + 3) sRem 0 with ⟨cnt, sNext⟩
    rw [hpeel_eq] at hpeel1 hpeel2; dsimp only at hpeel1 hpeel2
    have hju_eq : juPrev + cnt = (s.filter (· ≤ 2 * k + 3)).length := by
      rw [hpeel1, zero_add, hjuPrev, hsRem]
      exact filter_step_le_length s (by omega)
    have hsNext_eq : sNext = s.filter (fun x => !(decide (x ≤ 2 * k + 3))) := by
      rw [hpeel2, hsRem]; exact filter_step_gt_eq s (by omega)
    have hju_le_r : (s.filter (· ≤ 2 * k + 3)).length ≤ r :=
      le_trans (List.length_filter_le _ _) hs_len
    have hk3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    dsimp only at hret
    rw [hpeel_eq] at hret
    dsimp only at hret
    rw [hju_eq, hsNext_eq] at hret
    by_cases hj0 : ((s.filter (· ≤ 2 * k + 3)).length == 0) = true
    · simp only [hj0, ↓reduceIte] at hret
      have hju0 : (s.filter (· ≤ 2 * k + 3)).length = 0 := by simpa using hj0
      have hsup1 : supAcc = supSumPrefixSC a s (k + 1) := by
        rw [hsup]; unfold supSumPrefixSC
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp [hju0]
      have hcum0 : cumKBound a s (2 * k + 3) = 0 := by rw [cumKBound_eq_supSum_sc]; simp [hju0]
      have hstep := ih (k + 1) _ 0 supAcc abelAcc (by omega)
        (by rw [hk3]) (by rw [hk3, hju0]) hsup1 hret
      dsimp only; rw [hcum0, zero_mul, zero_add]; exact hstep
    · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hret
      have hju_nz : (s.filter (· ≤ 2 * k + 3)).length ≠ 0 := by simpa using hj0
      have hcap := mkOddPrecompUltra_caps_getD r a (2 * k + 3) (s.filter (· ≤ 2 * k + 3)).length hju_le_r
      simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hcap
      rw [hcap] at hret
      have hsup1 : supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) =
          supSumPrefixSC a s (k + 1) := by
        rw [hsup]; unfold supSumPrefixSC
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp [hju_nz]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) := by
        rw [cumKBound_eq_supSum_sc, hsup1]; simp [hju_nz]
      by_cases hov : rhs < abelAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
          (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) *
          abelWeightCoeff nOdd dNum dDen (2 * k + 3)
      · simp [hov] at hret
      · simp only [hov, ↓reduceIte] at hret
        have hstep := ih (k + 1) _ _ _ _ (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 hret
        dsimp only; rw [hcum_eq, ← add_assoc]; exact hstep

private lemma abelPureKUltra_sound {r a nOdd dNum dDen rhs : ℕ} {s : List ℕ}
    (hs_len : s.length ≤ r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelPureKUltra rhs (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 = true) :
    r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ rhs := by
  have hf0 : s.filter (· ≤ 1) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by have := hs3 x hx; simp; omega
  have hf1 : s.filter (fun x => !(decide (x ≤ 1))) = s :=
    List.filter_eq_self.mpr fun x hx => by have := hs3 x hx; simp; omega
  have h0 := abelPureKUltra_sound_aux (nOdd := nOdd) hs_len hs_sort ((nOdd - 1) / 2) 0 s 0 0 0
    (by simp) (by simpa using hf1.symm) (by simp [hf0]) (by simp [supSumPrefixSC]) (by simpa using hret)
  simp only [List.drop_zero, zero_add] at h0
  rw [← r6AbelSum_eq_map_sum_sc]
  exact h0

private lemma abelLazyUltra_sound {r a nOdd dNum dDen T p rhs : ℕ} {s : List ℕ} {useCone : Bool}
    (hs_len : s.length = r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelLazyUltra s T p rhs useCone (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 0 0 = true) :
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    r6AbelSum nOdd dNum dDen (fun w =>
      let jw := (s.filter (· ≤ w)).length
      let cu := cumKBound a s w
      if jw == 0 then 0
      else
        let L := Ls.getD jw 0
        if L == 0 then cu
        else min cu (countOddSpecCone (s.take jw) L w T p)) ≤ rhs := by
  let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let Md1 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else min cu (countOddSpecCone (s.take jw) L w T p)
  have hMd1_le_cum : ∀ w, Md1 w ≤ cumKBound a s w := fun w => by
    dsimp only [Md1]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact le_rfl
    · exact min_le_left _ _
  have hgen : ∀ m k sRem juPrev supAcc abelAcc lastJu lastL,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      (lastJu = 0 ∨ lastL = r6EigL lastJu p T) →
      abelLazyUltra s T p rhs useCone ((mkOddPrecompUltra r a nOdd dNum dDen).drop k)
        sRem juPrev supAcc abelAcc lastJu lastL = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        Md1 w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
    intro m; induction m with
    | zero =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm _ _ _ _ hret
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
      rw [List.drop_eq_nil_of_le (by simpa using hk)]
      simp only [abelLazyUltra, decide_eq_true_eq] at hret
      simpa using hret
    | succ m ih =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm hsRem hjuPrev hsup hlast hret
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR := list_range_drop_cons_sc hk_lt
      have hdropP : (mkOddPrecompUltra r a nOdd dNum dDen).drop k =
          (2 * k + 3,
            (List.range (r + 1)).map (fun j =>
              if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)
                (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3))
                  (((pascalTable a).getD a []).getD (2 * k + 3) 0)))),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
            (mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecompUltra]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP] at hret; unfold abelLazyUltra at hret
      rw [hdropR, List.map_cons, List.sum_cons]
      have hsRem_sort : sRem.Pairwise (· ≤ ·) := hsRem ▸ hs_sort.filter _
      obtain ⟨hpeel1, hpeel2⟩ := peelLe_eq (2 * k + 3) sRem hsRem_sort 0
      rcases hpeel_eq : peelLe (2 * k + 3) sRem 0 with ⟨cnt, sNext⟩
      rw [hpeel_eq] at hpeel1 hpeel2; dsimp only at hpeel1 hpeel2
      have hju_eq : juPrev + cnt = (s.filter (· ≤ 2 * k + 3)).length := by
        rw [hpeel1, zero_add, hjuPrev, hsRem]
        exact filter_step_le_length s (by omega)
      have hsNext_eq : sNext = s.filter (fun x => !(decide (x ≤ 2 * k + 3))) := by
        rw [hpeel2, hsRem]; exact filter_step_gt_eq s (by omega)
      have hju_le_r : (s.filter (· ≤ 2 * k + 3)).length ≤ r :=
        le_trans (List.length_filter_le _ _) (le_of_eq hs_len)
      have hk3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      dsimp only at hret
      rw [hpeel_eq] at hret
      dsimp only at hret
      rw [hju_eq, hsNext_eq] at hret
      by_cases hj0 : ((s.filter (· ≤ 2 * k + 3)).length == 0) = true
      · simp only [hj0, ↓reduceIte] at hret
        have hju0 : (s.filter (· ≤ 2 * k + 3)).length = 0 := by simpa using hj0
        have hsup1 : supAcc = supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju0]
        have hMd0 : Md1 (2 * k + 3) = 0 := by dsimp only [Md1]; simp [hju0]
        have hstep := ih (k + 1) _ 0 supAcc abelAcc lastJu lastL (by omega)
          (by rw [hk3]) (by rw [hk3, hju0]) hsup1 hlast hret
        dsimp only; rw [hMd0, zero_mul, zero_add]; exact hstep
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hret
        have hju_nz : (s.filter (· ≤ 2 * k + 3)).length ≠ 0 := by simpa using hj0
        have hcap := mkOddPrecompUltra_caps_getD r a (2 * k + 3) (s.filter (· ≤ 2 * k + 3)).length hju_le_r
        simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hcap
        rw [hcap] at hret
        have hsup1 : supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) =
            supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju_nz]
        have hcum_eq : cumKBound a s (2 * k + 3) =
            min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) := by
          rw [cumKBound_eq_supSum_sc, hsup1]; simp [hju_nz]
        set cu := min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
          (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
        by_cases hearly : abelPureKUltra rhs ((mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1))
            (s.filter (fun x => !(decide (x ≤ 2 * k + 3)))) (s.filter (· ≤ 2 * k + 3)).length
            (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
            (abelAcc + cu * abelWeightCoeff nOdd dNum dDen (2 * k + 3)) = true
        · have hpk := abelPureKUltra_sound_aux (le_of_eq hs_len) hs_sort m (k + 1) _ _ _ _
            (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 hearly
          have htail_le : (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              Md1 (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum ≤
            (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              cumKBound a s (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum := by
            clear hpk hearly hret hlast ih
            induction ((List.range ((nOdd - 1) / 2)).drop (k + 1)) with
            | nil => simp
            | cons x xs ihxs =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ (hMd1_le_cum _)) ihxs
          have hhd_le : Md1 (2 * k + 3) ≤ cu := by rw [← hcum_eq]; exact hMd1_le_cum _
          have hmul_le := Nat.mul_le_mul_right (abelWeightCoeff nOdd dNum dDen (2 * k + 3)) hhd_le
          dsimp only at hpk ⊢; omega
        · simp only [hearly, Bool.false_eq_true, ↓reduceIte] at hret
          set ju := (s.filter (· ≤ 2 * k + 3)).length
          have hL_eq : (if ju == lastJu then lastL else r6EigL ju p T) = r6EigL ju p T := by
            by_cases hje : (ju == lastJu) = true
            · have heq : ju = lastJu := by simpa using hje
              simp only [hje, ↓reduceIte]
              rcases hlast with h0 | hL
              · omega
              · rw [hL, heq]
            · simp [hje]
          have hLs_get : Ls.getD ju 0 = r6EigL ju p T := by
            dsimp only [Ls]
            have hlt : ju < r + 1 := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
            change (if (ju == 0) = true then 0 else r6EigL ju p T) = r6EigL ju p T
            have hne : (ju == 0) = false := beq_false_of_ne hju_nz
            simp [hne]
          rw [hL_eq] at hret
          set L := r6EigL ju p T
          set mw := if L == 0 then cu
            else if !useCone then min cu (r6CountOddAux (s.take ju) L (1000 * (2 * k + 3)) (2 * k + 3) T p false)
            else min cu (countOddSpecCone (s.take ju) L (2 * k + 3) T p)
          have hMd_le_mw : Md1 (2 * k + 3) ≤ mw := by
            dsimp only [Md1, mw]
            have hju_beq_f : ((s.filter (· ≤ 2 * k + 3)).length == 0) = false := beq_false_of_ne hju_nz
            simp only [hju_beq_f, Bool.false_eq_true, ↓reduceIte]
            change (if (Ls.getD ju 0 == 0) = true then cumKBound a s (2 * k + 3)
              else min (cumKBound a s (2 * k + 3)) (countOddSpecCone (s.take ju) (Ls.getD ju 0) (2 * k + 3) T p)) ≤ _
            rw [hLs_get, hcum_eq]
            by_cases hL0 : (L == 0) = true
            · simp [hL0]
            · simp only [hL0, Bool.false_eq_true, ↓reduceIte]
              cases useCone
              · simp only [Bool.not_false, ↓reduceIte]
                exact min_le_min le_rfl (countOddSpecCone_le_r6 (s.take ju) L (2 * k + 3) T p)
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
          change (if rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3) then false else _) = true at hret
          by_cases hov : rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3)
          · simp [hov] at hret
          · simp only [hov, ↓reduceIte] at hret
            have hstep := ih (k + 1) _ _ _ _ ju L (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 (Or.inr rfl) hret
            have hmul_le := Nat.mul_le_mul_right (abelWeightCoeff nOdd dNum dDen (2 * k + 3)) hMd_le_mw
            dsimp only at hstep ⊢; omega
  have hf0 : s.filter (· ≤ 1) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by have := hs3 x hx; simp; omega
  have hf1 : s.filter (fun x => !(decide (x ≤ 1))) = s :=
    List.filter_eq_self.mpr fun x hx => by have := hs3 x hx; simp; omega
  have h0 := hgen ((nOdd - 1) / 2) 0 s 0 0 0 0 0 (by simp)
    (by simpa using hf1.symm) (by simp [hf0]) (by simp [supSumPrefixSC]) (Or.inl rfl) (by simpa using hret)
  simp only [List.drop_zero, zero_add] at h0
  dsimp only
  rw [← r6AbelSum_eq_map_sum_sc]
  exact h0

private lemma dfsGoUltra_spec (step : ℕ → Bool) (rem a T sumSf prodSf : ℕ) :
    ∀ k maxW,
      dfsGoUltra step rem a T sumSf prodSf k maxW = true →
      ∀ i < k,
        (prodSf * (maxW - 2 * i) ^ (rem + 1) ≤ T ∨ sumSf + (rem + 1) * (maxW - 2 * i) < a) ∨
        step (maxW - 2 * i) = true := by
  intro k; induction k with
  | zero => intro _ _ i hi; omega
  | succ k ih =>
    intro maxW hgo i hi
    unfold dfsGoUltra at hgo
    by_cases hbr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
    · left
      have hw_le : maxW - 2 * i ≤ maxW := Nat.sub_le _ _
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbr
      rcases hbr with h1 | h2
      · left; exact le_trans (Nat.mul_le_mul_left prodSf (Nat.pow_le_pow_left hw_le _)) h1
      · right; exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw_le) sumSf) h2
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hgo
      by_cases hst : step maxW = true
      · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
        cases i with
        | zero => right; simpa using hst
        | succ i' =>
          have hsub : maxW - 2 * (i' + 1) = (maxW - 2) - 2 * i' := by omega
          rw [hsub]
          exact ih (maxW - 2) hgo i' (by omega)
      · have hstf : step maxW = false := Bool.eq_false_iff.mpr hst
        simp [hstf] at hgo

/-! ### Generalized `SpecConeV5` profile enumeration (`SpecConeV3` leaf `||` extra certifier `g`) -/

/-- Spec-level `SpecConeV5` profile enumerator: identical to `checkProfileSCConeV3Aux` except that
each profile leaf may alternatively be discharged by the extra certifier `g`. -/
def profAuxV5 (r a T dNum dDen nOdd : ℕ) (certs : ProfileV3CertsExt) (g : List ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCConeV3 a T dNum dDen certs acc || g acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else
      let ws := (List.range ((maxW - 1) / 2)).map (fun i => maxW - 2 * i)
      ws.all fun w =>
        profAuxV5 r a T dNum dDen nOdd certs g rem w (sumSf + w) (prodSf * w) (w :: acc)

/-- Spec-level `SpecConeV5` cell verifier. -/
def checkProfileSCConeV5 (r a T dNum dDen : ℕ) (certs : ProfileV3CertsExt) (g : List ℕ → Bool) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  profAuxV5 r a T dNum dDen nOdd certs g r nOdd 0 1 []

/-- Kernel-fast `SpecConeV5` profile enumerator (mirrors `checkProfileSCConeV3AuxUltra`). -/
def profAuxV5Ultra (r a T dNum dDen rhs : ℕ)
    (pre : List (ℕ × List ℕ × ℕ)) (certs : ProfileV3CertsExt) (g : List ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCConeV3Ultra a T dNum dDen rhs prodSf pre certs acc || g acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else if decide (rem + 1 ≤ 2) && abelPureKUltra rhs pre (List.replicate (rem + 1) 3 ++ acc) 0 0 0 then true
    else
      dfsGoUltra
        (fun w => profAuxV5Ultra r a T dNum dDen rhs pre certs g rem w (sumSf + w) (prodSf * w) (w :: acc))
        rem a T sumSf prodSf ((maxW - 1) / 2) maxW

/-- Kernel-fast `SpecConeV5` cell verifier. -/
def checkProfileSCConeV5Ultra (r a T dNum dDen : ℕ) (certs : ProfileV3CertsExt) (g : List ℕ → Bool) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let rhs := dNum * 2 ^ nOdd
  let pre := mkOddPrecompUltra r a nOdd dNum dDen
  profAuxV5Ultra r a T dNum dDen rhs pre certs g r nOdd 0 1 []

/-- Sharp per-weight `K`-cardinality cap combining `cumKBound` and V1 `countOddSpecCone`,
optionally skipping `countOddSpecCone` when `jw == kSkip` (where exact `kSkip × kSkip` Gram
enumeration is strictly sharper and avoids redundant spectral-cone work). -/
def specConeKBoundSkip (kSkip a T : ℕ) (s : List ℕ) (w : ℕ) : ℕ :=
  let p := s.foldl (· * ·) 1
  let jw := (s.filter (· ≤ w)).length
  let cu := cumKBound a s w
  if jw == 0 then 0
  else if jw == kSkip then cu
  else
    let L := r6EigL jw p T
    if L == 0 then cu else min cu (countOddSpecCone (s.take jw) L w T p)

/-- **Profile refutation contract** for an extra certifier: no greedy odd-ternary basis with
weight profile `s`, integral (index-`1`) coordinates for every odd relation, and Gram determinant
`> T` can coexist with the Riesz surplus inequality at any `δ ≥ dNum / dDen`. -/
def ProfileRefuted (a T dNum dDen : ℕ) (s : List ℕ) : Prop :=
  ∀ {r : ℕ} {v : Fin a → ℕ} {δ : ℝ} {h : Fin r → Fin a → ℤ},
    (dNum : ℝ) / (dDen : ℝ) ≤ δ → δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ) →
    (∀ i, 0 < v i) → Function.Injective v →
    δ < (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) →
    (∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))) →
    LinearIndependent ℚ (fun k => vecQ (h k)) →
    (∀ k₁ k₂ : Fin r, k₁ ≤ k₂ → l1Weight (h k₁) ≤ l1Weight (h k₂)) →
    (∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k))) →
    (∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x) →
    List.ofFn (fun k => l1Weight (h k)) = s →
    (∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      ∃ c : Fin r → ℤ, x = ∑ k : Fin r, c k • h k ∧ (∀ k : Fin r, l1Weight x < l1Weight (h k) → c k = 0)) →
    (T : ℝ) < (gramMat (fun k => vecR (h k))).det →
    (∀ (kSkip : ℕ) (K : Finset (Fin a → ℤ)) (w : ℕ), 3 ≤ w →
      K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      (∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y) →
      (K.filter fun x => l1Weight x ≤ w).card ≤ specConeKBoundSkip kSkip a T s w) →
    False

private lemma profAuxV5_true_of_pureK_le (r a T dNum dDen nOdd : ℕ)
    (certs : ProfileV3CertsExt) (g : List ℕ → Bool) (hnOdd : nOdd = if a % 2 == 1 then a else a - 1) :
    ∀ rem maxW sumSf prodSf acc,
      r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate rem 3 ++ acc)) ≤ dNum * 2 ^ nOdd →
      profAuxV5 r a T dNum dDen nOdd certs g rem maxW sumSf prodSf acc = true := by
  intro rem; induction rem with
  | zero =>
    intro maxW sumSf prodSf acc hle
    unfold profAuxV5
    by_cases h1 : (sumSf < a || prodSf ≤ T) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        unfold checkSeqProfileSCConeV3
        have hsc : checkSeqProfileSCCone a T dNum dDen acc = true := by
          unfold checkSeqProfileSCCone
          by_cases hp : acc.foldl (· * ·) 1 ≤ T
          · simp [hp]
          · simp only [hp, ↓reduceIte, ← hnOdd]; simp at hle; simp [hle]
        simp [hsc]
  | succ rem ih =>
    intro maxW sumSf prodSf acc hle
    unfold profAuxV5
    by_cases h1 : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
      have hw3 : 3 ≤ maxW - 2 * i := by omega
      have hmono : r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate rem 3 ++ ((maxW - 2 * i) :: acc))) ≤
          r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate (rem + 1) 3 ++ acc)) :=
        r6AbelSum_mono_sc fun u => cumKBound_mono_filter_sc a (fun v => filter_append_replicate_three_sc (rem := rem) (maxW - 2 * i) hw3 acc v) u
      exact ih (maxW - 2 * i) (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc)
        (le_trans hmono hle)

private lemma profAuxV5_true_of_pruned {r a T dNum dDen nOdd rem w sumSf prodSf : ℕ}
    {certs : ProfileV3CertsExt} {g : List ℕ → Bool} {acc : List ℕ}
    (h : prodSf * w * w ^ rem ≤ T ∨ sumSf + w + rem * w < a) :
    profAuxV5 r a T dNum dDen nOdd certs g rem w (sumSf + w) (prodSf * w) (w :: acc) = true := by
  cases rem with
  | zero =>
    unfold profAuxV5
    rcases h with h1 | h2
    · have : prodSf * w ≤ T := by simpa using h1
      simp [this]
    · have : sumSf + w < a := by simpa using h2
      simp [this]
  | succ rem' =>
    unfold profAuxV5
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma abelLazyV2Ultra_sound {r a nOdd dNum dDen T p rhs : ℕ} {s : List ℕ}
    {wCerts : List (ℕ × ℕ × V3Cert)}
    (hs_len : s.length = r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelLazyV2Ultra s T p rhs wCerts (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 0 0 = true) :
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    r6AbelSum nOdd dNum dDen (fun w =>
      let jw := (s.filter (· ≤ w)).length
      let cu := cumKBound a s w
      if jw == 0 then 0
      else
        let L := Ls.getD jw 0
        if L == 0 then cu
        else
          match lookupV3Cap wCerts w with
          | some cap => min cu cap
          | none => min cu (countOddSpecCone (s.take jw) L w T p)) ≤ rhs := by
  let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let MdV2 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else
        match lookupV3Cap wCerts w with
        | some cap => min cu cap
        | none => min cu (countOddSpecCone (s.take jw) L w T p)
  have hMd_le_cum : ∀ w, MdV2 w ≤ cumKBound a s w := fun w => by
    dsimp only [MdV2]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact le_rfl
    · cases lookupV3Cap wCerts w <;> exact min_le_left _ _
  have hgen : ∀ m k sRem juPrev supAcc abelAcc lastJu lastL,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      (lastJu = 0 ∨ lastL = r6EigL lastJu p T) →
      abelLazyV2Ultra s T p rhs wCerts ((mkOddPrecompUltra r a nOdd dNum dDen).drop k)
        sRem juPrev supAcc abelAcc lastJu lastL = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        MdV2 w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
    intro m; induction m with
    | zero =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm _ _ _ _ hret
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
      rw [List.drop_eq_nil_of_le (by simpa using hk)]
      simp only [abelLazyV2Ultra, decide_eq_true_eq] at hret
      simpa using hret
    | succ m ih =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm hsRem hjuPrev hsup hlast hret
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR := list_range_drop_cons_sc hk_lt
      have hdropP : (mkOddPrecompUltra r a nOdd dNum dDen).drop k =
          (2 * k + 3,
            (List.range (r + 1)).map (fun j =>
              if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)
                (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3))
                  (((pascalTable a).getD a []).getD (2 * k + 3) 0)))),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
            (mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecompUltra]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP] at hret; unfold abelLazyV2Ultra at hret
      rw [hdropR, List.map_cons, List.sum_cons]
      have hsRem_sort : sRem.Pairwise (· ≤ ·) := hsRem ▸ hs_sort.filter _
      obtain ⟨hpeel1, hpeel2⟩ := peelLe_eq (2 * k + 3) sRem hsRem_sort 0
      rcases hpeel_eq : peelLe (2 * k + 3) sRem 0 with ⟨cnt, sNext⟩
      rw [hpeel_eq] at hpeel1 hpeel2; dsimp only at hpeel1 hpeel2
      have hju_eq : juPrev + cnt = (s.filter (· ≤ 2 * k + 3)).length := by
        rw [hpeel1, zero_add, hjuPrev, hsRem]
        exact filter_step_le_length s (by omega)
      have hsNext_eq : sNext = s.filter (fun x => !(decide (x ≤ 2 * k + 3))) := by
        rw [hpeel2, hsRem]; exact filter_step_gt_eq s (by omega)
      have hju_le_r : (s.filter (· ≤ 2 * k + 3)).length ≤ r :=
        le_trans (List.length_filter_le _ _) (le_of_eq hs_len)
      have hk3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      dsimp only at hret
      rw [hpeel_eq] at hret
      dsimp only at hret
      rw [hju_eq, hsNext_eq] at hret
      by_cases hj0 : ((s.filter (· ≤ 2 * k + 3)).length == 0) = true
      · simp only [hj0, ↓reduceIte] at hret
        have hju0 : (s.filter (· ≤ 2 * k + 3)).length = 0 := by simpa using hj0
        have hsup1 : supAcc = supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju0]
        have hMd0 : MdV2 (2 * k + 3) = 0 := by dsimp only [MdV2]; simp [hju0]
        have hstep := ih (k + 1) _ 0 supAcc abelAcc lastJu lastL (by omega)
          (by rw [hk3]) (by rw [hk3, hju0]) hsup1 hlast hret
        dsimp only; rw [hMd0, zero_mul, zero_add]; exact hstep
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hret
        have hju_nz : (s.filter (· ≤ 2 * k + 3)).length ≠ 0 := by simpa using hj0
        have hcap := mkOddPrecompUltra_caps_getD r a (2 * k + 3) (s.filter (· ≤ 2 * k + 3)).length hju_le_r
        simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hcap
        rw [hcap] at hret
        have hsup1 : supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) =
            supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju_nz]
        have hcum_eq : cumKBound a s (2 * k + 3) =
            min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) := by
          rw [cumKBound_eq_supSum_sc, hsup1]; simp [hju_nz]
        set cu := min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
          (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
        by_cases hearly : abelPureKUltra rhs ((mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1))
            (s.filter (fun x => !(decide (x ≤ 2 * k + 3)))) (s.filter (· ≤ 2 * k + 3)).length
            (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
            (abelAcc + cu * abelWeightCoeff nOdd dNum dDen (2 * k + 3)) = true
        · have hpk := abelPureKUltra_sound_aux (le_of_eq hs_len) hs_sort m (k + 1) _ _ _ _
            (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 hearly
          have htail_le : (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              MdV2 (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum ≤
            (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              cumKBound a s (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum := by
            clear hpk hearly hret hlast ih
            induction ((List.range ((nOdd - 1) / 2)).drop (k + 1)) with
            | nil => simp
            | cons x xs ihxs =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ (hMd_le_cum _)) ihxs
          have hhd_le : MdV2 (2 * k + 3) ≤ cu := by rw [← hcum_eq]; exact hMd_le_cum _
          have hmul_le := Nat.mul_le_mul_right (abelWeightCoeff nOdd dNum dDen (2 * k + 3)) hhd_le
          dsimp only at hpk ⊢; omega
        · simp only [hearly, Bool.false_eq_true, ↓reduceIte] at hret
          set ju := (s.filter (· ≤ 2 * k + 3)).length
          have hL_eq : (if ju == lastJu then lastL else r6EigL ju p T) = r6EigL ju p T := by
            by_cases hje : (ju == lastJu) = true
            · have heq : ju = lastJu := by simpa using hje
              simp only [hje, ↓reduceIte]
              rcases hlast with h0 | hL
              · omega
              · rw [hL, heq]
            · simp [hje]
          have hLs_get : Ls.getD ju 0 = r6EigL ju p T := by
            dsimp only [Ls]
            have hlt : ju < r + 1 := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
            change (if (ju == 0) = true then 0 else r6EigL ju p T) = r6EigL ju p T
            have hne : (ju == 0) = false := beq_false_of_ne hju_nz
            simp [hne]
          rw [hL_eq] at hret
          set L := r6EigL ju p T
          set mw := if L == 0 then cu
            else
              match lookupV3Cap wCerts (2 * k + 3) with
              | some cap => min cu cap
              | none => min cu (countOddSpecCone (s.take ju) L (2 * k + 3) T p)
          have hMd_eq_mw : MdV2 (2 * k + 3) = mw := by
            dsimp only [MdV2, mw]
            have hju_beq_f : ((s.filter (· ≤ 2 * k + 3)).length == 0) = false := beq_false_of_ne hju_nz
            simp only [hju_beq_f, Bool.false_eq_true, ↓reduceIte]
            change (if (Ls.getD ju 0 == 0) = true then cumKBound a s (2 * k + 3)
              else match lookupV3Cap wCerts (2 * k + 3) with
                | some cap => min (cumKBound a s (2 * k + 3)) cap
                | none => min (cumKBound a s (2 * k + 3)) (countOddSpecCone (s.take ju) (Ls.getD ju 0) (2 * k + 3) T p)) = _
            rw [hLs_get, hcum_eq]
          change (if rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3) then false else _) = true at hret
          by_cases hov : rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3)
          · simp [hov] at hret
          · simp only [hov, ↓reduceIte] at hret
            have hstep := ih (k + 1) _ _ _ _ ju L (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 (Or.inr rfl) hret
            dsimp only at hstep ⊢
            change abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3) + _ ≤ rhs at hstep
            rw [hMd_eq_mw]; omega
  have hf0 : s.filter (· ≤ 1) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by have := hs3 x hx; simp; omega
  have hf1 : s.filter (fun x => !(decide (x ≤ 1))) = s :=
    List.filter_eq_self.mpr fun x hx => by have := hs3 x hx; simp; omega
  have h0 := hgen ((nOdd - 1) / 2) 0 s 0 0 0 0 0 (by simp)
    (by simpa using hf1.symm) (by simp [hf0]) (by simp [supSumPrefixSC]) (Or.inl rfl) (by simpa using hret)
  simp only [List.drop_zero, zero_add] at h0
  dsimp only
  rw [← r6AbelSum_eq_map_sum_sc]
  exact h0

private lemma checkSeqProfileSCCone_of_ultra {r a T dNum dDen nOdd prodSf : ℕ} {acc : List ℕ}
    (hnOdd : nOdd = if a % 2 == 1 then a else a - 1)
    (hacc_len : acc.length = r) (hprod : prodSf = acc.prod)
    (hsort : acc.Pairwise (· ≤ ·)) (h3 : ∀ x ∈ acc, 3 ≤ x)
    (hu : checkSeqProfileSCConeUltra a T dNum dDen (dNum * 2 ^ nOdd) prodSf (mkOddPrecompUltra r a nOdd dNum dDen) acc = true) :
    checkSeqProfileSCCone a T dNum dDen acc = true := by
  unfold checkSeqProfileSCConeUltra at hu; unfold checkSeqProfileSCCone
  have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod_sc, hprod]
  dsimp only at hu ⊢; rw [hfp, ← hnOdd]
  by_cases h1 : prodSf ≤ T
  · simp [h1]
  · simp only [h1, ↓reduceIte] at hu ⊢
    by_cases hpk : abelPureKUltra (dNum * 2 ^ nOdd) (mkOddPrecompUltra r a nOdd dNum dDen) acc 0 0 0 = true
    · have hpk' := abelPureKUltra_sound (le_of_eq hacc_len) hsort h3 hpk
      simp [hpk']
    · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hu
      by_cases h2 : r6AbelSum nOdd dNum dDen (cumKBound a acc) ≤ dNum * 2 ^ nOdd
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3' : 4 * T < prodSf
        · simpa [h3'] using hu
        · simp only [h3', ↓reduceIte] at hu ⊢
          by_cases hl0 : abelLazyUltra acc T prodSf (dNum * 2 ^ nOdd) false
              (mkOddPrecompUltra r a nOdd dNum dDen) acc 0 0 0 0 0 = true
          · have hl0' := abelLazyUltra_sound hacc_len hsort h3 hl0
            rw [hacc_len, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl hl0'
          · simp only [hl0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hu
            rw [hacc_len, Bool.or_eq_true, decide_eq_true_eq]
            rcases hu with hl1 | hrr
            · exact Or.inl (abelLazyUltra_sound hacc_len hsort h3 hl1)
            · exact Or.inr hrr

theorem checkProfileSCConeV5_of_ultra {r a T dNum dDen : ℕ} {certs : ProfileV3CertsExt} {g : List ℕ → Bool}
    (h : checkProfileSCConeV5Ultra r a T dNum dDen certs g = true) :
    checkProfileSCConeV5 r a T dNum dDen certs g = true := by
  unfold checkProfileSCConeV5Ultra at h; unfold checkProfileSCConeV5
  set nOdd := if a % 2 == 1 then a else a - 1
  have haux : ∀ rem maxW sumSf prodSf acc,
      rem + acc.length = r →
      prodSf = acc.prod →
      acc.Pairwise (· ≤ ·) →
      (∀ x ∈ acc, maxW ≤ x) →
      (∀ x ∈ acc, 3 ≤ x) →
      profAuxV5Ultra r a T dNum dDen (dNum * 2 ^ nOdd)
        (mkOddPrecompUltra r a nOdd dNum dDen) certs g rem maxW sumSf prodSf acc = true →
      profAuxV5 r a T dNum dDen nOdd certs g rem maxW sumSf prodSf acc = true := by
    intro rem; induction rem with
    | zero =>
      intro maxW sumSf prodSf acc hlen hprod hsort _ h3 hu
      unfold profAuxV5Ultra at hu; unfold profAuxV5
      by_cases hskip : (sumSf < a || prodSf ≤ T) = true
      · simp [hskip]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
        · simp only [hodd, ↓reduceIte]
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hu ⊢
          rw [Bool.or_eq_true] at hu ⊢
          rcases hu with hu | hgs
          swap
          · exact Or.inr hgs
          left
          unfold checkSeqProfileSCConeV3Ultra at hu; unfold checkSeqProfileSCConeV3
          have hacc_len : acc.length = r := by omega
          by_cases hsc : checkSeqProfileSCConeUltra a T dNum dDen (dNum * 2 ^ nOdd) prodSf
              (mkOddPrecompUltra r a nOdd dNum dDen) acc = true
          · have hsc' := checkSeqProfileSCCone_of_ultra rfl hacc_len hprod hsort h3 hsc
            simp [hsc']
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hu
            by_cases hsc2 : checkSeqProfileSCCone a T dNum dDen acc = true
            · simp [hsc2]
            · simp only [hsc2, Bool.false_eq_true, ↓reduceIte]
              have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod_sc, hprod]
              rw [hfp]
              have hnot_pT : ¬ prodSf ≤ T := by
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip; omega
              by_cases h4T : 4 * T < prodSf
              · simp [h4T] at hu
              · have hcondF : (decide (prodSf ≤ T) || decide (4 * T < prodSf)) = false := by
                  simp [hnot_pT, h4T]
                simp only [h4T, ↓reduceIte] at hu
                simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
                cases hlu : lookupV3CertsExt certs acc with
                | none => rw [hlu] at hu; simp at hu
                | some pc =>
                  rw [hlu] at hu
                  cases pc with
                  | branchA wCerts =>
                    simp only [Bool.and_eq_true] at hu
                    obtain ⟨hwc, hab⟩ := hu
                    simp only [hwc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                    have hab' := abelLazyV2Ultra_sound hacc_len hsort h3 hab
                    simp only [nOdd, hacc_len] at hab' ⊢; exact hab'
                  | branchB333 wCerts =>
                    exact hu
    | succ rem ih =>
      intro maxW sumSf prodSf acc hlen hprod hsort hmax h3 hu
      unfold profAuxV5Ultra at hu; unfold profAuxV5
      by_cases hpr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
      · simp [hpr]
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        by_cases hpk : (decide (rem + 1 ≤ 2) &&
            abelPureKUltra (dNum * 2 ^ nOdd) (mkOddPrecompUltra r a nOdd dNum dDen)
              (List.replicate (rem + 1) 3 ++ acc) 0 0 0) = true
        · rw [Bool.and_eq_true, decide_eq_true_eq] at hpk
          have hrep_len : (List.replicate (rem + 1) 3 ++ acc).length ≤ r := by simp; omega
          have hrep_sort : (List.replicate (rem + 1) 3 ++ acc).Pairwise (· ≤ ·) := by
            rw [List.pairwise_append]
            refine ⟨by simp [List.pairwise_replicate], hsort, fun x hx y hy => ?_⟩
            have hx3 : x = 3 := (List.mem_replicate.mp hx).2
            rw [hx3]; exact h3 y hy
          have hrep_3 : ∀ x ∈ List.replicate (rem + 1) 3 ++ acc, 3 ≤ x := fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · rw [(List.mem_replicate.mp h1).2]
            · exact h3 x h2
          have hpk' := abelPureKUltra_sound hrep_len hrep_sort hrep_3 hpk.2
          have hres := profAuxV5_true_of_pureK_le r a T dNum dDen nOdd certs g rfl (rem + 1) maxW sumSf prodSf acc hpk'
          unfold profAuxV5 at hres
          simpa only [hpr, Bool.false_eq_true, ↓reduceIte] using hres
        · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hu
          rw [List.all_eq_true]
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
          have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
          rcases dfsGoUltra_spec _ rem a T sumSf prodSf ((maxW - 1) / 2) maxW hu i hi_lt with hpr_i | hstep_i
          · refine profAuxV5_true_of_pruned (w := maxW - 2 * i) ?_
            rcases hpr_i with h1 | h2
            · left; rwa [pow_succ', ← mul_assoc] at h1
            · right; rw [add_mul, one_mul, ← add_assoc] at h2; omega
          · set w0 := maxW - 2 * i
            have hw3 : 3 ≤ w0 := by omega
            have hw_le_max : w0 ≤ maxW := Nat.sub_le _ _
            refine ih w0 (sumSf + w0) (prodSf * w0) (w0 :: acc) (by simp; omega)
              (by rw [List.prod_cons, hprod, mul_comm])
              (List.pairwise_cons.mpr ⟨fun y hy => le_trans hw_le_max (hmax y hy), hsort⟩)
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact le_rfl; exact le_trans hw_le_max (hmax y hy'))
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hw3; exact h3 y hy')
              hstep_i
  exact haux r nOdd 0 1 [] (by simp) (by simp) List.Pairwise.nil (fun _ hx => by simp at hx) (fun _ hx => by simp at hx) h

private lemma profAuxV5_spec (r a T dNum dDen nOdd : ℕ) (certs : ProfileV3CertsExt) (g : List ℕ → Bool) :
    ∀ rem maxW sumSf prodSf acc,
      Odd maxW →
      profAuxV5 r a T dNum dDen nOdd certs g rem maxW sumSf prodSf acc = true →
      ∀ pref : List ℕ,
        pref.length = rem →
        (∀ w ∈ pref, Odd w ∧ 3 ≤ w ∧ w ≤ maxW) →
        pref.Pairwise (· ≤ ·) →
        (pref ++ acc).length = r →
        sumSf = acc.sum →
        prodSf = acc.prod →
        a ≤ (pref ++ acc).sum →
        T < (pref ++ acc).prod →
        ¬ (a % 2 == 1 && 2 ≤ r && (pref ++ acc).getD (r - 2) 0 == a) →
        (checkSeqProfileSCConeV3 a T dNum dDen certs (pref ++ acc) || g (pref ++ acc)) = true := by
  intro rem; induction rem with
  | zero =>
    intro maxW sumSf prodSf acc _ hchk pref hlen _ _ _ hsum hprod ha_sum hT_prod hnot2
    have hp_nil : pref = [] := List.eq_nil_of_length_eq_zero hlen
    subst hp_nil; simp only [List.nil_append] at ha_sum hT_prod hnot2 ⊢
    unfold profAuxV5 at hchk
    have h1 : (sumSf < a || prodSf ≤ T) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have h2 : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = false := Bool.eq_false_iff.mpr hnot2
    rw [h2] at hchk; simpa using hchk
  | succ rem ih =>
    intro maxW sumSf prodSf acc hmax_odd hchk pref hlen hmem hpw htot hsum hprod ha_sum hT_prod hnot2
    unfold profAuxV5 at hchk
    have hpref_sum : pref.sum ≤ (rem + 1) * maxW := by
      have := list_sum_le_mul_sc pref maxW (fun w hw => (hmem w hw).2.2); rw [hlen] at this; exact this
    have hpref_prod : pref.prod ≤ maxW ^ (rem + 1) := by
      have := list_prod_le_pow_sc pref maxW (fun w hw => (hmem w hw).2.2); rw [hlen] at this; exact this
    have hnot_pr : ¬ (prodSf * maxW ^ (rem + 1) ≤ T ∨ sumSf + (rem + 1) * maxW < a) := by
      rw [List.sum_append] at ha_sum
      rw [List.prod_append] at hT_prod
      rintro (hp | hs)
      · have : (pref ++ acc).prod ≤ prodSf * maxW ^ (rem + 1) := by
          rw [List.prod_append, hprod, mul_comm]; exact Nat.mul_le_mul_left _ hpref_prod
        rw [List.prod_append] at this; omega
      · omega
    have h1 : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨fun h => hnot_pr (Or.inl h), fun h => hnot_pr (Or.inr h)⟩
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
    have hne : pref ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rcases List.eq_nil_or_concat pref with rfl | ⟨p', w, rfl⟩
    · exact absurd rfl hne
    rw [List.concat_eq_append] at hlen hmem hpw htot ha_sum hT_prod hnot2 ⊢
    have hw_mem : w ∈ p' ++ [w] := by simp
    obtain ⟨hw_odd, hw3, hw_le⟩ := hmem w hw_mem
    have hw_in_ws : w ∈ (List.range ((maxW - 1) / 2)).map (fun i => maxW - 2 * i) := by
      obtain ⟨k1, hk1⟩ := hmax_odd; obtain ⟨k2, hk2⟩ := hw_odd
      refine List.mem_map.mpr ⟨k1 - k2, List.mem_range.mpr (by omega), by omega⟩
    have hchk_w := hchk w hw_in_ws
    have hp'_pw : p'.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw).1
    have hp'_le_w : ∀ x ∈ p', x ≤ w := fun x hx => (List.pairwise_append.mp hpw).2.2 x hx w (by simp)
    have hres := ih w (sumSf + w) (prodSf * w) (w :: acc) hw_odd hchk_w p'
      (by simp at hlen; omega)
      (fun x hx => ⟨(hmem x (by simp [hx])).1, (hmem x (by simp [hx])).2.1, hp'_le_w x hx⟩)
      hp'_pw (by simpa [List.append_assoc] using htot)
      (by simp [hsum, add_comm]) (by simp [hprod, mul_comm])
      (by simpa [List.append_assoc] using ha_sum) (by simpa [List.append_assoc] using hT_prod)
      (by simpa [List.append_assoc] using hnot2)
    simpa [List.append_assoc] using hres

private lemma lookupV3Cap_mem {wCerts : List (ℕ × ℕ × V3Cert)} {w cap : ℕ}
    (h : lookupV3Cap wCerts w = some cap) :
    ∃ cert : V3Cert, (w, cap, cert) ∈ wCerts := by
  induction wCerts with
  | nil => simp [lookupV3Cap] at h
  | cons entry rest ih =>
    rcases entry with ⟨w0, cap0, cert0⟩
    unfold lookupV3Cap at h
    by_cases heq : (w0 == w) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hw : w0 = w := beq_iff_eq.mp heq
      subst hw; subst h; exact ⟨cert0, List.mem_cons_self⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨cert, hmem⟩ := ih h
      exact ⟨cert, List.mem_cons_of_mem _ hmem⟩

private lemma normGram_posDef_det_quad {jw a : ℕ}
    (hjf : Fin jw → Fin a → ℤ) (s' : Fin jw → ℕ)
    (hs'_pos : ∀ k : Fin jw, 0 < s' k)
    (hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ))
    (hjf_liR : LinearIndependent ℝ (fun k => vecR (hjf k))) :
    let e : Fin jw → Fin a → ℝ := fun k t => vecR (hjf k) t / Real.sqrt (s' k : ℝ)
    let M : Matrix (Fin jw) (Fin jw) ℝ := gramMat e
    M.PosDef ∧
    (∀ i : Fin jw, M i i = 1) ∧
    M.det = (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) ∧
    (∀ c : Fin jw → ℤ,
      ∑ i : Fin jw, ∑ k : Fin jw,
        (Real.sqrt (s' i : ℝ) * (c i : ℝ)) * M i k * (Real.sqrt (s' k : ℝ) * (c k : ℝ)) =
      normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k))) := by
  intro e M
  have hsqrt_pos : ∀ k : Fin jw, 0 < Real.sqrt (s' k : ℝ) := fun k =>
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hs'_pos k))
  have hsqrt_ne : ∀ k : Fin jw, Real.sqrt (s' k : ℝ) ≠ 0 := fun k => ne_of_gt (hsqrt_pos k)
  have hM_symm : M.IsHermitian := by
    ext i k
    simp only [Matrix.conjTranspose_apply, star_trivial, M, gramMat, Matrix.of_apply, dotVec]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hM_quad : ∀ y : Fin jw → ℝ,
      ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k = normSq (∑ i : Fin jw, y i • e i) := fun y => by
    unfold normSq dotVec
    have hL : ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k =
        ∑ t : Fin a, ∑ i : Fin jw, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) := by
      calc ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k
          = ∑ i : Fin jw, ∑ k : Fin jw, ∑ t : Fin a, (y i * e i t) * (y k * e k t) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            simp only [M, gramMat, Matrix.of_apply, dotVec, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ i : Fin jw, ∑ t : Fin a, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t : Fin a, ∑ i : Fin jw, ∑ k : Fin jw, (y i * e i t) * (y k * e k t) := Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_symm, fun y hy => ?_⟩
    have hdp : star y ⬝ᵥ M.mulVec y = ∑ i : Fin jw, ∑ k : Fin jw, y i * M i k * y k := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hdp, hM_quad y]
    have hcomb_ne : (∑ i : Fin jw, y i • e i) ≠ 0 := by
      intro h0
      have hcomb2 : ∑ i : Fin jw, (y i / Real.sqrt (s' i : ℝ)) • vecR (hjf i) = 0 := by
        rw [← h0]; funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hall0 := Fintype.linearIndependent_iff.mp hjf_liR (fun i => y i / Real.sqrt (s' i : ℝ)) hcomb2
      apply hy; funext i
      have hi0 := hall0 i
      exact (div_eq_zero_iff.mp hi0).resolve_right (hsqrt_ne i)
    have hex : ∃ t : Fin a, (∑ i : Fin jw, y i • e i) t ≠ 0 := by
      by_contra hall; push Not at hall; exact hcomb_ne (funext hall)
    obtain ⟨t0, ht0⟩ := hex
    unfold normSq dotVec
    have hnn : ∀ t ∈ Finset.univ, 0 ≤ (∑ i : Fin jw, y i • e i) t * (∑ i : Fin jw, y i • e i) t :=
      fun _ _ => mul_self_nonneg _
    have hpos0 : 0 < (∑ i : Fin jw, y i • e i) t0 * (∑ i : Fin jw, y i • e i) t0 :=
      mul_self_pos.mpr ht0
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnn (Finset.mem_univ t0))
  have hM_diag : ∀ i : Fin jw, M i i = 1 := fun i => by
    have h1 : M i i = normSq (vecR (hjf i)) / (s' i : ℝ) := by
      simp only [M, gramMat, Matrix.of_apply, dotVec, e, normSq]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp [hsqrt_ne i]
      rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_div_cancel_right₀ _ (ne_of_gt (Nat.cast_pos.mpr (hs'_pos i)))]
    rw [h1, hnorm_hjf i, div_self (ne_of_gt (Nat.cast_pos.mpr (hs'_pos i)))]
  have hM_det : M.det = (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
    let D : Matrix (Fin jw) (Fin jw) ℝ := Matrix.diagonal fun k => (Real.sqrt (s' k : ℝ))⁻¹
    have hfact : M = D * gramMat (fun k => vecR (hjf k)) * D := by
      ext i k
      simp only [M, D, gramMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, dotVec, e,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hprod_sq : (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) =
        (∏ k : Fin jw, (s' k : ℝ))⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (gramMat (fun k => vecR (hjf k))).det *
            (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹)
        = (gramMat (fun k => vecR (hjf k))).det *
            ((∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹) * (∏ k : Fin jw, (Real.sqrt (s' k : ℝ))⁻¹)) := by ring
      _ = (gramMat (fun k => vecR (hjf k))).det * (∏ k : Fin jw, (s' k : ℝ))⁻¹ := by rw [hprod_sq]
      _ = _ := by rw [div_eq_mul_inv]
  refine ⟨hM_pd, hM_diag, hM_det, fun c => ?_⟩
  rw [hM_quad]
  congr 1; funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hsqrt_ne k]

private lemma card_sdiff_filter_le {α : Type*} [DecidableEq α] (A B : Finset α)
    (P : α → Prop) [DecidablePred P] (hBA : B ⊆ A) {k : ℕ} (hk : k ≤ (B.filter P).card) :
    ((A \ B).filter P).card ≤ (A.filter P).card - k := by
  have hfilt : (A \ B).filter P = (A.filter P) \ (B.filter P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hsub : B.filter P ⊆ A.filter P := Finset.filter_subset_filter P hBA
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hfilt] at hadd
  omega

/-- **Soundness of `checkProfileSCConeV5`:** the `SpecConeV3` profile bridge, where each profile
leaf is discharged either by the `SpecConeV3` sequence verifier or by an extra certifier `g`
satisfying the `ProfileRefuted` contract (on profiles with `p ≤ 4 T`, i.e. index `d = 1`). -/
theorem rankR_profile_det_le_of_checkConeV5 {a r T dNum dDen : ℕ} {certs : ProfileV3CertsExt}
    {g : List ℕ → Bool}
    (hr1 : 1 ≤ r) (hra : r + 1 ≤ a) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hchk : checkProfileSCConeV5 r a T dNum dDen certs g = true)
    (hg : ∀ s : List ℕ, g s = true → s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s)
    {δ : ℝ} (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : δ <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (T : ℝ) := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let sFn : Fin r → ℕ := fun k => l1Weight (h k)
  let s : List ℕ := List.ofFn sFn
  let p : ℕ := ∏ k : Fin r, sFn k
  let nOdd : ℕ := if a % 2 == 1 then a else a - 1
  have hO_wt : ∀ x ∈ O, Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd := fun x hx => by
    have hx_ter := (Finset.mem_filter.mp hx).1
    have hx_odd := (Finset.mem_filter.mp hx).2
    have hge3 : 3 ≤ l1Weight x := by
      by_contra hlt
      have h0 := ternary_eq_zero_of_l1Weight_le_two_sc hv_pos hv_inj hx_ter (by omega)
      rw [h0] at hx_odd; simp [l1Weight] at hx_odd
    have hle_a : l1Weight x ≤ a := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hx_ter).1)]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hle_nOdd : l1Weight x ≤ nOdd := by
      dsimp only [nOdd]
      by_cases ha : a % 2 = 1
      · simp [ha]; exact hle_a
      · have hne : l1Weight x ≠ a := by intro heq; obtain ⟨m, hm⟩ := hx_odd; omega
        simp [ha]; omega
    exact ⟨hx_odd, hge3, hle_nOdd⟩
  have h3a : 3 ≤ a := by
    have h0 := hO_wt (h ⟨0, hr1⟩) (hh_O ⟨0, hr1⟩)
    dsimp only [nOdd] at h0; split_ifs at h0 <;> omega
  have hnOdd_odd : Odd nOdd := by
    dsimp only [nOdd]; by_cases ha : a % 2 = 1
    · simp only [ha, beq_self_eq_true, ↓reduceIte]; exact ⟨a / 2, by omega⟩
    · simp only [ha, beq_iff_eq, ↓reduceIte]; exact ⟨(a - 2) / 2, by omega⟩
  have hnOdd_ge3 : 3 ≤ nOdd := by dsimp only [nOdd]; by_cases ha : a % 2 = 1 <;> simp [ha] <;> omega
  have hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0 :=
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
  have hh_liR : LinearIndependent ℝ (fun k => vecR (h k)) := linearIndependent_real_of_rat hh_li
  have hhad_h : (gramMat (fun k => vecR (h k))).det ≤ (p : ℝ) := by
    have h1 := gramMat_det_le_prod_normSq (fun k => vecR (h k))
    have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
      normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
    simp only [hnorm] at h1; simpa [p] using h1
  by_cases hpT : p ≤ T
  · refine ⟨h, hh_liR, hh_orth, rfl, le_trans hhad_h ?_⟩; exact_mod_cast hpT
  have hT_lt_p : T < p := by omega
  obtain ⟨b, d, hd1, hb_liQ, hb_orth, _, hb_spanR, _, hdet_eq, hprim⟩ :=
    exists_saturated_basis_with_index (by omega : r ≤ a) hh_li hh_orth
  have hb_liR : LinearIndependent ℝ (fun k => vecR (b k)) := linearIndependent_real_of_rat hb_liQ
  by_cases hdet_b : (gramMat (fun k => vecR (b k))).det ≤ (T : ℝ)
  · exact ⟨b, hb_liR, hb_orth, hb_spanR, hdet_b⟩
  by_cases hex_full : ∃ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels v) ∧ LinearIndependent ℝ (fun k => vecR (g k)) ∧
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (g k))).det ≤ (T : ℝ)
  · obtain ⟨g, hg_rels, hg_liR, hg_spanR, hg_det⟩ := hex_full
    exact ⟨g, hg_liR, fun k => (mem_ternaryRels.mp (hg_rels k)).2, hg_spanR, hg_det⟩
  have hno_det_full : ∀ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels v) → LinearIndependent ℝ (fun k => vecR (g k)) →
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) →
      (T : ℝ) < (gramMat (fun k => vecR (g k))).det := fun g hg1 hg2 hg3 => by
    by_contra hle; exact hex_full ⟨g, hg1, hg2, hg3, not_lt.mp hle⟩
  exfalso
  have hdet_b_gt : (T : ℝ) < (gramMat (fun k => vecR (b k))).det := lt_of_not_ge hdet_b
  have ha_le_sum : a ≤ s.sum := by
    have hcov : (Finset.univ : Finset (Fin a)) ⊆ Finset.univ.biUnion (fun k : Fin r => supp (h k)) := by
      intro i _; obtain ⟨k, hk⟩ := hh_full i
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hcard : a ≤ ∑ k : Fin r, (supp (h k)).card := by
      calc a = (Finset.univ : Finset (Fin a)).card := by simp
        _ ≤ (Finset.univ.biUnion (fun k : Fin r => supp (h k))).card := Finset.card_le_card hcov
        _ ≤ ∑ k : Fin r, (supp (h k)).card := Finset.card_biUnion_le
    have hsupp_eq : ∀ k : Fin r, (supp (h k)).card = sFn k := fun k =>
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1)
    simp only [hsupp_eq] at hcard; dsimp only [s]; simpa [List.sum_ofFn] using hcard
  have hno_two_full : ¬ (a % 2 == 1 && 2 ≤ r && s.getD (r - 2) 0 == a) := by
    intro hbad
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
    obtain ⟨⟨_, hr2⟩, hs_r2⟩ := hbad
    have hr2_lt : r - 2 < r := by omega
    have hr1_lt : r - 1 < r := by omega
    have h_r2_eq : sFn ⟨r - 2, hr2_lt⟩ = a := by
      simpa [s, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr2_lt] using hs_r2
    have h_r1_eq : sFn ⟨r - 1, hr1_lt⟩ = a := by
      have hge := hh_mono ⟨r - 2, hr2_lt⟩ ⟨r - 1, hr1_lt⟩ (Fin.mk_le_mk.mpr (by omega))
      have hle : sFn ⟨r - 1, hr1_lt⟩ ≤ a := by
        dsimp only [sFn]
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1).1)]
        exact le_trans (Finset.card_le_univ _) (by simp)
      change sFn ⟨r - 2, hr2_lt⟩ ≤ sFn ⟨r - 1, hr1_lt⟩ at hge; omega
    have hfull_supp : ∀ {z : Fin a → ℤ}, z ∈ ternaryRels v → l1Weight z = a → suppVec z = fun _ => (1 : ZMod 2) := by
      intro z hz hwa
      have hcard : (supp z).card = a := by
        rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hz).1)]; exact hwa
      have hsub : supp z = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
      funext i
      have hne : z i ≠ 0 := (Finset.mem_filter.mp (hsub ▸ Finset.mem_univ i : i ∈ supp z)).2
      rcases (mem_ternaryRels.mp hz).1 i with h | h | h
      · simp [suppVec, h]
      · exact absurd h hne
      · simp [suppVec, h]
    have hsupp_eq : suppVec (h ⟨r - 2, hr2_lt⟩) = suppVec (h ⟨r - 1, hr1_lt⟩) := by
      rw [hfull_supp (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).1 h_r2_eq,
          hfull_supp (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1 h_r1_eq]
    let Ssub : Submodule ℚ (Fin a → ℚ) :=
      Submodule.span ℚ (Set.range fun k : Fin (r - 1) => vecQ (h ⟨k.1, by omega⟩))
    have hz1_mem : (fun i => (h ⟨r - 2, hr2_lt⟩ i : ℚ)) ∈ Ssub :=
      Submodule.subset_span ⟨⟨r - 2, by omega⟩, rfl⟩
    have hz2_nmem : (fun i => (h ⟨r - 1, hr1_lt⟩ i : ℚ)) ∉ Ssub := by
      intro hmem; rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
      let diff : Fin r → ℚ := fun k => (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) - if k.1 = r - 1 then 1 else 0
      have hcomb : ∑ k : Fin r, diff k • vecQ (h k) = 0 := by
        have hL : ∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k) = vecQ (h ⟨r - 1, hr1_lt⟩) := by
          have hL_eq : vecQ (h ⟨r - 1, hr1_lt⟩) = ∑ k : Fin (r - 1), c k • vecQ (h ⟨k.1, by omega⟩) := by
            funext t; simpa [vecQ, Finset.sum_apply] using (congrFun hc t).symm
          rw [hL_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < r - 1)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < r - 1),
              (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (r - 1)))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        have hR : ∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (h k) = vecQ (h ⟨r - 1, hr1_lt⟩) := by
          rw [Finset.sum_eq_single ⟨r - 1, hr1_lt⟩]
          · simp
          · intro k _ hne; have hne' : k.1 ≠ r - 1 := fun heq => hne (Fin.ext heq); simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsub : ∑ k : Fin r, diff k • vecQ (h k) =
            (∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k)) -
            (∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (h k)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [diff]; rw [sub_smul]
        rw [hsub, hL, hR, sub_self]
      have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb ⟨r - 1, hr1_lt⟩
      simp [diff] at hd0
    obtain ⟨x, hx_rel, hx_odd, hx_wt, hx_nmem⟩ := RankFourBounds.greedy_no_two_full_odd_rows hv_pos hv_inj Ssub
      (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).1 (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1
      (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).2 hsupp_eq hz1_mem hz2_nmem
    have hgre := hh_greedy ⟨r - 1, hr1_lt⟩ x (Finset.mem_filter.mpr ⟨hx_rel, hx_odd⟩) hx_nmem
    change sFn ⟨r - 1, hr1_lt⟩ ≤ l1Weight x at hgre
    change l1Weight x + 3 ≤ sFn ⟨r - 2, hr2_lt⟩ at hx_wt
    omega
  have hs_pw : s.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [s, List.length_ofFn] at hi hj; simp only [s, List.getElem_ofFn]
    exact hh_mono ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hs_prod_eq : s.prod = p := by simpa [s, p] using List.prod_ofFn
  have hseq5 : checkSeqProfileSCConeV3 a T dNum dDen certs s = true ∨ g s = true := by
    unfold checkProfileSCConeV5 at hchk
    have hspec := profAuxV5_spec r a T dNum dDen nOdd certs g r nOdd 0 1 [] hnOdd_odd hchk s
      (by simp [s]) (fun w hw => by rw [List.mem_ofFn] at hw; obtain ⟨k, rfl⟩ := hw; exact hO_wt (h k) (hh_O k))
      hs_pw (by simp [s]) (by simp) (by simp) (by simpa using ha_le_sum) (by simpa [hs_prod_eq] using hT_lt_p) (by simpa using hno_two_full)
    rw [List.append_nil, Bool.or_eq_true] at hspec
    exact hspec
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, hK_sub, hK_uniq, hK_impl⟩ := universal_support_dedup_riesz_le hv_pos hv_inj hδ0
  have hK_uniq' : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y := fun x hx y hy hsp => by
    rcases hK_uniq x hx y hy hsp with rfl | hne
    · exact Or.inl rfl
    · right; rw [hne, neg_neg]
  have hK_gt : δ < ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    by_contra hle; exact absurd (hK_impl (not_lt.mp hle)) (not_le.mpr hriesz)
  have hprefix_span : ∀ w (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ w →
      let jw := ((List.ofFn sFn).filter (· ≤ w)).length
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin jw => vecQ (h ⟨k.1, by
        have := (filter_le_length_iff_mono_sc sFn hh_mono w).1; omega⟩)) := by
    intro w x hxO hxw jw
    obtain ⟨hjw_le, hjw_iff⟩ := filter_le_length_iff_mono_sc sFn hh_mono w
    change jw ≤ r at hjw_le
    by_cases hjw_r : jw = r
    · have hsp := hh_span x hxO; rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp; refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩; rw [← hc]
      refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r)) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · have hjw_lt : jw < r := by omega
      by_contra hnmem
      have hgre := hh_greedy ⟨jw, hjw_lt⟩ x hxO (by intro hmem; apply hnmem; simpa using hmem)
      have hgt : w < sFn ⟨jw, hjw_lt⟩ := by
        by_contra hle; exact (by simp : ¬ (⟨jw, hjw_lt⟩ : Fin r).1 < jw) ((hjw_iff ⟨jw, hjw_lt⟩).mpr (by omega))
      change sFn ⟨jw, hjw_lt⟩ ≤ l1Weight x at hgre; omega
  have hcap_cum : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ cumKBound a s w := fun w _ _ _ =>
    card_K_le_cumKBound_sc hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniq' w
  have hfold_p : s.foldl (· * ·) 1 = p := by rw [foldl_mul_eq_prod_sc, hs_prod_eq]
  have hp_not_le : ¬ p ≤ T := by omega
  have hlen_s : s.length = r := List.length_ofFn
  set Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  have hp_posN : 0 < p := Finset.prod_pos fun k _ => by
    have := (hO_wt (h k) (hh_O k)).2.1; dsimp only [sFn]; omega
  -- Helper: integer coordinate extraction + quadratic/L/coord bounds for ANY subset `S ⊆ O.filter (l1Weight · ≤ w)` when `d = 1`!
  have h_extract_d1 : ∀ (hd1' : d = 1) (w : ℕ) (S : Finset (Fin a → ℤ)),
      (∀ x ∈ S, x ∈ O ∧ l1Weight x ≤ w) →
      let jw := (s.filter (· ≤ w)).length
      0 < jw →
      let L := Ls.getD jw 0
      0 < L →
      let hjf : Fin jw → Fin a → ℤ := fun k => h ⟨k.1, by have hle := (filter_le_length_iff_mono_sc sFn hh_mono w).1; have hk := k.2; dsimp only [jw, s] at hk; omega⟩
      let s' : Fin jw → ℕ := fun k => sFn ⟨k.1, by have hle := (filter_le_length_iff_mono_sc sFn hh_mono w).1; have hk := k.2; dsimp only [jw, s] at hk; omega⟩
      ∃ Cset : Finset (Fin jw → ℤ),
        S.card = Cset.card ∧
        (∀ x ∈ S, ∃ c ∈ Cset, x = ∑ k : Fin jw, c k • hjf k) ∧
        (∀ c ∈ Cset, ∃ x ∈ S, x = ∑ k : Fin jw, c k • hjf k) ∧
        (∀ k : Fin jw, 0 < s' k) ∧
        (∀ k1 k2 : Fin jw, k1 ≤ k2 → s' k1 ≤ s' k2) ∧
        (∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ)) ∧
        LinearIndependent ℝ (fun k => vecR (hjf k)) ∧
        (T : ℝ) / (p : ℝ) ≤ (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) ∧
        (∀ c ∈ Cset,
          (∑ k : Fin jw, (c k).natAbs) % 2 = 1 ∧
          L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) ≤ 1000 * w ∧
          (∀ i : Fin jw, (c i).natAbs ^ 2 * T * s' i ≤ w * p) ∧
          normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) ≤ (w : ℝ)) := by
    intro hd1' w S hS_sub jw hjw_pos L hL_pos hjf s'
    have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
    have hdetH_gt_T : (T : ℝ) < (gramMat (fun k => vecR (h k))).det := by
      rw [hdet_eq, hd1']; simpa using hdet_b_gt
    have hgetL_eq : Ls.getD jw 0 = r6EigL jw p T := by
      dsimp only [Ls]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      have hj0 : jw ≠ 0 := by omega
      simp [hj0]
    have hL_ok : r6EigOk jw p T L = true := by dsimp only [L]; rw [hgetL_eq]; exact r6EigL_ok (by omega) p T
    have hdet_pre : (T : ℝ) < (gramMat (fun k => vecR (hjf k))).det *
        ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ) := by
      have hfisch := gramMat_det_le_prefix_mul_suffix hjw_le (fun k => vecR (h k))
      have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
      simp only [hnorm] at hfisch; exact lt_of_lt_of_le hdetH_gt_T hfisch
    have hprod_split : (∏ k : Fin jw, (s' k : ℝ)) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) = (p : ℝ) := by
      have hpre_eq : (∏ k : Fin jw, (s' k : ℝ)) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin r => ¬ (jw ≤ k.1)), (sFn k : ℝ) := by
        refine Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r))
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun k hk => ⟨⟨k.1, by have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hpre_eq, mul_comm, Finset.prod_filter_mul_prod_filter_not]; dsimp only [p]; push_cast; rfl
    have hs'_pos : ∀ k : Fin jw, 0 < s' k := fun k => by
      have := (hO_wt (h ⟨k.1, by omega⟩) (hh_O ⟨k.1, by omega⟩)).2.1; dsimp only [s', sFn]; omega
    have hs'_posR : ∀ k : Fin jw, (0 : ℝ) < (s' k : ℝ) := fun k => Nat.cast_pos.mpr (hs'_pos k)
    have hprod_pre_pos : (0 : ℝ) < ∏ k : Fin jw, (s' k : ℝ) := Finset.prod_pos fun k _ => hs'_posR k
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_posN
    have hratio : (T : ℝ) / (p : ℝ) ≤ (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hprod_pre_pos]
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hdet_pre) (le_of_lt hprod_pre_pos)
      calc (T : ℝ) * ∏ k : Fin jw, (s' k : ℝ) = (∏ k : Fin jw, (s' k : ℝ)) * (T : ℝ) := mul_comm _ _
        _ ≤ (∏ k : Fin jw, (s' k : ℝ)) * ((gramMat (fun k => vecR (hjf k))).det *
              ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) := h1
        _ = (gramMat (fun k => vecR (hjf k))).det *
              ((∏ k : Fin jw, (s' k : ℝ)) * ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) := by ring
        _ = (gramMat (fun k => vecR (hjf k))).det * (p : ℝ) := by rw [hprod_split]
    unfold r6EigOk at hL_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hL_ok
    have hℓ_pos : (0 : ℝ) < (L : ℝ) / 1000 := by positivity
    have hℓ_le1 : (L : ℝ) / 1000 ≤ 1 := by
      have : (L : ℝ) ≤ 1000 := by exact_mod_cast hL_ok.1
      linarith
    have hη : jw = 1 ∨ ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) ≤
        (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      by_cases hj1 : jw = 1
      · exact Or.inl hj1
      right
      have hineq : L * (1000 * jw - L) ^ (jw - 1) * p ≤ T * 1000 ^ jw * (jw - 1) ^ (jw - 1) := hL_ok.2.resolve_left hj1
      have hj2 : 2 ≤ jw := by omega
      have hineqR : ((L : ℝ) * ((1000 * jw - L : ℕ) : ℝ) ^ (jw - 1)) * (p : ℝ) ≤
          (T : ℝ) * (1000 : ℝ) ^ jw * ((jw - 1 : ℕ) : ℝ) ^ (jw - 1) := by exact_mod_cast hineq
      have hsub1 : ((1000 * jw - L : ℕ) : ℝ) = 1000 * (jw : ℝ) - (L : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsub2 : ((jw - 1 : ℕ) : ℝ) = (jw : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hsub1, hsub2] at hineqR
      have hj1_pos : (0 : ℝ) < (jw : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (jw : ℝ) := by exact_mod_cast hj2
        linarith
      have hden_pos : (0 : ℝ) < (1000 : ℝ) ^ jw * ((jw : ℝ) - 1) ^ (jw - 1) := by positivity
      have hle_Tp : ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) ≤ (T : ℝ) / (p : ℝ) := by
        have hrewrite : ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) =
            ((L : ℝ) * (1000 * (jw : ℝ) - (L : ℝ)) ^ (jw - 1)) / ((1000 : ℝ) ^ jw * ((jw : ℝ) - 1) ^ (jw - 1)) := by
          have h1000 : (1000 : ℝ) ^ jw = 1000 * (1000 : ℝ) ^ (jw - 1) := by
            conv_lhs => rw [show jw = (jw - 1) + 1 by omega, pow_succ, mul_comm]
          have hdiv : ((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1) =
              (1000 * (jw : ℝ) - (L : ℝ)) / (1000 * ((jw : ℝ) - 1)) := by field_simp [ne_of_gt hj1_pos]
          rw [hdiv, div_pow, mul_pow, h1000]; ring
        rw [hrewrite, div_le_div_iff₀ hden_pos hp_pos]; linarith
      exact le_trans hle_Tp hratio
    have hcoef_ex : ∀ x ∈ S, ∃ c : Fin jw → ℤ, x = ∑ k : Fin jw, c k • hjf k := fun x hx => by
      have hxO := (hS_sub x hx).1
      obtain ⟨cr, hcr⟩ := hprim hd1' x (hh_span x hxO)
      have hsp := hprefix_span w x hxO (hS_sub x hx).2
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp; obtain ⟨cq, hcq⟩ := hsp
      have hcr_zero : ∀ k : Fin r, jw ≤ k.1 → cr k = 0 := fun k hk => by
        let diff : Fin r → ℚ := fun a => (cr a : ℚ) - if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0
        have hcomb : ∑ a : Fin r, diff a • vecQ (h a) = 0 := by
          have hL : ∑ a : Fin r, (cr a : ℚ) • vecQ (h a) = vecQ x := by funext i; rw [hcr]; simp [vecQ, Finset.sum_apply]
          have hR : ∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = vecQ x := by
            rw [← hcq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
            have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw),
                (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = 0 :=
              Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun b _ => ⟨⟨b.1, by have hb2 := b.2; dsimp only [jw, s] at hjw_le hb2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
          have hsub : ∑ a : Fin r, diff a • vecQ (h a) =
              (∑ a : Fin r, (cr a : ℚ) • vecQ (h a)) -
              (∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by dsimp only [diff]; rw [sub_smul]
          rw [hsub, hL, hR, sub_self]
        have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb k
        have hnot : ¬ k.1 < jw := by omega
        simp only [diff, hnot, ↓reduceDIte, sub_zero] at hd0; exact Int.cast_eq_zero.mp hd0
      refine ⟨fun k => cr ⟨k.1, by have hk := k.2; omega⟩, ?_⟩
      rw [hcr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw), cr a • h a = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hcr_zero a (by have := (Finset.mem_filter.mp ha).2; omega), zero_smul]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
        (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ => rfl)
    let Cset : Finset (Fin jw → ℤ) := S.attach.image fun x => (hcoef_ex x.1 x.2).choose
    have hcard_eq : S.card = Cset.card := by
      have h1 : Cset.card = S.attach.card := Finset.card_image_of_injOn fun x _ y _ heq => by
        apply Subtype.ext; rw [(hcoef_ex x.1 x.2).choose_spec, (hcoef_ex y.1 y.2).choose_spec, heq]
      rw [h1, Finset.card_attach]
    have hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ) := fun k =>
      normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
    have hjf_liR : LinearIndependent ℝ (fun k => vecR (hjf k)) :=
      hh_liR.comp (fun k : Fin jw => (⟨k.1, by omega⟩ : Fin r))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have hs'_mono : ∀ k1 k2 : Fin jw, k1 ≤ k2 → s' k1 ≤ s' k2 := fun k1 k2 hk =>
      hh_mono ⟨k1.1, by omega⟩ ⟨k2.1, by omega⟩ (Fin.mk_le_mk.mpr hk)
    refine ⟨Cset, hcard_eq,
      fun x hx => ⟨(hcoef_ex x hx).choose, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, (hcoef_ex x hx).choose_spec⟩,
      fun c hc => by obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hc; exact ⟨x, hx, (hcoef_ex x hx).choose_spec⟩,
      hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, ?_⟩
    intro c hc
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hc
    let c := (hcoef_ex x hx).choose
    have hx_eq : x = ∑ k : Fin jw, c k • hjf k := (hcoef_ex x hx).choose_spec
    have hxO := (hS_sub x hx).1
    have hwx := (hS_sub x hx).2
    have hcomb_eq : (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) = vecR x := by funext i; rw [hx_eq]; simp [vecR, Finset.sum_apply]
    have hpar : (∑ k : Fin jw, (c k).natAbs) % 2 = 1 := by
      have hsum_mod : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = 1 := by
        have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        have hm : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((l1Weight x : ℕ) : ZMod 2) := by
          unfold l1Weight; push_cast; exact Finset.sum_congr rfl fun i _ => by rcases hx_ter i with h' | h' | h' <;> simp [h']
        rw [hm]; obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp hxO).2
        rw [hm']; push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      have hsum_eq : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) := by
        have hZ : (∑ i : Fin a, x i : ℤ) = ∑ k : Fin jw, c k * (∑ i : Fin a, hjf k i) := by
          conv_lhs => rw [hx_eq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [hZ]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_
        have hodd_k : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = 1 := by
          have hk_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
          have hm : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = ((l1Weight (hjf k) : ℕ) : ZMod 2) := by
            unfold l1Weight; push_cast; exact Finset.sum_congr rfl fun i _ => by
              dsimp only [hjf]; rcases hk_ter i with h' | h' | h' <;> rw [h'] <;> decide
          rw [hm]; obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).2
          rw [hm']; push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        rw [← Int.cast_sum, hodd_k, mul_one]
        rcases Int.natAbs_eq (c k) with h' | h'
        · conv_lhs => rw [h']
          rw [Int.cast_natCast]
        · conv_lhs => rw [h']
          rw [Int.cast_neg, Int.cast_natCast]
          have hneg : ∀ z : ZMod 2, -z = z := by decide
          exact hneg _
      have hsum_mod' : ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) = 1 := hsum_eq ▸ hsum_mod
      have hdiv : ¬ (2 ∣ ∑ k : Fin jw, (c k).natAbs) := fun h2 => by
        have h0 : ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr h2
        rw [h0] at hsum_mod'; exact zero_ne_one hsum_mod'
      omega
    have hnorm_le : normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) ≤ (w : ℝ) := by
      rw [hcomb_eq, normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]; exact_mod_cast hwx
    have hquad : L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) ≤ 1000 * w := by
      have hwq := weighted_sq_le_of_det_ratio (by omega : 1 ≤ jw)
        (fun k => vecR (hjf k)) (fun k => (s' k : ℝ)) hs'_posR hnorm_hjf hℓ_pos hℓ_le1 hη (fun k => (c k : ℝ))
      have hsq_eq : ∑ k : Fin jw, (s' k : ℝ) * (c k : ℝ) ^ 2 = ((∑ k : Fin jw, s' k * (c k).natAbs ^ 2 : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun k _ => ?_; congr 1
        have hsq : ((c k).natAbs : ℝ) ^ 2 = (c k : ℝ) ^ 2 := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        exact hsq.symm
      rw [hsq_eq] at hwq
      have h1000 : ((L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) : ℕ) : ℝ) ≤ ((1000 * w : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast h1000
    have hcoord : ∀ i : Fin jw, (c i).natAbs ^ 2 * T * s' i ≤ w * p := fun i => by
      let cr : Fin r → ℝ := fun k => if hk : k.1 < jw then (c ⟨k.1, hk⟩ : ℝ) else 0
      have hcr := coeff_sq_le_of_gram_det (fun k => vecR (h k)) cr ⟨i.1, by omega⟩
      have hcombr : (∑ k : Fin r, cr k • vecR (h k)) = vecR x := by
        funext t; rw [hx_eq]
        simp only [vecR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < jw)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < jw), cr k * (h k t : ℝ) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin jw))
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2, hjf])
      rw [hcombr, normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1] at hcr
      have hci : cr ⟨i.1, by omega⟩ = (c i : ℝ) := by simp [cr, i.2]
      rw [hci] at hcr
      have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
      simp only [hnorm] at hcr
      have hprod_erase : (s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ) = (p : ℝ) := by
        dsimp only [s', p]; push_cast
        exact Finset.mul_prod_erase Finset.univ (fun k => (sFn k : ℝ)) (Finset.mem_univ _)
      have hmul := mul_le_mul_of_nonneg_left hcr (le_of_lt (hs'_posR i))
      have hR : ((c i).natAbs ^ 2 * T * s' i : ℝ) ≤ (w : ℝ) * (p : ℝ) := by
        have hcsq : ((c i).natAbs ^ 2 : ℝ) = (c i : ℝ) ^ 2 := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        have hwxR : (l1Weight x : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwx
        have h1 : (s' i : ℝ) * ((c i : ℝ) ^ 2 * (T : ℝ)) ≤ (s' i : ℝ) * ((c i : ℝ) ^ 2 * (gramMat (fun k => vecR (h k))).det) := by gcongr
        have h2 : (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) ≤ (w : ℝ) * (p : ℝ) := by
          calc (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ))
              = (l1Weight x : ℝ) * ((s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) := by ring
            _ = (l1Weight x : ℝ) * (p : ℝ) := by rw [hprod_erase]
            _ ≤ (w : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hwxR (le_of_lt hp_pos)
        rw [hcsq]; linarith
      exact_mod_cast hR
    exact ⟨hpar, hquad, hcoord, hnorm_le⟩
  have h_d1_of_4T : p ≤ 4 * T → d = 1 := fun hp_le_4T => by
    have hT_pos : 0 < T := by omega
    have hsq : ((d : ℝ) ^ 2) * (T : ℝ) < (4 : ℝ) * (T : ℝ) := by
      have h1 : ((d : ℝ) ^ 2) * (T : ℝ) < ((d : ℝ) ^ 2) * (gramMat (fun k => vecR (b k))).det :=
        mul_lt_mul_of_pos_left hdet_b_gt (by positivity)
      have h2 : (gramMat (fun k => vecR (h k))).det ≤ (4 : ℝ) * (T : ℝ) :=
        le_trans hhad_h (by exact_mod_cast hp_le_4T)
      linarith [hdet_eq]
    have hsq_nat : d * d < 4 := by
      have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have h1 : (d : ℝ) ^ 2 < 4 := by nlinarith
      have h2 : ((d * d : ℕ) : ℝ) < ((4 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    nlinarith
  -- Extra-certifier (`g`) leaf: index `d = 1`, integral coordinates, then the `ProfileRefuted` contract!
  by_cases hV3 : checkSeqProfileSCConeV3 a T dNum dDen certs s = true
  swap
  · have hgs : g s = true := by
      rcases hseq5 with h1 | h1
      · exact absurd h1 hV3
      · exact h1
    obtain ⟨hp4, href⟩ := hg s hgs
    have hd_one : d = 1 := h_d1_of_4T (by rw [← hs_prod_eq]; exact hp4)
    have hdetH : (T : ℝ) < (gramMat (fun k => vecR (h k))).det := by
      rw [hdet_eq, hd_one]; simpa using hdet_b_gt
    refine href hδ hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy rfl ?_ hdetH ?_
    · intro x hxO
      obtain ⟨cr, hcr⟩ := hprim hd_one x (hh_span x hxO)
      refine ⟨cr, hcr, fun k hk => ?_⟩
      obtain ⟨hjw_le, hjw_iff⟩ := filter_le_length_iff_mono_sc sFn hh_mono (l1Weight x)
      have hsp := hprefix_span (l1Weight x) x hxO le_rfl
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp; obtain ⟨cq, hcq⟩ := hsp
      have hk_ge : ¬ k.1 < ((List.ofFn sFn).filter (· ≤ l1Weight x)).length := fun hlt =>
        absurd ((hjw_iff k).mp hlt) (not_le.mpr hk)
      let diff : Fin r → ℚ := fun a => (cr a : ℚ) -
        if ha : a.1 < ((List.ofFn sFn).filter (· ≤ l1Weight x)).length then cq ⟨a.1, ha⟩ else 0
      have hcomb : ∑ a : Fin r, diff a • vecQ (h a) = 0 := by
        have hL : ∑ a : Fin r, (cr a : ℚ) • vecQ (h a) = vecQ x := by funext i; rw [hcr]; simp [vecQ, Finset.sum_apply]
        have hR : ∑ a : Fin r, (if ha : a.1 < ((List.ofFn sFn).filter (· ≤ l1Weight x)).length then cq ⟨a.1, ha⟩ else 0) •
            vecQ (h a) = vecQ x := by
          rw [← hcq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun a : Fin r => a.1 < ((List.ofFn sFn).filter (· ≤ l1Weight x)).length)]
          have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < ((List.ofFn sFn).filter (· ≤ l1Weight x)).length),
              (if ha : a.1 < ((List.ofFn sFn).filter (· ≤ l1Weight x)).length then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = 0 :=
            Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin _))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by have hb2 := b.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
        have hsub : ∑ a : Fin r, diff a • vecQ (h a) =
            (∑ a : Fin r, (cr a : ℚ) • vecQ (h a)) -
            (∑ a : Fin r, (if ha : a.1 < ((List.ofFn sFn).filter (· ≤ l1Weight x)).length then cq ⟨a.1, ha⟩ else 0) •
              vecQ (h a)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by dsimp only [diff]; rw [sub_smul]
        rw [hsub, hL, hR, sub_self]
      have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb k
      simp only [diff, hk_ge, ↓reduceDIte, sub_zero] at hd0; exact Int.cast_eq_zero.mp hd0
    · intro kSkip K' w hw3 hK'_sub hK'_uniq
      have hcu' : (K'.filter fun x => l1Weight x ≤ w).card ≤ cumKBound a s w :=
        card_K_le_cumKBound_sc hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K' hK'_sub hK'_uniq w
      unfold specConeKBoundSkip
      rw [hfold_p]
      set jw := (s.filter (· ≤ w)).length
      by_cases hj0 : jw = 0
      · simp only [hj0, beq_self_eq_true, ↓reduceIte]
        have h0 : cumKBound a s w = 0 := by unfold cumKBound; change (if jw == 0 then 0 else _) = 0; simp [hj0]
        omega
      simp only [hj0, beq_iff_eq, ↓reduceIte]
      by_cases hjsk : jw = kSkip
      · simp only [hjsk, ↓reduceIte]; exact hcu'
      simp only [hjsk, ↓reduceIte]
      set L := r6EigL jw p T
      by_cases hL0 : L = 0
      · simp only [hL0, ↓reduceIte]; exact hcu'
      simp only [hL0, ↓reduceIte]
      refine le_min hcu' ?_
      have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
      have hgetL_eq : Ls.getD jw 0 = L := by
        dsimp only [Ls, L]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        simp [hj0]
      have hjw_pos : 0 < (s.filter (· ≤ w)).length := Nat.pos_of_ne_zero hj0
      have hL_pos : 0 < Ls.getD (s.filter (· ≤ w)).length 0 := by rw [hgetL_eq]; exact Nat.pos_of_ne_zero hL0
      obtain ⟨Cset, hcard, _, _, hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, hCprops⟩ :=
        h_extract_d1 hd_one w (K'.filter fun x => l1Weight x ≤ w)
          (fun x hx => ⟨hK'_sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hjw_pos hL_pos
      have htake_eq : s.take jw = List.ofFn (fun k : Fin jw => sFn ⟨k.1, by omega⟩) := by
        apply List.ext_getElem (by simp [s, hjw_le]); intro i hi1 hi2; simp [s]
      rw [htake_eq, hcard, ← hgetL_eq]
      exact countOddSpecCone_ge_card (by omega) _ _ hs'_pos hs'_mono hnorm_hjf hjf_liR (by omega) (by omega) hp_posN hratio Cset hCprops
  have hchk_seq := hV3
  -- Now dispatch `checkSeqProfileSCConeV3`: V0, Branch A (`𝔽₂`-dedup), OR Branch B (`[3,3,3]`-hybrid)!
  unfold checkSeqProfileSCConeV3 at hchk_seq
  by_cases hsc : checkSeqProfileSCCone a T dNum dDen s = true
  · -- V0 path (exact same as V2!)
    unfold checkSeqProfileSCCone at hsc
    rw [hfold_p] at hsc; simp only [hp_not_le, ↓reduceIte] at hsc
    change (if r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd then true
      else if 4 * T < p then checkSeqRR_20 a T dNum dDen s else _) = true at hsc
    by_cases hcum : r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd
    · have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
        (fun x hx => hO_wt x (hK_sub hx)) (cumKBound a s) hcap_cum hcum
      linarith
    simp only [hcum, ↓reduceIte] at hsc
    by_cases hrr : checkSeqRR_20 a T dNum dDen s = true
    · have hle := checkSeqRR_20_sound hr1 (by omega : r ≤ a) hdDen hδ0 hδ
        hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy hno_det_full hrr
      linarith
    by_cases h4T : 4 * T < p
    · simp [h4T, hrr] at hsc
    simp only [h4T, ↓reduceIte, hrr, Bool.or_false, decide_eq_true_eq] at hsc
    have hd_eq1 : d = 1 := h_d1_of_4T (by omega)
    let Md0 : ℕ → ℕ := fun w =>
      let jw := (s.filter (· ≤ w)).length
      let cu := cumKBound a s w
      if jw == 0 then 0 else let L := Ls.getD jw 0; if L == 0 then cu else min cu (countOddSpecCone (s.take jw) L w T p)
    have hcap0 : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ Md0 w := fun w hw1 hw2 hw3 => by
      have hcu := hcap_cum w hw1 hw2 hw3
      dsimp only [Md0]; set jw := (s.filter (· ≤ w)).length
      by_cases hj0 : jw = 0
      · simp only [hj0, beq_self_eq_true, ↓reduceIte]
        have h0 : cumKBound a s w = 0 := by unfold cumKBound; change (if jw == 0 then 0 else _) = 0; simp [hj0]
        omega
      simp only [hj0, beq_iff_eq, ↓reduceIte]; set L := Ls.getD jw 0
      by_cases hL0 : L = 0
      · simp only [hL0, ↓reduceIte]; exact hcu
      simp only [hL0, ↓reduceIte]; refine le_min hcu ?_
      have hjw_pos : 0 < (s.filter (· ≤ w)).length := Nat.pos_of_ne_zero hj0
      have hL_pos : 0 < Ls.getD (s.filter (· ≤ w)).length 0 := Nat.pos_of_ne_zero hL0
      obtain ⟨Cset, hcard, _, _, hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, hCprops⟩ :=
        h_extract_d1 hd_eq1 w (K.filter fun x => l1Weight x ≤ w) (fun x hx => ⟨hK_sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hjw_pos hL_pos
      have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
      have htake_eq : s.take jw = List.ofFn (fun k : Fin jw => sFn ⟨k.1, by omega⟩) := by
        apply List.ext_getElem (by simp [s, hjw_le]); intro i hi1 hi2; simp [s]
      rw [htake_eq, hcard]
      exact countOddSpecCone_ge_card (by omega) _ _ hs'_pos hs'_mono hnorm_hjf hjf_liR (by omega) (by omega) hp_posN hratio Cset hCprops
    have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
      (fun x hx => hO_wt x (hK_sub hx)) Md0 hcap0 (by simpa only [nOdd, Ls, hlen_s] using hsc)
    linarith
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hchk_seq
    rw [hfold_p] at hchk_seq
    by_cases h4T : 4 * T < p
    · simp [h4T] at hchk_seq
    have hcondF : (decide (p ≤ T) || decide (4 * T < p)) = false := by simp [hp_not_le, h4T]
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hchk_seq
    have hd_eq1 : d = 1 := h_d1_of_4T (by omega)
    cases hlu : lookupV3CertsExt certs s with
    | none => rw [hlu] at hchk_seq; simp at hchk_seq
    | some pc =>
      rw [hlu] at hchk_seq
      cases pc with
      | branchA wCerts =>
        -- **BRANCH A: Exact `𝔽₂`-Coset Support Deduplication on `K`!**
        by_cases hwc : checkWCertsF2 s T p wCerts = true
        · simp only [hwc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk_seq
          let MdA : ℕ → ℕ := fun w =>
            let jw := (s.filter (· ≤ w)).length
            let cu := cumKBound a s w
            if jw == 0 then 0 else let L := Ls.getD jw 0; if L == 0 then cu else
              match lookupV3Cap wCerts w with | some cap => min cu cap | none => min cu (countOddSpecCone (s.take jw) L w T p)
          have hcapA : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ MdA w := fun w hw1 hw2 hw3 => by
            have hcu := hcap_cum w hw1 hw2 hw3
            dsimp only [MdA]; set jw := (s.filter (· ≤ w)).length
            by_cases hj0 : jw = 0
            · simp only [hj0, beq_self_eq_true, ↓reduceIte]
              have h0 : cumKBound a s w = 0 := by unfold cumKBound; change (if jw == 0 then 0 else _) = 0; simp [hj0]
              omega
            simp only [hj0, beq_iff_eq, ↓reduceIte]; set L := Ls.getD jw 0
            by_cases hL0 : L = 0
            · simp only [hL0, ↓reduceIte]; exact hcu
            simp only [hL0, ↓reduceIte]
            have hjw_pos : 0 < (s.filter (· ≤ w)).length := Nat.pos_of_ne_zero hj0
            have hL_pos : 0 < Ls.getD (s.filter (· ≤ w)).length 0 := Nat.pos_of_ne_zero hL0
            obtain ⟨Cset, hcard, _, hc_to_x, hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, hCprops⟩ :=
              h_extract_d1 hd_eq1 w (K.filter fun x => l1Weight x ≤ w) (fun x hx => ⟨hK_sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hjw_pos hL_pos
            have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
            have htake_eq : s.take jw = List.ofFn (fun k : Fin jw => sFn ⟨k.1, by omega⟩) := by
              apply List.ext_getElem (by simp [s, hjw_le]); intro i hi1 hi2; simp [s]
            cases hcap_opt : lookupV3Cap wCerts w with
            | none =>
              refine le_min hcu ?_; rw [htake_eq, hcard]
              exact countOddSpecCone_ge_card (by omega) _ _ hs'_pos hs'_mono hnorm_hjf hjf_liR (by omega) (by omega) hp_posN hratio Cset hCprops
            | some cap =>
              refine le_min hcu ?_; rw [hcard]
              obtain ⟨cert, hcert_mem⟩ := lookupV3Cap_mem hcap_opt
              have hwc_entry := List.all_eq_true.mp hwc (w, cap, cert) hcert_mem
              dsimp only at hwc_entry
              have hgetL_eq : Ls.getD jw 0 = r6EigL jw p T := by
                dsimp only [Ls]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; simp [hj0]
              rw [← hgetL_eq, htake_eq] at hwc_entry
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hwc_entry
              -- Prove `hCset_f2`: `parVec c₁ = parVec c₂ → c₁ = ±c₂` via `hK_uniq'` + `hh_li`!
              have hCset_f2 : ∀ c₁ ∈ Cset, ∀ c₂ ∈ Cset, parVec c₁ = parVec c₂ → c₁ = c₂ ∨ c₁ = -c₂ := by
                intro c₁ hc₁ c₂ hc₂ hp
                obtain ⟨x₁, hx₁, hx₁_eq⟩ := hc_to_x c₁ hc₁
                obtain ⟨x₂, hx₂, hx₂_eq⟩ := hc_to_x c₂ hc₂
                have hsupp : suppVec x₁ = suppVec x₂ := by
                  funext t
                  simp only [suppVec, hx₁_eq, hx₂_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hpk := congrFun hp k
                  simp only [parVec, decide_eq_decide] at hpk
                  have hz2 : ∀ z : ℤ, (z : ZMod 2) = if z.natAbs % 2 = 1 then 1 else 0 := fun z => by
                    rcases Int.natAbs_eq z with h | h
                    · conv_lhs => rw [h]
                      rw [Int.cast_natCast]
                      rcases Nat.mod_two_eq_zero_or_one z.natAbs with hm | hm
                      · simp [hm, (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hm)]
                      · simp only [hm, ↓reduceIte]
                        have hdiv : z.natAbs = 2 * (z.natAbs / 2) + 1 := by omega
                        rw [hdiv]; push_cast
                        have h2 : (2 : ZMod 2) = 0 := by decide
                        simp [h2]
                    · conv_lhs => rw [h]
                      rw [Int.cast_neg, Int.cast_natCast]
                      have hneg : ∀ y : ZMod 2, -y = y := by decide
                      rw [hneg]
                      rcases Nat.mod_two_eq_zero_or_one z.natAbs with hm | hm
                      · simp [hm, (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hm)]
                      · simp only [hm, ↓reduceIte]
                        have hdiv : z.natAbs = 2 * (z.natAbs / 2) + 1 := by omega
                        rw [hdiv]; push_cast
                        have h2 : (2 : ZMod 2) = 0 := by decide
                        simp [h2]
                  rw [hz2 (c₁ k), hz2 (c₂ k)]; simp only [hpk]
                have hli_jw : LinearIndependent ℚ (fun k : Fin jw => vecQ (h ⟨k.1, by omega⟩)) :=
                  hh_li.comp (fun k : Fin jw => (⟨k.1, by omega⟩ : Fin r))
                    (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
                rcases hK_uniq' x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1 hsupp with heq | hneg
                · left; funext k
                  have hcomb : ∑ i : Fin jw, ((c₁ i : ℚ) - (c₂ i : ℚ)) • vecQ (h ⟨i.1, by omega⟩) = 0 := by
                    funext t; have ht : x₁ t = x₂ t := congrFun heq t; rw [hx₁_eq, hx₂_eq] at ht
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht ⊢
                    have htQ : (∑ i : Fin jw, (c₁ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) =
                        ∑ i : Fin jw, (c₂ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ) := by exact_mod_cast ht
                    calc ∑ i : Fin jw, ((c₁ i : ℚ) - (c₂ i : ℚ)) * (h ⟨i.1, by omega⟩ t : ℚ)
                        = (∑ i : Fin jw, (c₁ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) -
                          (∑ i : Fin jw, (c₂ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) := by
                            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
                      _ = 0 := sub_eq_zero.mpr htQ
                  exact Int.cast_injective (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_jw _ hcomb k))
                · right; funext k
                  have hcomb : ∑ i : Fin jw, ((c₁ i : ℚ) + (c₂ i : ℚ)) • vecQ (h ⟨i.1, by omega⟩) = 0 := by
                    funext t; have ht : x₁ t = -(x₂ t) := congrFun hneg t; rw [hx₁_eq, hx₂_eq] at ht
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht ⊢
                    have htQ : (∑ i : Fin jw, (c₁ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) =
                        -(∑ i : Fin jw, (c₂ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) := by exact_mod_cast ht
                    calc ∑ i : Fin jw, ((c₁ i : ℚ) + (c₂ i : ℚ)) * (h ⟨i.1, by omega⟩ t : ℚ)
                        = (∑ i : Fin jw, (c₁ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) +
                          (∑ i : Fin jw, (c₂ i : ℚ) * (h ⟨i.1, by omega⟩ t : ℚ)) := by
                            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
                      _ = 0 := by linarith
                  exact Int.cast_injective (eq_neg_of_add_eq_zero_left (Fintype.linearIndependent_iff.mp hli_jw _ hcomb k))
              obtain ⟨hM_pd, hM_diag, hM_det, hM_quad⟩ := normGram_posDef_det_quad _ _ hs'_pos hnorm_hjf hjf_liR
              refine checkV3F2Cert_sound hp_posN (by omega) hs'_pos hwc_entry.2 hM_pd hM_diag (by rw [hM_det]; exact hratio)
                hCset_f2 (fun c hc => (hCprops c hc).1)
                (fun c hc => by rw [hM_quad c]; exact (hCprops c hc).2.2.2)
                (fun c hc => (hCprops c hc).2.1) (fun c hc => (hCprops c hc).2.2.1)
                (fun c hc => Or.inr (fischerSupportOk_sound _ _ hs'_pos hnorm_hjf hp_posN (by omega) hratio c (hCprops c hc).2.2.2))
          have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
            (fun x hx => hO_wt x (hK_sub hx)) MdA hcapA (by simp only [nOdd, hlen_s] at hchk_seq ⊢; exact hchk_seq)
          linarith
        · have hwcf : checkWCertsF2 s T p wCerts = false := Bool.eq_false_iff.mpr hwc
          simp [hwcf] at hchk_seq
      | branchB333 wCerts =>
        -- **BRANCH B: Disjoint `[3, 3, 3]` Even-Relation Cancellation (`riesz_T3_bound`) + Raw `V3 - 6`!**
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk_seq
        obtain ⟨⟨⟨hr4, htake3⟩, hwc⟩, habelB⟩ := hchk_seq
        rw [hlen_s] at hr4
        have hh3_wt : ∀ k : Fin 3, l1Weight (h ⟨k.1, by omega⟩) = 3 := fun k => by
          have hk_lt1 : k.1 < (s.take 3).length := by simp [s]; omega
          have hk_lt2 : k.1 < ([3, 3, 3] : List ℕ).length := by simp
          have hk_get : (s.take 3)[k.1]'hk_lt1 = sFn ⟨k.1, by omega⟩ := by simp [s]
          have h3_get : ([3, 3, 3] : List ℕ)[k.1]'hk_lt2 = 3 := by fin_cases k <;> rfl
          have heq : (s.take 3)[k.1]'hk_lt1 = ([3, 3, 3] : List ℕ)[k.1]'hk_lt2 := by
            simp only [htake3]
          rw [hk_get, h3_get] at heq; exact heq
        let h3 : Fin 3 → Fin a → ℤ := fun k => h ⟨k.1, by omega⟩
        have hh3_rels : ∀ k : Fin 3, h3 k ∈ ternaryRels v := fun k => (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1
        have hh3_li : LinearIndependent ℚ (fun k : Fin 3 => vecQ (h3 k)) :=
          hh_li.comp (fun k : Fin 3 => (⟨k.1, by omega⟩ : Fin r))
            (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
        have hT3 := (riesz_T3_bound h3a hv_pos hv_inj hh3_rels hh3_wt hh3_li hδ0).1
        let V3 := Submodule.span ℚ (Set.range fun k : Fin 3 => vecQ (h3 k))
        let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
        let O3 := T3.filter fun x => Odd (l1Weight x)
        let E3 := T3.filter fun x => x ≠ 0 ∧ Even (l1Weight x)
        have hO3_sub : O3 ⊆ O := fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
        have hE3_sub : E3 ⊆ E := fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
        let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
        have hO_split : ∑ x ∈ O, wfn (l1Weight x) = (∑ x ∈ O3, wfn (l1Weight x)) + ∑ x ∈ O \ O3, wfn (l1Weight x) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hO3_sub]
        have hE_ge : ∑ x ∈ E3, wfn (l1Weight x) ≤ ∑ x ∈ E, wfn (l1Weight x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hE3_sub (fun _ _ _ => by dsimp only [wfn]; positivity)
        have hO_sdiff_gt : δ < (5 / 8 : ℝ) * δ + 7 / 4 + ∑ x ∈ O \ O3, wfn (l1Weight x) := by
          change δ < (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) at hriesz
          linarith
        -- Unpack `checkAbelB333`
        unfold checkAbelB333 at habelB
        simp only [hlen_s] at habelB
        set ws := (List.range ((nOdd - 1) / 2)).map (fun i => 2 * i + 3)
        set allLPos := ws.all fun w => let jw := (s.filter (· ≤ w)).length; decide (jw ≤ 3) || decide (0 < Ls.getD jw 0)
        by_cases hallL : allLPos = false
        · simp [hallL] at habelB
        have hallLT : allLPos = true := Bool.eq_true_of_not_eq_false hallL
        simp only [hallLT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at habelB
        let MdB : ℕ → ℕ := fun w =>
          let jw := (s.filter (· ≤ w)).length
          if jw ≤ 3 then 0 else let L := Ls.getD jw 0
          let tot := match lookupV3Cap wCerts w with | some cap => cap | none => countOddSpecCone (s.take jw) L w T p
          tot - 6
        -- Show `6 ≤ (O3.filter (l1Weight · ≤ w)).card` for all `3 ≤ w` via `{±h 0, ±h 1, ±h 2}`!
        have hO3_ge6 : ∀ w, 3 ≤ w → 6 ≤ (O3.filter fun x => l1Weight x ≤ w).card := fun w hw3 => by
          let six : Finset (Fin a → ℤ) := {h3 0, -h3 0, h3 1, -h3 1, h3 2, -h3 2}
          have hneg_mem : ∀ k : Fin 3, -h3 k ∈ O3 ∧ l1Weight (-h3 k) = 3 := fun k => by
            have hwt_neg : l1Weight (-h3 k) = 3 := by
              rw [show l1Weight (-h3 k) = l1Weight (h3 k) from by unfold l1Weight; simp [Int.natAbs_neg], hh3_wt k]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨fun i => ?_, ?_⟩, ?_⟩, by rw [hwt_neg]; exact ⟨1, by omega⟩⟩, hwt_neg⟩
            · rcases (mem_ternaryRels.mp (hh3_rels k)).1 i with h' | h' | h' <;> simp [h']
            · have ho := (mem_ternaryRels.mp (hh3_rels k)).2
              have hs : ∑ i : Fin a, (-h3 k) i * (v i : ℤ) = -(∑ i : Fin a, h3 k i * (v i : ℤ)) := by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
              rw [hs, ho, neg_zero]
            · have hvec : vecQ (-h3 k) = -vecQ (h3 k) := by funext i; simp [vecQ]
              rw [hvec]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨k, rfl⟩)
          have hpos_mem : ∀ k : Fin 3, h3 k ∈ O3 ∧ l1Weight (h3 k) = 3 := fun k =>
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hh3_rels k, Submodule.subset_span ⟨k, rfl⟩⟩, by rw [hh3_wt k]; exact ⟨1, by omega⟩⟩, hh3_wt k⟩
          have hsub6 : six ⊆ O3.filter fun x => l1Weight x ≤ w := by
            intro x hx
            simp only [six, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨(hpos_mem 0).1, by rw [(hpos_mem 0).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hneg_mem 0).1, by rw [(hneg_mem 0).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hpos_mem 1).1, by rw [(hpos_mem 1).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hneg_mem 1).1, by rw [(hneg_mem 1).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hpos_mem 2).1, by rw [(hpos_mem 2).2]; exact hw3⟩
            · exact Finset.mem_filter.mpr ⟨(hneg_mem 2).1, by rw [(hneg_mem 2).2]; exact hw3⟩
          have hne_pm : ∀ (k1 k2 : Fin 3) (s1 s2 : ℤ), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
              (k1 ≠ k2 ∨ s1 ≠ s2) → s1 • h3 k1 ≠ s2 • h3 k2 := fun k1 k2 s1 s2 hs1 hs2 hdiff heq => by
            let c : Fin 3 → ℚ := fun k => (if k = k1 then (s1 : ℚ) else 0) - (if k = k2 then (s2 : ℚ) else 0)
            have hcomb : ∑ k : Fin 3, c k • vecQ (h3 k) = 0 := by
              funext t; have ht : (s1 • h3 k1) t = (s2 • h3 k2) t := congrFun heq t
              simp only [Pi.smul_apply, smul_eq_mul] at ht
              have htQ : (s1 : ℚ) * (h3 k1 t : ℚ) = (s2 : ℚ) * (h3 k2 t : ℚ) := by exact_mod_cast ht
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, c, sub_mul, Finset.sum_sub_distrib]
              rw [Finset.sum_eq_single k1 (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
                  Finset.sum_eq_single k2 (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
              simp [htQ]
            have hc0 := Fintype.linearIndependent_iff.mp hh3_li c hcomb k1
            rcases hdiff with hkne | hsne
            · simp only [c, ↓reduceIte, hkne, sub_zero] at hc0
              rcases hs1 with rfl | rfl <;> norm_num at hc0
            · by_cases hkeq : k1 = k2
              · subst hkeq
                simp only [c, ↓reduceIte] at hc0
                rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> first | exact absurd rfl hsne | norm_num at hc0
              · simp only [c, ↓reduceIte, hkeq, sub_zero] at hc0
                rcases hs1 with rfl | rfl <;> norm_num at hc0
          have hcard6 : six.card = 6 := by
            have h1 : ∀ a b : Fin 3, a ≠ b → h3 a ≠ h3 b ∧ h3 a ≠ -h3 b ∧ -h3 a ≠ h3 b ∧ -h3 a ≠ -h3 b := fun a b hab =>
              ⟨by simpa using hne_pm a b 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl hab),
               by simpa using hne_pm a b 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl hab),
               by simpa using hne_pm a b (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl hab),
               by simpa using hne_pm a b (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl hab)⟩
            have h2 : ∀ a : Fin 3, h3 a ≠ -h3 a := fun a => by simpa using hne_pm a a 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr (by omega))
            have h01 := h1 0 1 (by decide); have h02 := h1 0 2 (by decide); have h12 := h1 1 2 (by decide)
            simp [six, Finset.card_insert_of_notMem, h01.1, h01.2.1, h01.2.2.1, h01.2.2.2,
              h02.1, h02.2.1, h02.2.2.1, h02.2.2.2, h12.1, h12.2.1, h12.2.2.1, h12.2.2.2, h2 0, h2 1, h2 2]
          exact hcard6 ▸ Finset.card_le_card hsub6
        have hcapB : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → ((O \ O3).filter fun x => l1Weight x ≤ w).card ≤ MdB w := fun w hw1 hw2 hw3 => by
          dsimp only [MdB]; set jw := (s.filter (· ≤ w)).length
          by_cases hj3 : jw ≤ 3
          · simp only [hj3, ↓reduceIte]
            have hemp : (O \ O3).filter (fun x => l1Weight x ≤ w) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
              have hx_sdiff := (Finset.mem_filter.mp hx).1
              have hxO := (Finset.mem_sdiff.mp hx_sdiff).1
              have hxnO3 := (Finset.mem_sdiff.mp hx_sdiff).2
              have hsp := hprefix_span w x hxO (Finset.mem_filter.mp hx).2
              have hxV3 : vecQ x ∈ V3 := by
                rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
                obtain ⟨c, hc⟩ := hsp
                refine ⟨fun k => if hk : k.1 < jw then c ⟨k.1, hk⟩ else 0, ?_⟩
                rw [← hc, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 3 => k.1 < jw)]
                have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => ¬ k.1 < jw),
                    (if hk : k.1 < jw then c ⟨k.1, hk⟩ else 0) • vecQ (h3 k) = 0 :=
                  Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
                rw [h0, add_zero]
                refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin jw))
                  (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
                  (fun b _ => ⟨⟨b.1, by have hb2 := b.2; dsimp only [jw, s] at hj3 hb2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
                  (fun k hk => by simp [(Finset.mem_filter.mp hk).2, h3])
              exact hxnO3 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, hxV3⟩, (Finset.mem_filter.mp hxO).2⟩)
            rw [hemp]; simp
          simp only [hj3, ↓reduceIte]
          have hw_in_ws : w ∈ ws := by
            obtain ⟨t, ht⟩ := hw1; refine List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩
          have hL_pos : 0 < Ls.getD jw 0 := by
            have hall := List.all_eq_true.mp hallLT w hw_in_ws
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
            exact hall.resolve_left hj3
          have hsdiff_card : ((O \ O3).filter fun x => l1Weight x ≤ w).card ≤ (O.filter fun x => l1Weight x ≤ w).card - 6 :=
            card_sdiff_filter_le O O3 (fun x => l1Weight x ≤ w) hO3_sub (hO3_ge6 w hw2)
          refine le_trans hsdiff_card (Nat.sub_le_sub_right ?_ 6)
          obtain ⟨Cset, hcard, _, _, hs'_pos, hs'_mono, hnorm_hjf, hjf_liR, hratio, hCprops⟩ :=
            h_extract_d1 hd_eq1 w (O.filter fun x => l1Weight x ≤ w) (fun x hx => ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) (by omega) hL_pos
          have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
          have htake_eq : s.take jw = List.ofFn (fun k : Fin jw => sFn ⟨k.1, by omega⟩) := by
            apply List.ext_getElem (by simp [s, hjw_le]); intro i hi1 hi2; simp [s]
          cases hcap_opt : lookupV3Cap wCerts w with
          | none =>
            rw [htake_eq, hcard]
            exact countOddSpecCone_ge_card (by omega) _ _ hs'_pos hs'_mono hnorm_hjf hjf_liR hL_pos (by omega) hp_posN hratio Cset hCprops
          | some cap =>
            rw [hcard]
            obtain ⟨cert, hcert_mem⟩ := lookupV3Cap_mem hcap_opt
            have hwc_entry := List.all_eq_true.mp hwc (w, cap, cert) hcert_mem
            dsimp only at hwc_entry
            have hgetL_eq : Ls.getD jw 0 = r6EigL jw p T := by
              dsimp only [Ls]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
              have hj0 : jw ≠ 0 := by omega
              simp [hj0]
            rw [← hgetL_eq, htake_eq] at hwc_entry
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwc_entry
            obtain ⟨hM_pd, hM_diag, hM_det, hM_quad⟩ := normGram_posDef_det_quad _ _ hs'_pos hnorm_hjf hjf_liR
            exact checkV3Cert_sound hp_posN hL_pos hs'_pos hwc_entry.2 hM_pd hM_diag (by rw [hM_det]; exact hratio)
              (fun c hc => (hCprops c hc).1) (fun c hc => by rw [hM_quad c]; exact (hCprops c hc).2.2.2)
              (fun c hc => (hCprops c hc).2.1) (fun c hc => (hCprops c hc).2.2.1)
              (fun c hc => Or.inr (fischerSupportOk_sound _ _ hs'_pos hnorm_hjf hp_posN (by omega) hratio c (hCprops c hc).2.2.2))
        have hleB := r6AbelSum_le_riesz_333 hnOdd_ge3 hnOdd_odd hdNum hdDen hδ (O \ O3)
          (fun x hx => hO_wt x (Finset.mem_sdiff.mp hx).1) MdB hcapB (by simp only [nOdd, Ls, MdB] at habelB ⊢; exact habelB)
        linarith

/-- Public wrapper of the (copied, private) cumulative `K`-count bound `card_K_le_cumKBound_sc`. -/
theorem card_K_le_cumKBound_v5 {a r : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (K : Finset (Fin a → ℤ))
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (w : ℕ) :
    (K.filter fun x => l1Weight x ≤ w).card ≤
      cumKBound a (List.ofFn fun k => l1Weight (h k)) w :=
  card_K_le_cumKBound_sc hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniq w

end LonelyRunner.RelationCapsSpecConeV5
