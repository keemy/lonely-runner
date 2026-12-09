module

public import FastGenum
public import LonelyRunner.Sieve.FastGenumSOS
public import LonelyRunner.Sieve.FastGenumCore
public import LonelyRunner.Sieve.FastGenumBareiss
public import LonelyRunner.Sieve.RelationCapsCore

@[expose] public section

/-!
# Soundness of `FastGenum` §4–§5: `𝔽₂`-Coset Riesz Pruning & Exact Leaf Checkers

This module proves:
- **§4 (`F2Inv`, `f2Inv_init`, `f2CandRieszOk_necessary`, `f2PushAndCheck_necessary`):**
  Complete soundness of `FastGenum`'s `𝔽₂`-coset Riesz pruning (`f2Reduce`, `maxRemRiesz`,
  `f2CandRieszOk`, `f2PushAndCheck`), reusing `RelationCapsCore.universal_support_dedup_riesz_le`
  and `exists_saturated_basis_with_index`.
- **§5 (`verifyPivotInvInt64_spec`, `checkTernarySpanFast_necessary`, `verifySaturationWitness_spec`,
  `checkSaturationLt_spec`, `evalLeaf_sound`):**
  Complete soundness of all leaf/prefix checkers in `FastGenum.lean`, including zero `Int64`
  overflow and full connection to `FastGenumSOS.not_hasLR_of_matchesAnyOrbit`.

All theorems in this module use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.FastGenumSound

open scoped BigOperators Matrix
open LonelyRunner LonelyRunner.FastGenum LonelyRunner.FastGenumCore LonelyRunner.FastGenumSOS LonelyRunner.WeightedRounding

/-! ## §4A. `UInt32` ↔ `Finset (Fin a)` / `(Fin a → ZMod 2)` Bridges & `hyperplaneOddWtCap` -/

/-- Convert a `UInt32` bitmask into a subset of `Fin a`. -/
def maskToFinset (a : ℕ) (m : UInt32) : Finset (Fin a) :=
  Finset.univ.filter fun c : Fin a => bitAt32 m c.1 = true

/-- Convert a `UInt32` bitmask into an `𝔽₂`-vector `Fin a → ZMod 2`. -/
def maskToF2 (a : ℕ) (m : UInt32) : Fin a → ZMod 2 :=
  fun c => if bitAt32 m c.1 then 1 else 0

lemma maskToFinset_card {a : ℕ} (ha : a ≤ 20) {m : UInt32} (hhi : ∀ c ≥ a, bitAt32 m c = false) :
    (maskToFinset a m).card = (popcount32 m).toNat :=
  (popcount32_toNat_fin m (by omega) hhi).symm

lemma maskToFinset_inj {a : ℕ} {m1 m2 : UInt32}
    (h1 : ∀ c ≥ a, bitAt32 m1 c = false) (h2 : ∀ c ≥ a, bitAt32 m2 c = false)
    (heq : maskToFinset a m1 = maskToFinset a m2) : m1 = m2 := by
  rw [uint32_eq_iff_bitAt32]
  intro c _
  by_cases hca : c < a
  · have hm : (⟨c, hca⟩ : Fin a) ∈ maskToFinset a m1 ↔ (⟨c, hca⟩ : Fin a) ∈ maskToFinset a m2 := by rw [heq]
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    cases hb1 : bitAt32 m1 c <;> cases hb2 : bitAt32 m2 c <;> simp [hb1, hb2] at hm ⊢
  · rw [h1 c (by omega), h2 c (by omega)]

lemma maskToF2_xor (a : ℕ) (m1 m2 : UInt32) :
    maskToF2 a (m1 ^^^ m2) = maskToF2 a m1 + maskToF2 a m2 := by
  funext c
  simp only [maskToF2, Pi.add_apply, bitAt32_xor]
  cases bitAt32 m1 c.1 <;> cases bitAt32 m2 c.1 <;> decide

lemma maskToF2_zero (a : ℕ) : maskToF2 a 0 = 0 := by
  funext c; simp [maskToF2, bitAt32_zero]

lemma maskToF2_inj {a : ℕ} {m1 m2 : UInt32}
    (h1 : ∀ c ≥ a, bitAt32 m1 c = false) (h2 : ∀ c ≥ a, bitAt32 m2 c = false)
    (heq : maskToF2 a m1 = maskToF2 a m2) : m1 = m2 := by
  apply maskToFinset_inj h1 h2
  ext c; simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hc := congrFun heq c; dsimp only [maskToF2] at hc
  cases hb1 : bitAt32 m1 c.1 <;> cases hb2 : bitAt32 m2 c.1 <;> simp [hb1, hb2] at hc ⊢

lemma maskToFinset_bitRow_supp {a : ℕ} {br : BitRow} (hbr : ValidBitRow a br) :
    maskToFinset a br.supp = supp (br.vecFin a) := by
  ext c
  unfold maskToFinset supp BitRow.supp BitRow.vecFin
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, bitAt32_or]
  rw [hbr.vec_eq_zero_iff c.1]
  cases bitAt32 br.pos c.1 <;> cases bitAt32 br.neg c.1 <;> simp

lemma maskToF2_bitRow_supp {a : ℕ} {br : BitRow} (hbr : ValidBitRow a br) (sg : Fin a → ℤ)
    (hsg : ∀ c, sg c = 1 ∨ sg c = -1) :
    maskToF2 a br.supp = fun c : Fin a => ((sg c * br.vec c.1 : ℤ) : ZMod 2) := by
  funext c
  simp only [maskToF2, BitRow.supp, bitAt32_or]
  rcases hsg c with hs | hs <;> cases hp : bitAt32 br.pos c.1 <;> cases hn : bitAt32 br.neg c.1
  all_goals first
    | (have hv := hbr.pos_neg_disj c.1 ⟨hp, hn⟩; exact hv.elim)
    | (simp [BitRow.vec, hs, hp, hn])

lemma popcount32_xor_parity {a : ℕ} (ha : a ≤ 20) {m1 m2 : UInt32}
    (h1 : ∀ c ≥ a, bitAt32 m1 c = false) (h2 : ∀ c ≥ a, bitAt32 m2 c = false) :
    (popcount32 (m1 ^^^ m2)).toNat % 2 = ((popcount32 m1).toNat + (popcount32 m2).toNat) % 2 := by
  have hhi : ∀ c ≥ a, bitAt32 (m1 ^^^ m2) c = false := fun c hc => by
    rw [bitAt32_xor, h1 c hc, h2 c hc]; rfl
  rw [← maskToFinset_card ha hhi, ← maskToFinset_card ha h1, ← maskToFinset_card ha h2]
  have hsum : ∀ (S : Finset (Fin a)), (S.card : ZMod 2) = ∑ c : Fin a, if c ∈ S then (1 : ZMod 2) else 0 := fun S => by
    simp
  have hmod : (((maskToFinset a (m1 ^^^ m2)).card : ℕ) : ZMod 2) =
      (((maskToFinset a m1).card + (maskToFinset a m2).card : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, hsum, hsum, hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, bitAt32_xor]
    cases bitAt32 m1 c.1 <;> cases bitAt32 m2 c.1 <;> decide
  have h1' : (maskToFinset a (m1 ^^^ m2)).card % 2 = ((maskToFinset a (m1 ^^^ m2)).card : ZMod 2).val :=
    (ZMod.val_natCast 2 _).symm
  have h2' : ((maskToFinset a m1).card + (maskToFinset a m2).card) % 2 =
      (((maskToFinset a m1).card + (maskToFinset a m2).card : ℕ) : ZMod 2).val :=
    (ZMod.val_natCast 2 _).symm
  rw [h1', h2', hmod]

/-- Exact equality `FastGenum.chooseNat n k = Nat.choose n k` for all `n, k ≤ 20`. -/
lemma chooseNat_eq_choose : ∀ n ≤ 20, ∀ k ≤ 20, FastGenum.chooseNat n k = Nat.choose n k := by
  intro n _ k _
  unfold FastGenum.chooseNat
  split_ifs with hgt
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · set k' := min k (n - k)
    have hgo : ∀ (i : ℕ), i ≤ k' → FastGenum.chooseNat.go n k' i (n.choose i) = n.choose k' := by
      intro i
      induction hrem : k' - i generalizing i with
      | zero =>
        intro hi
        have hie : i = k' := by omega
        subst hie
        rw [FastGenum.chooseNat.go]; simp
      | succ d ih =>
        intro hi
        rw [FastGenum.chooseNat.go]
        simp only [ge_iff_le, show ¬(k' ≤ i) by omega, ↓reduceIte]
        have hstep : n.choose i * (n - i) / (i + 1) = n.choose (i + 1) := by
          have h := Nat.choose_succ_right_eq n i
          rw [mul_comm (n.choose (i + 1)) (i + 1)] at h
          rw [← h, Nat.mul_div_cancel_left _ (Nat.succ_pos i)]
        rw [hstep]
        exact ih (i + 1) (by omega) (by omega)
    have hres := hgo 0 (Nat.zero_le k')
    rw [Nat.choose_zero_right] at hres
    rw [hres]
    dsimp only [k']
    by_cases hle : k ≤ n - k
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

lemma codim1Sum_eq {a w k : ℕ} (ha : a ≤ 20) (hw : w ≤ 20) (hk : k ≤ a) :
    FastGenum.codim1Sum a w k =
      ∑ i ∈ Finset.range (min k w / 2 + 1), Nat.choose k (2 * i) * Nat.choose (a - k) (w - 2 * i) := by
  unfold FastGenum.codim1Sum
  have hdo : (Id.run do
      let lim := min k w / 2
      let mut s := 0
      for i in [0 : lim + 1] do
        s := s + FastGenum.chooseNat k (2 * i) * FastGenum.chooseNat (a - k) (w - 2 * i)
      return s) =
      Id.run (forIn [0 : min k w / 2 + 1] 0 fun i s =>
        pure (ForInStep.yield (s + FastGenum.chooseNat k (2 * i) * FastGenum.chooseNat (a - k) (w - 2 * i)))) := by
    dsimp only [Id.run, pure, bind]
  rw [hdo, forIn_range_foldl]
  have hmap : (List.range (min k w / 2 + 1 - 0)).map (· + 0) = List.range (min k w / 2 + 1) := by simp
  rw [hmap]
  have hfold : ∀ (m : ℕ) (acc : ℕ), m ≤ min k w / 2 + 1 →
      (List.range m).foldl (fun s i => s + FastGenum.chooseNat k (2 * i) * FastGenum.chooseNat (a - k) (w - 2 * i)) acc =
        acc + ∑ i ∈ Finset.range m, Nat.choose k (2 * i) * Nat.choose (a - k) (w - 2 * i) := by
    intro m
    induction m with
    | zero => intro acc _; simp
    | succ m ih =>
      intro acc hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih acc (by omega),
        Finset.sum_range_succ, Nat.add_assoc]
      congr 1; congr 1
      rw [chooseNat_eq_choose k (by omega) (2 * m) (by omega),
          chooseNat_eq_choose (a - k) (by omega) (w - 2 * m) (by omega)]
  simpa using hfold (min k w / 2 + 1) 0 le_rfl

lemma maxWtCodim1_ge {a w k : ℕ} (ha : a ≤ 20) (hw : w ≤ a) (hk1 : 1 ≤ k) (hka : k < a) :
    FastGenum.codim1Sum a w k ≤ FastGenum.maxWtCodim1 a w := by
  unfold FastGenum.maxWtCodim1
  have hcond : (a <= 1 || w > a) = false := by
    have h1 : decide (a ≤ 1) = false := decide_eq_false (by omega)
    have h2 : decide (w > a) = false := decide_eq_false (by omega)
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  have hdo : (Id.run do
      let mut best := 0
      for i in [0 : a - 1] do
        let s := FastGenum.codim1Sum a w (i + 1)
        if s > best then best := s
      return best) =
      Id.run (forIn [0 : a - 1] 0 fun i best =>
        pure (ForInStep.yield (max best (FastGenum.codim1Sum a w (i + 1))))) := by
    dsimp only [Id.run, pure, bind]
    congr 1; funext i best
    by_cases hgt : FastGenum.codim1Sum a w (i + 1) > best
    · simp [hgt, Nat.max_eq_right (le_of_lt hgt)]
    · simp [hgt, Nat.max_eq_left (le_of_not_gt hgt)]
  rw [hdo, forIn_range_foldl]
  have hmap : (List.range (a - 1 - 0)).map (· + 0) = List.range (a - 1) := by simp
  rw [hmap]
  have hfold_ge : ∀ (xs : List ℕ) (init : ℕ), init ≤ xs.foldl (fun b i => max b (FastGenum.codim1Sum a w (i + 1))) init ∧
      ∀ i ∈ xs, FastGenum.codim1Sum a w (i + 1) ≤ xs.foldl (fun b j => max b (FastGenum.codim1Sum a w (j + 1))) init := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons x rest ih =>
      intro init
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (FastGenum.codim1Sum a w (x + 1)))
      refine ⟨le_trans (le_max_left _ _) h1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact le_trans (le_max_right _ _) h1
      · exact h2 i hmem
  have hmem : k - 1 ∈ List.range (a - 1) := List.mem_range.mpr (by omega)
  have hle := (hfold_ge (List.range (a - 1)) 0).2 (k - 1) hmem
  rwa [show k - 1 + 1 = k by omega] at hle

set_option maxHeartbeats 800000 in
/-- **Hyperplane Odd-Weight Cap for Any Subset of `Kperp^⊥` (`card_supps_le_fg_hyperplaneOddWtCap`):**
Given `h : Fin r → Fin a → ℤ` linearly independent orthogonal to `v` (`1 ≤ r < a ≤ 20`),
any `Finset (Finset (Fin a))` of `u`-element subsets (`u` odd, `u ≤ a`) that are all orthogonal
mod 2 to `Kperp = (span_{𝔽₂}(b_sat mod 2))^⊥` (which includes BOTH `K.image supp` AND every
odd-weight element of `span_{𝔽₂}(supp(h_0), ..., supp(h_{ell-1}))`!) has cardinality
`≤ FastGenum.hyperplaneOddWtCap a (a - r) u`! -/
theorem card_supps_le_fg_hyperplaneOddWtCap {a r u : ℕ} {v : Fin a → ℕ}
    {h : Fin r → Fin a → ℤ}
    (ha20 : a ≤ 20) (hr1 : 1 ≤ r) (hra : r < a) (hu_odd : Odd u) (hua : u ≤ a)
    (_hh_li : LinearIndependent ℚ (fun k : Fin r => vecQ (h k)))
    (_hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0)
    (Sset : Finset (Finset (Fin a)))
    (hS_card : ∀ S ∈ Sset, S.card = u)
    (hS_orth : ∃ b : Fin r → Fin a → ℤ,
      (∀ x : Fin a → ℤ, vecQ x ∈ Submodule.span ℚ (Set.range fun k => vecQ (h k)) →
        ∃ c : Fin r → ℤ, x = ∑ k : Fin r, c k • b k) ∧
      ∀ S ∈ Sset, ∀ w : Fin a → ZMod 2,
        (∀ k : Fin r, ∑ i : Fin a, w i * (b k i : ZMod 2) = 0) →
        ∑ i ∈ S, w i = 0) :
    Sset.card ≤ FastGenum.hyperplaneOddWtCap a (a - r) u := by
  classical
  rcases hS_orth with ⟨b, _, horth_S⟩
  unfold FastGenum.hyperplaneOddWtCap
  have hcond_f : (u > a || u % 2 == 0) = false := by
    have h1 : decide (u > a) = false := decide_eq_false (by omega)
    have h2 : (u % 2 == 0) = false := beq_false_of_ne (by obtain ⟨m, hm⟩ := hu_odd; omega)
    simp [h1, h2]
  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
  have hcod_ne : (a - r == 0) = false := beq_false_of_ne (by omega)
  simp only [hcod_ne, Bool.false_eq_true, ↓reduceIte]
  have hb0_eq : FastGenum.chooseNat a u = Nat.choose a u := chooseNat_eq_choose a ha20 u (by omega)
  rw [hb0_eq]
  set b0 := Nat.choose a u
  set b1 := min (FastGenum.maxWtCodim1 a u) b0
  have hS_sub : Sset ⊆ (Finset.univ : Finset (Fin a)).powersetCard u := fun S hS =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card S hS⟩
  by_cases hemp : Sset = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨S0, hS0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
  -- Build `L : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)` and `Kperp = ker L`!
  let L : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun w k => ∑ i : Fin a, w i * (b k i : ZMod 2)
      map_add' := fun w1 w2 => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by ext k; simp [mul_assoc, Finset.mul_sum] }
  let Kperp : Submodule (ZMod 2) (Fin a → ZMod 2) := LinearMap.ker L
  set C := Module.finrank (ZMod 2) Kperp
  have hC_ge : a - r ≤ C := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 2) (Fin a → ZMod 2) = a := by simp
    have hrng : Module.finrank (ZMod 2) (LinearMap.range L) ≤ r := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    have hCeq : C = Module.finrank (ZMod 2) (LinearMap.ker L) := rfl
    omega
  have hC_pos : 1 ≤ C := by omega
  let U : Finset (Fin a → ZMod 2) := Finset.univ.filter fun w => w ∈ Kperp
  have hU_card : U.card = 2 ^ C := by
    have h1 : U.card = Fintype.card Kperp := (Fintype.card_subtype _).symm
    rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := Kperp)]; simp [C]
  have h0_U : (0 : Fin a → ZMod 2) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Kperp.zero_mem⟩
  have hU_er : (U.erase 0).card = 2 ^ C - 1 := by rw [Finset.card_erase_of_mem h0_U, hU_card]
  have horth_U : ∀ S ∈ Sset, ∀ w ∈ U, ∑ i ∈ S, w i = 0 := fun S hS w hw =>
    horth_S S hS w (fun k => congrFun (LinearMap.mem_ker.mp (Finset.mem_filter.mp hw).2) k)
  have h1_not_U : (fun _ : Fin a => (1 : ZMod 2)) ∉ U := by
    intro h1U
    have h0 := horth_U S0 hS0 (fun _ => 1) h1U
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hS_card S0 hS0] at h0
    obtain ⟨m, rfl⟩ := hu_odd
    push_cast at h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add] at h0
    exact one_ne_zero h0
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let AllU := (Finset.univ : Finset (Fin a)).powersetCard u
  -- Card of `AllU.filter (Even (S ∩ T).card)` equals `FastGenum.codim1Sum a u T.card`!
  have hcard_even_inter : ∀ T : Finset (Fin a),
      (AllU.filter fun S => Even (S ∩ T).card).card = FastGenum.codim1Sum a u T.card := by
    intro T
    have hTle : T.card ≤ a := by simpa using Finset.card_le_univ T
    rw [codim1Sum_eq ha20 (by omega) hTle]
    let A := AllU.filter fun S => Even (S ∩ T).card
    let fib : ℕ → Finset (Finset (Fin a)) := fun i => A.filter fun S => (S ∩ T).card = 2 * i
    have hpart : A = (Finset.range (min T.card u / 2 + 1)).biUnion fib := by
      ext S; simp only [A, fib, AllU, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hSu, ⟨m, hm⟩⟩
        have h1 : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        have h2 : (S ∩ T).card ≤ u := hSu ▸ Finset.card_le_card Finset.inter_subset_left
        exact ⟨m, by omega, ⟨hSu, ⟨m, hm⟩⟩, by omega⟩
      · rintro ⟨_, _, ⟨hSu, hEv⟩, _⟩; exact ⟨hSu, hEv⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (min T.card u / 2 + 1) : Set ℕ) fib := by
      intro i _ j _ hij; change Disjoint (fib i) (fib j)
      rw [Finset.disjoint_left]; intro S h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
    have hfib : ∀ i ∈ Finset.range (min T.card u / 2 + 1),
        (fib i).card = Nat.choose T.card (2 * i) * Nat.choose (a - T.card) (u - 2 * i) := by
      intro i hi
      have hi_le : 2 * i ≤ u := by have := Finset.mem_range.mp hi; omega
      let B := T.powersetCard (2 * i) ×ˢ (Finset.univ \ T).powersetCard (u - 2 * i)
      have hcardB : B.card = Nat.choose T.card (2 * i) * Nat.choose (a - T.card) (u - 2 * i) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
      rw [← hcardB]
      have hsplit_u : ∀ S : Finset (Fin a), (S ∩ T) ∪ (S \ T) = S := fun S => by ext x; simp
      refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
      · intro S hS
        have hSA := (Finset.mem_filter.mp hS).1; have hSt := (Finset.mem_filter.mp hS).2
        have hSu := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSA).1).2
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_right, hSt⟩, ⟨fun x hx => by
          rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ x, hx.2⟩, ?_⟩⟩
        have hd : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hsum := Finset.card_union_of_disjoint hd
        rw [hsplit_u S, hSu, hSt] at hsum; dsimp only; omega
      · intro S1 _ S2 _ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        rw [← hsplit_u S1, ← hsplit_u S2, h1, h2]
      · rintro ⟨P, Q⟩ hPQ
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hPQ
        rcases hPQ with ⟨⟨hPT, hPc⟩, ⟨hQT, hQc⟩⟩
        have hd : Disjoint P Q := Finset.disjoint_left.mpr fun x hP hQ => (Finset.mem_sdiff.mp (hQT hQ)).2 (hPT hP)
        have hint : (P ∪ Q) ∩ T = P := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hT⟩ => h.elim id fun hQ => absurd hT (Finset.mem_sdiff.mp (hQT hQ)).2, fun hP => ⟨Or.inl hP, hPT hP⟩⟩
        have hsd : (P ∪ Q) \ T = Q := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hT⟩ => h.elim (fun hP => absurd (hPT hP) hT) id, fun hQ => ⟨Or.inr hQ, (Finset.mem_sdiff.mp (hQT hQ)).2⟩⟩
        refine ⟨P ∪ Q, ?_, Prod.ext hint hsd⟩
        simp only [fib, A, AllU, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨⟨by rw [Finset.card_union_of_disjoint hd, hPc, hQc]; omega, by rw [hint, hPc]; exact ⟨i, by omega⟩⟩, by rw [hint, hPc]⟩
    change A.card = _
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib]
  have hH_le_b1 : ∀ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card ≤ b1 := by
    intro w hw
    have hwU := (Finset.mem_erase.mp hw).2; have hw0 := (Finset.mem_erase.mp hw).1
    have hw1 : w ≠ fun _ => 1 := fun heq => h1_not_U (heq ▸ hwU)
    let Tw := Finset.univ.filter fun i : Fin a => w i ≠ 0
    have hk1 : 1 ≤ Tw.card := by
      have : ∃ i, w i ≠ 0 := by by_contra hno; push Not at hno; exact hw0 (funext hno)
      rcases this with ⟨i, hi⟩; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hka : Tw.card < a := by
      have : ∃ i, w i = 0 := by
        by_contra hno; push Not at hno; apply hw1; funext i
        rcases hz2 (w i) with h0 | h1; exact absurd h0 (hno i); exact h1
      rcases this with ⟨i, hi⟩
      have hss : Tw ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by
          have him : i ∈ Tw := heq.symm ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp him).2 hi⟩
      simpa using Finset.card_lt_card hss
    have heq_fil : (AllU.filter fun S => ∑ i ∈ S, w i = 0) = AllU.filter fun S => Even (S ∩ Tw).card := by
      ext S; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hS, hcond⟩ <;> refine ⟨hS, ?_⟩
      · have hsum_eq : ∑ i ∈ S, w i = ((S ∩ Tw).card : ZMod 2) := by
          have h1 : ∑ i ∈ S, w i = ∑ i ∈ S ∩ Tw, (1 : ZMod 2) := by
            rw [← Finset.sum_subset Finset.inter_subset_left]
            · refine Finset.sum_congr rfl fun i hi => by
                rcases hz2 (w i) with h0 | h1
                · exact absurd h0 (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
                · exact h1
            · intro i hi hnot; by_contra hne0
              exact hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩)
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_eq, ZMod.natCast_eq_zero_iff] at hcond; exact even_iff_two_dvd.mpr hcond
      · have hsum_eq : ∑ i ∈ S, w i = ((S ∩ Tw).card : ZMod 2) := by
          have h1 : ∑ i ∈ S, w i = ∑ i ∈ S ∩ Tw, (1 : ZMod 2) := by
            rw [← Finset.sum_subset Finset.inter_subset_left]
            · refine Finset.sum_congr rfl fun i hi => by
                rcases hz2 (w i) with h0 | h1
                · exact absurd h0 (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
                · exact h1
            · intro i hi hnot; by_contra hne0
              exact hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩)
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_eq, ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp hcond
    refine le_min ?_ (by simpa [AllU, b0] using Finset.card_le_card (Finset.filter_subset _ AllU))
    rw [heq_fil, hcard_even_inter Tw]
    exact maxWtCodim1_ge ha20 hua hk1 hka
  have hS_le_b1 : Sset.card ≤ b1 := by
    have hUne : (U.erase 0).Nonempty := Finset.card_pos.mp (by
      rw [hU_er]; have : 2 ≤ 2 ^ C := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hC_pos); omega)
    obtain ⟨w, hw⟩ := hUne
    have hsub : Sset ⊆ AllU.filter fun S => ∑ i ∈ S, w i = 0 := fun S hS =>
      Finset.mem_filter.mpr ⟨hS_sub hS, horth_U S hS w (Finset.mem_erase.mp hw).2⟩
    exact le_trans (Finset.card_le_card hsub) (hH_le_b1 w hw)
  -- Double-count `P = {(w, S) ∈ (U.erase 0) ×ˢ AllU | ∑_{i ∈ S} w i = 0}`!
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
      _ = (2 ^ C - 1) * b1 := by rw [Finset.sum_const, smul_eq_mul, hU_er]
  have hP_lower : Sset.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ P.card := by
    have h1 : P.card = ∑ S ∈ AllU, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      have hbi : P = AllU.biUnion fun S => ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).image (fun w => (w, S)) := by
        ext ⟨w, S⟩; simp [P]; tauto
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun S _ => Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
      · intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.snd heq).symm
    rw [h1]
    have hfiber : ∀ S ∈ AllU, (if S ∈ Sset then 2 ^ C - 1 else 2 ^ (C - 1) - 1) ≤
        ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      intro S _
      by_cases hSm : S ∈ Sset
      · simp only [hSm, ↓reduceIte]
        have heq : (U.erase 0).filter (fun w => ∑ i ∈ S, w i = 0) = U.erase 0 :=
          Finset.filter_true_of_mem fun w hw => horth_U S hSm w (Finset.mem_erase.mp hw).2
        rw [heq, hU_er]
      · simp only [hSm, ↓reduceIte]
        -- `w ↦ ∑_{i ∈ S} w i` is a linear functional `Kperp → ZMod 2`, so its kernel has finrank `≥ C - 1`!
        let φ : Kperp →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun w => ∑ i ∈ S, w.1 i
            map_add' := fun x y => by simp [Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [Finset.mul_sum] }
        have hker_ge : C - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
          have hrk := LinearMap.finrank_range_add_finrank_ker φ
          have hr1' : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 := by
            simpa using Submodule.finrank_le (LinearMap.range φ)
          omega
        have hker_card : 2 ^ (C - 1) ≤ (U.filter fun w => ∑ i ∈ S, w i = 0).card := by
          have hbij : (U.filter fun w => ∑ i ∈ S, w i = 0).card = Fintype.card (LinearMap.ker φ) := by
            rw [Fintype.card_subtype]
            refine Finset.card_bij
              (fun w hw => (⟨w, (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2⟩ : Kperp))
              (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hw).2⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩,
                LinearMap.mem_ker.mp (Finset.mem_filter.mp hx).2⟩, Subtype.ext rfl⟩)
          rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker φ)]
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hker_ge
        have h0_mem : (0 : Fin a → ZMod 2) ∈ U.filter (fun w => ∑ i ∈ S, w i = 0) :=
          Finset.mem_filter.mpr ⟨h0_U, by simp⟩
        have her : ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0) =
            (U.filter fun w => ∑ i ∈ S, w i = 0).erase 0 := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [her, Finset.card_erase_of_mem h0_mem]; omega
    have hpow2 : 2 ^ C = 2 * 2 ^ (C - 1) := by
      conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
    calc Sset.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0
        = ∑ S ∈ AllU, (if S ∈ Sset then 2 ^ C - 1 else 2 ^ (C - 1) - 1) := by
          have hAll_card : AllU.card = b0 := by simp [AllU, b0]
          have hpart : ∀ S ∈ AllU, (if S ∈ Sset then 2 ^ C - 1 else 2 ^ (C - 1) - 1) =
              (2 ^ (C - 1) - 1) + (if S ∈ Sset then 2 ^ (C - 1) else 0) := fun S _ => by
            split_ifs
            · have : 1 ≤ 2 ^ (C - 1) := Nat.one_le_pow _ _ (by omega); omega
            · omega
          rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hAll_card,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub, Finset.sum_const, smul_eq_mul]
          ring
      _ ≤ ∑ S ∈ AllU, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := Finset.sum_le_sum hfiber
  -- Now compare `c = min (a - r) 20 = a - r ≤ C`!
  have hc_eq : min (a - r) 20 = a - r := Nat.min_eq_left (by omega)
  rw [hc_eq]
  have hp1 : (1 <<< (a - r) : ℕ) = 2 ^ (a - r) := by rw [Nat.shiftLeft_eq, one_mul]
  have hp2 : (1 <<< (a - r - 1) : ℕ) = 2 ^ (a - r - 1) := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hp1, hp2]
  refine le_min hS_le_b1 ?_
  -- From `hP_lower` and `hP_upper`: `Sset.card * 2^(C-1) ≤ (2^C - 1) * b1 - (2^(C-1) - 1) * b0`
  -- Divide by `2^(C-1)` and use monotonicity in `C ≥ a - r` (`(2^c - 1)*b1 - (2^(c-1) - 1)*b0` / `2^(c-1)` decreases as `c` grows because `b1 ≤ b0`)!
  have hkey_C : Sset.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ (2 ^ C - 1) * b1 := le_trans hP_lower hP_upper
  have h2C : 2 ^ C = 2 * 2 ^ (C - 1) := by conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
  have h2c : 2 ^ (a - r) = 2 * 2 ^ (a - r - 1) := by conv_lhs => rw [show a - r = (a - r - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_le : 2 ^ (a - r - 1) ≤ 2 ^ (C - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos_c : 0 < 2 ^ (a - r - 1) := Nat.pow_pos (by omega)
  have hpos_C : 0 < 2 ^ (C - 1) := Nat.pow_pos (by omega)
  have hb1_le_b0 : b1 ≤ b0 := min_le_right _ _
  -- Rewrite in exact `ℕ` arithmetic: `Sset.card * 2^(a-r-1) + (2^(a-r-1) - 1) * b0 ≤ (2^(a-r) - 1) * b1`!
  -- Multiply by `2^(C-1)` and compare:
  -- `(Sset.card * 2^(C-1)) * 2^(a-r-1) ≤ ((2*2^(C-1) - 1)*b1 - (2^(C-1) - 1)*b0) * 2^(a-r-1)`
  -- `≤ ((2*2^(a-r-1) - 1)*b1 - (2^(a-r-1) - 1)*b0) * 2^(C-1)` because `b0 - b1 ≥ 0` and `2^(a-r-1) ≤ 2^(C-1)`!
  have hkey_c : Sset.card * 2 ^ (a - r - 1) + (2 ^ (a - r - 1) - 1) * b0 ≤ (2 ^ (a - r) - 1) * b1 := by
    have hmul1 : (Sset.card * 2 ^ (a - r - 1) + (2 ^ (a - r - 1) - 1) * b0) * 2 ^ (C - 1) ≤
        ((2 ^ (a - r) - 1) * b1) * 2 ^ (C - 1) := by
      have h1 := Nat.mul_le_mul_right (2 ^ (a - r - 1)) hkey_C
      -- In `ℤ` this is 1 line of `nlinarith`!
      zify [hpos_c, hpos_C, show 1 ≤ 2 ^ C by omega, show 1 ≤ 2 ^ (a - r) by omega,
            show 1 ≤ 2 ^ (C - 1) by omega, show 1 ≤ 2 ^ (a - r - 1) by omega] at h1 h2C h2c hpow_le hb1_le_b0 ⊢
      rw [h2C] at h1
      rw [h2c]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb1_le_b0) (sub_nonneg.mpr hpow_le)]
    exact Nat.le_of_mul_le_mul_right hmul1 hpos_C
  exact (Nat.le_div_iff_mul_le hpos_c).mpr (by omega)

/-! ### Exact Codimension-2 & Codimension-3 Subspace Odd-Weight Caps (`subspaceOddWtCap`) -/

private lemma natFold_max_ge (n : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    init ≤ Nat.fold n (fun i _ acc => max acc (f i)) init ∧
    ∀ i < n, f i ≤ Nat.fold n (fun i _ acc => max acc (f i)) init := by
  induction n with
  | zero => exact ⟨by simp [Nat.fold_zero], fun _ hi => by omega⟩
  | succ n ih =>
    rw [Nat.fold_succ]
    refine ⟨le_trans ih.1 (le_max_left _ _), fun i hi => ?_⟩
    by_cases heq : i = n
    · subst heq; exact le_max_right _ _
    · exact le_trans (ih.2 i (by omega)) (le_max_left _ _)

private lemma xorDpStepEntry_eq {w p cp x u : ℕ} (hcp : cp ≤ 20) (dp : Array ℕ) :
    FastGenum.xorDpStepEntry w p cp dp x u =
      ∑ t ∈ Finset.range (min cp u + 1),
        Nat.choose cp t * dp[(if t % 2 = 0 then x else x ^^^ p) * (w + 1) + (u - t)]! := by
  unfold FastGenum.xorDpStepEntry
  set lim := min cp u
  have hgo : ∀ (k t acc : ℕ), t + k = lim + 1 →
      FastGenum.xorDpStepEntry.go p cp dp x u (w + 1) lim t acc =
        acc + ∑ j ∈ Finset.range k,
          Nat.choose cp (t + j) *
            dp[(if (t + j) % 2 = 0 then x else x ^^^ p) * (w + 1) + (u - (t + j))]! := by
    intro k
    induction k with
    | zero =>
      intro t acc ht
      unfold FastGenum.xorDpStepEntry.go
      have hgt : t > lim := by omega
      simp [hgt]
    | succ k ih =>
      intro t acc ht
      unfold FastGenum.xorDpStepEntry.go
      have hng : ¬ (t > lim) := by omega
      simp only [hng, ↓reduceIte]
      rw [ih (t + 1) _ (by omega), Finset.sum_range_succ']
      have hch : FastGenum.chooseNat cp t = Nat.choose cp t :=
        chooseNat_eq_choose cp hcp t (by omega)
      have hcond : (if (t % 2 == 0) = true then x else x ^^^ p) = (if t % 2 = 0 then x else x ^^^ p) := by
        simp [beq_iff_eq]
      rw [hch, hcond]
      have hsum : ∑ j ∈ Finset.range k,
          Nat.choose cp (t + 1 + j) *
            dp[(if (t + 1 + j) % 2 = 0 then x else x ^^^ p) * (w + 1) + (u - (t + 1 + j))]! =
        ∑ j ∈ Finset.range k,
          Nat.choose cp (t + (j + 1)) *
            dp[(if (t + (j + 1)) % 2 = 0 then x else x ^^^ p) * (w + 1) + (u - (t + (j + 1)))]! := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show t + 1 + j = t + (j + 1) by omega]
      rw [hsum]; simp only [Nat.add_zero]; omega
  simpa using hgo (lim + 1) 0 0 (by omega)

private lemma xorDpStep_size {m w p cp : ℕ} {dp : Array ℕ} (hsz : dp.size = m * (w + 1)) :
    (FastGenum.xorDpStep m w p cp dp).size = m * (w + 1) := by
  unfold FastGenum.xorDpStep
  split_ifs
  · exact hsz
  · simp

private lemma xorDpStep_get {m w p cp x u : ℕ} {dp : Array ℕ}
    (hcp : cp ≤ 20) (hx : x < m) (hu : u ≤ w) (_hsz : dp.size = m * (w + 1)) :
    (FastGenum.xorDpStep m w p cp dp)[x * (w + 1) + u]! =
      ∑ t ∈ Finset.range (min cp u + 1),
        Nat.choose cp t * dp[(if t % 2 = 0 then x else x ^^^ p) * (w + 1) + (u - t)]! := by
  unfold FastGenum.xorDpStep
  by_cases hcp0 : cp = 0
  · subst hcp0; simp
  · have hbeq : (cp == 0) = false := beq_false_of_ne hcp0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hidx_lt : x * (w + 1) + u < m * (w + 1) := by nlinarith
    rw [getElem!_pos _ _ (by simp [hidx_lt]), Array.getElem_ofFn]
    have hdiv : (x * (w + 1) + u) / (w + 1) = x := by
      rw [Nat.mul_comm x (w + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (x * (w + 1) + u) % (w + 1) = u := by
      rw [Nat.mul_comm x (w + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    exact xorDpStepEntry_eq hcp dp

private def maskSeqCodim (cs : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => if cs p > 0 then maskSeqCodim cs p ||| (1 <<< p) else maskSeqCodim cs p

private def dpSeqCodim (m w : ℕ) (cs : ℕ → ℕ) (dp0 : Array ℕ) : ℕ → Array ℕ
  | 0 => dp0
  | p + 1 => FastGenum.xorDpStep m w p (cs p) (dpSeqCodim m w cs dp0 p)

private lemma maskSeqCodim_bit {cs : ℕ → ℕ} :
    ∀ k p, p < k → cs p > 0 → (((maskSeqCodim cs k) >>> p) &&& 1) = 1 := by
  have hbit_eq : ∀ n p : ℕ, ((n >>> p) &&& 1) = (n.testBit p).toNat := fun n p => by
    rw [Nat.testBit, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (n >>> p) with h | h <;> simp [h]
  intro k
  induction k with
  | zero => intro p hp; omega
  | succ k ih =>
    intro p hp hpos
    unfold maskSeqCodim
    by_cases hpk : p = k
    · subst hpk
      simp only [hpos, ↓reduceIte]
      rw [hbit_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp
    · have hlt : p < k := by omega
      have hih := ih p hlt hpos
      split_ifs
      · rw [hbit_eq] at hih ⊢
        have hbt : (maskSeqCodim cs k).testBit p = true := by
          cases hb : (maskSeqCodim cs k).testBit p <;> simp_all
        rw [Nat.testBit_or, hbt]; rfl
      · exact hih

private lemma maxWtCodimRec_ge {d m w : ℕ} (cs : ℕ → ℕ) (dp0 : Array ℕ)
    (haff : FastGenum.affRankFull d (maskSeqCodim cs m) = true) :
    ∀ k, 1 ≤ k → k ≤ m →
      FastGenum.xorDpStepEntry w (m - 1) (cs (m - 1)) (dpSeqCodim m w cs dp0 (m - 1)) 0 w ≤
        FastGenum.maxWtCodimRec d m w k (∑ p ∈ Finset.Ico (m - k) m, cs p)
          (maskSeqCodim cs (m - k)) (dpSeqCodim m w cs dp0 (m - k)) := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _ hm
      unfold FastGenum.maxWtCodimRec
      have hIco : Finset.Ico (m - 1) m = {m - 1} := by
        ext q; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hIco, Finset.sum_singleton]
      have hmk : (if cs (m - 1) > 0 then maskSeqCodim cs (m - 1) ||| 1 <<< (m - 1) else maskSeqCodim cs (m - 1)) =
          maskSeqCodim cs m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega]; unfold maskSeqCodim; rfl
      dsimp only
      rw [hmk, haff]; simp
    | succ k' =>
      intro _ hm
      unfold FastGenum.maxWtCodimRec
      set p := m - (k' + 2)
      set rem := ∑ q ∈ Finset.Ico p m, cs q
      have hp_lt : p < m := by omega
      have hrem_split : rem = cs p + ∑ q ∈ Finset.Ico (p + 1) m, cs q := by
        dsimp only [rem]
        rw [← Finset.sum_insert (a := p) (s := Finset.Ico (p + 1) m) (by simp)]
        congr 1; ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hcp_le : cs p ≤ rem := by omega
      have hrem_sub : rem - cs p = ∑ q ∈ Finset.Ico (m - (k' + 1)) m, cs q := by
        rw [show m - (k' + 1) = p + 1 by omega]; omega
      have hfold := (natFold_max_ge (rem + 1) (fun cp =>
        let mask' := if cp > 0 then maskSeqCodim cs p ||| 1 <<< p else maskSeqCodim cs p
        let dp' := FastGenum.xorDpStep m w p cp (dpSeqCodim m w cs dp0 p)
        FastGenum.maxWtCodimRec d m w (k' + 1) (rem - cp) mask' dp') 0).2 (cs p) (by omega)
      refine le_trans ?_ hfold
      have hmk : (if cs p > 0 then maskSeqCodim cs p ||| 1 <<< p else maskSeqCodim cs p) =
          maskSeqCodim cs (m - (k' + 1)) := by
        rw [show m - (k' + 1) = p + 1 by omega]; rfl
      have hdp : FastGenum.xorDpStep m w p (cs p) (dpSeqCodim m w cs dp0 p) =
          dpSeqCodim m w cs dp0 (m - (k' + 1)) := by
        rw [show m - (k' + 1) = p + 1 by omega]; rfl
      dsimp only
      rw [hrem_sub, hmk, hdp]
      exact ih (by omega) (by omega)

private lemma affRankFull_of_forall {d mask : ℕ}
    (h : ∀ c, 1 ≤ c → c < 2 ^ (d + 1) →
      ∃ p < 2 ^ d, ((mask >>> p) &&& 1) = 1 ∧ FastGenum.pop4Parity (((p <<< 1) ||| 1) &&& c) = true) :
    FastGenum.affRankFull d mask = true := by
  unfold FastGenum.affRankFull
  have hm : (1 <<< d : ℕ) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
  have hnC : (1 <<< (d + 1) : ℕ) - 1 = 2 ^ (d + 1) - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  dsimp only
  rw [hm, hnC]
  have hhit : ∀ (c k : ℕ), (∃ p < k, ((mask >>> p) &&& 1) = 1 ∧ FastGenum.pop4Parity (((p <<< 1) ||| 1) &&& c) = true) →
      FastGenum.affRankFull.checkC.hasHit mask c k = true := by
    intro c k
    induction k with
    | zero => rintro ⟨p, hp, _⟩; omega
    | succ k ih =>
      rintro ⟨p, hp, h1, h2⟩
      unfold FastGenum.affRankFull.checkC.hasHit
      by_cases hpk : p = k
      · subst hpk; simp [h1, h2]
      · split_ifs
        · rfl
        · exact ih ⟨p, by omega, h1, h2⟩
  have hchk : ∀ c, c < 2 ^ (d + 1) → FastGenum.affRankFull.checkC mask (2 ^ d) c = true := by
    intro c
    induction c with
    | zero => intro _; unfold FastGenum.affRankFull.checkC; rfl
    | succ c ih =>
      intro hc
      unfold FastGenum.affRankFull.checkC
      have hhi : FastGenum.affRankFull.checkC.hasHit mask (c + 1) (2 ^ d) = true :=
        hhit (c + 1) (2 ^ d) (h (c + 1) (by omega) hc)
      simp only [hhi, ↓reduceIte]
      exact ih (by omega)
  have hpos : 0 < 2 ^ (d + 1) := Nat.pow_pos (by omega)
  exact hchk (2 ^ (d + 1) - 1) (by omega)

private lemma pop4Parity_eq_zmod2 {d p c : ℕ} (hd : d = 2 ∨ d = 3) (hp : p < 2 ^ d) (hc : c < 2 ^ (d + 1)) :
    FastGenum.pop4Parity (((p <<< 1) ||| 1) &&& c) =
      decide (((if c.testBit 0 then (1 : ZMod 2) else 0) +
        ∑ b : Fin d, if p.testBit b.1 && c.testBit (b.1 + 1) then (1 : ZMod 2) else 0) = 1) := by
  rcases hd with rfl | rfl
  · have hdec : ∀ (p : Fin 4) (c : Fin 8),
        FastGenum.pop4Parity (((p.1 <<< 1) ||| 1) &&& c.1) =
          decide (((if c.1.testBit 0 then (1 : ZMod 2) else 0) +
            ∑ b : Fin 2, if p.1.testBit b.1 && c.1.testBit (b.1 + 1) then (1 : ZMod 2) else 0) = 1) := by
      decide
    exact hdec ⟨p, hp⟩ ⟨c, hc⟩
  · have hdec : ∀ (p : Fin 8) (c : Fin 16),
        FastGenum.pop4Parity (((p.1 <<< 1) ||| 1) &&& c.1) =
          decide (((if c.1.testBit 0 then (1 : ZMod 2) else 0) +
            ∑ b : Fin 3, if p.1.testBit b.1 && c.1.testBit (b.1 + 1) then (1 : ZMod 2) else 0) = 1) := by
      decide
    exact hdec ⟨p, hp⟩ ⟨c, hc⟩

set_option maxHeartbeats 800000 in
/-- **Unified Codimension-`d` (`d ∈ {2, 3}`) Subspace Odd-Weight Cap (`card_supps_le_fg_maxWtCodimD`):**
Given `Sset ⊆ AllU` orthogonal mod 2 to `Kperp` of dimension `≥ d` with `1 ∉ Kperp`,
`Sset.card ≤ FastGenum.maxWtCodimD d a u`. -/
theorem card_supps_le_fg_maxWtCodimD {d a r u : ℕ}
    (hd : d = 2 ∨ d = 3) (ha20 : a ≤ 20) (had : d < a) (hcod : d ≤ a - r)
    (hu_odd : Odd u) (hua : u ≤ a)
    (Sset : Finset (Finset (Fin a)))
    (hS_card : ∀ S ∈ Sset, S.card = u)
    (hS_orth : ∃ b : Fin r → Fin a → ℤ,
      ∀ S ∈ Sset, ∀ w : Fin a → ZMod 2,
        (∀ k : Fin r, ∑ i : Fin a, w i * (b k i : ZMod 2) = 0) →
        ∑ i ∈ S, w i = 0) :
    Sset.card ≤ FastGenum.maxWtCodimD d a u := by
  classical
  rcases hS_orth with ⟨b, horth_S⟩
  by_cases hemp : Sset = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨S0, hS0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
  let L : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun w k => ∑ i : Fin a, w i * (b k i : ZMod 2)
      map_add' := fun w1 w2 => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by ext k; simp [mul_assoc, Finset.mul_sum] }
  let Kperp : Submodule (ZMod 2) (Fin a → ZMod 2) := LinearMap.ker L
  set C := Module.finrank (ZMod 2) Kperp
  have hC_ge : d ≤ C := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 2) (Fin a → ZMod 2) = a := by simp
    have hrng : Module.finrank (ZMod 2) (LinearMap.range L) ≤ r := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    have hCeq : C = Module.finrank (ZMod 2) (LinearMap.ker L) := rfl
    omega
  have horth_K : ∀ S ∈ Sset, ∀ w ∈ Kperp, ∑ i ∈ S, w i = 0 := fun S hS w hw =>
    horth_S S hS w (fun k => congrFun (LinearMap.mem_ker.mp hw) k)
  have h1_not_K : (fun _ : Fin a => (1 : ZMod 2)) ∉ Kperp := by
    intro h1K
    have h0 := horth_K S0 hS0 (fun _ => 1) h1K
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hS_card S0 hS0] at h0
    obtain ⟨m, rfl⟩ := hu_odd
    push_cast at h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add] at h0
    exact one_ne_zero h0
  -- Extract `d` linearly independent vectors `ws : Fin d → Fin a → ZMod 2` in `Kperp`!
  let bas := Module.finBasis (ZMod 2) Kperp
  let ws : Fin d → Fin a → ZMod 2 := fun j => (bas ⟨j.1, by omega⟩).1
  have hws_mem : ∀ j : Fin d, ws j ∈ Kperp := fun j => (bas ⟨j.1, by omega⟩).2
  have hws_li : LinearIndependent (ZMod 2) ws := by
    have h1 : LinearIndependent (ZMod 2) (fun j : Fin d => bas ⟨j.1, by omega⟩) :=
      bas.linearIndependent.comp (fun j : Fin d => (⟨j.1, by omega⟩ : Fin C))
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    exact h1.map' (Submodule.subtype Kperp) (Submodule.ker_subtype Kperp)
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  set m := 2 ^ d
  -- Bit-encoding of a `Fin d → ZMod 2` vector as a natural number `< 2 ^ d`.
  let encode : (Fin d → ZMod 2) → ℕ := fun v => ∑ j : Fin d, if v j = 1 then 2 ^ j.1 else 0
  have henc_lt : ∀ v, encode v < m := by
    intro v
    have hsub : encode v ≤ ∑ j : Fin d, 2 ^ j.1 :=
      Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
    have hgeom : ∑ j : Fin d, 2 ^ j.1 = 2 ^ d - 1 := by
      rcases hd with rfl | rfl <;> decide
    have hpos : 0 < 2 ^ d := Nat.pow_pos (by omega)
    omega
  have henc_bit : ∀ (v : Fin d → ZMod 2) (j : Fin d), (encode v).testBit j.1 = decide (v j = 1) := by
    intro v j
    rcases hd with rfl | rfl
    · have h0 := hz2 (v 0); have h1 := hz2 (v 1)
      fin_cases j <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp [encode, Fin.sum_univ_two, h0, h1] <;> decide
    · have h0 := hz2 (v 0); have h1 := hz2 (v 1); have h2 := hz2 (v 2)
      fin_cases j <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp [encode, Fin.sum_univ_three, h0, h1, h2] <;> decide
  have henc_xor : ∀ v1 v2 : Fin d → ZMod 2, encode (v1 + v2) = encode v1 ^^^ encode v2 := by
    intro v1 v2
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor]
    by_cases hk : k < d
    · rw [henc_bit (v1 + v2) ⟨k, hk⟩, henc_bit v1 ⟨k, hk⟩, henc_bit v2 ⟨k, hk⟩]
      have h1 := hz2 (v1 ⟨k, hk⟩); have h2 := hz2 (v2 ⟨k, hk⟩)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [Pi.add_apply, h1, h2]
    · have hlt1 : encode (v1 + v2) < 2 ^ k := lt_of_lt_of_le (henc_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
      have hlt2 : encode v1 < 2 ^ k := lt_of_lt_of_le (henc_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
      have hlt3 : encode v2 < 2 ^ k := lt_of_lt_of_le (henc_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlt3]; rfl
  have henc_zero : encode 0 = 0 := by simp [encode]
  have henc_eq_zero : ∀ v, encode v = 0 ↔ v = 0 := by
    intro v; constructor
    · intro h0; ext j
      have hb := henc_bit v j; rw [h0] at hb
      rcases hz2 (v j) with h | h
      · exact h
      · simp [h] at hb
    · rintro rfl; exact henc_zero
  let label : Fin a → ℕ := fun i => encode (fun j => ws j i)
  let xorLabel : Finset (Fin a) → ℕ := fun S => encode (fun j => ∑ i ∈ S, ws j i)
  let B : ℕ → Finset (Fin a) := fun p => Finset.univ.filter fun i => label i = p
  let U : ℕ → Finset (Fin a) := fun k => Finset.univ.filter fun i => label i < k
  let cs : ℕ → ℕ := fun p => (B p).card
  have hcs_le : ∀ p, cs p ≤ 20 := fun p => le_trans (by simpa using Finset.card_le_univ (B p)) ha20
  have hxor_union : ∀ S1 S2 : Finset (Fin a), Disjoint S1 S2 →
      xorLabel (S1 ∪ S2) = xorLabel S1 ^^^ xorLabel S2 := by
    intro S1 S2 hd12
    have hvec : (fun j : Fin d => ∑ i ∈ S1 ∪ S2, ws j i) =
        (fun j => ∑ i ∈ S1, ws j i) + (fun j => ∑ i ∈ S2, ws j i) := by
      ext j; simp [Finset.sum_union hd12]
    dsimp only [xorLabel]; rw [hvec, henc_xor]
  have hxor_sub_B : ∀ (p : ℕ) (S : Finset (Fin a)), S ⊆ B p →
      xorLabel S = if S.card % 2 = 0 then 0 else p := by
    intro p S hSB
    by_cases hSe : S = ∅
    · subst hSe; simp [xorLabel, encode]
    · obtain ⟨i0, hi0⟩ := Finset.ne_empty_iff_nonempty.mp hSe
      have hi0p : label i0 = p := (Finset.mem_filter.mp (hSB hi0)).2
      have hsame : ∀ i ∈ S, ∀ j : Fin d, ws j i = ws j i0 := by
        intro i hi j
        have hip : label i = p := (Finset.mem_filter.mp (hSB hi)).2
        have hb1 := henc_bit (fun j => ws j i) j
        have hb2 := henc_bit (fun j => ws j i0) j
        change (label i).testBit j.1 = _ at hb1
        change (label i0).testBit j.1 = _ at hb2
        rw [hip, ← hi0p, hb2] at hb1
        rcases hz2 (ws j i) with h1 | h1 <;> rcases hz2 (ws j i0) with h2 | h2 <;> simp_all
      have hsum_S : (fun j : Fin d => ∑ i ∈ S, ws j i) =
          if S.card % 2 = 0 then 0 else (fun j => ws j i0) := by
        ext j
        rw [Finset.sum_congr rfl fun i hi => hsame i hi j, Finset.sum_const, nsmul_eq_mul]
        have hmod : (S.card : ZMod 2) = if S.card % 2 = 0 then 0 else 1 := by
          rw [← Nat.div_add_mod S.card 2]; push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
          rcases Nat.mod_two_eq_zero_or_one S.card with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hmod]; split_ifs <;> simp
      dsimp only [xorLabel]; rw [hsum_S]
      split_ifs
      · exact henc_zero
      · exact hi0p
  -- DP invariant over `k = 0..m`
  let dp0 : Array ℕ := (Array.replicate (m * (u + 1)) 0).set! 0 1
  have hdp_inv : ∀ k ≤ m,
      (dpSeqCodim m u cs dp0 k).size = m * (u + 1) ∧
      ∀ x < m, ∀ t ≤ u,
        (dpSeqCodim m u cs dp0 k)[x * (u + 1) + t]! =
          (((U k).powersetCard t).filter fun S => xorLabel S = x).card := by
    intro k
    induction k with
    | zero =>
      intro _
      have hsz0 : dp0.size = m * (u + 1) := by simp [dp0]
      have hpos_m : 0 < m * (u + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      refine ⟨hsz0, fun x hx t ht => ?_⟩
      change dp0[x * (u + 1) + t]! = _
      have hU0 : U 0 = ∅ := by ext i; simp [U]
      rw [hU0]
      by_cases h0 : x = 0 ∧ t = 0
      · rcases h0 with ⟨rfl, rfl⟩
        have hget : dp0[0]! = 1 := by
          simp [dp0, Array.set!_eq_setIfInBounds, hpos_m]
        have hxor0 : xorLabel ∅ = 0 := by simp [xorLabel, encode]
        rw [show 0 * (u + 1) + 0 = 0 by omega, hget]; symm
        have hfil : ({∅} : Finset (Finset (Fin a))).filter (fun S => xorLabel S = 0) = {∅} :=
          Finset.filter_true_of_mem (by simp [hxor0])
        simpa [Finset.powersetCard_zero] using congrArg Finset.card hfil
      · have hne0 : x * (u + 1) + t ≠ 0 := by
          intro heq; apply h0; constructor
          · by_contra hx0; have : x * (u + 1) ≥ u + 1 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx0); omega
          · omega
        have hlt_m : x * (u + 1) + t < m * (u + 1) := by nlinarith
        have hget : dp0[x * (u + 1) + t]! = 0 := by
          simp [dp0, Array.set!_eq_setIfInBounds, hlt_m, hne0.symm]
        rw [hget]; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS; rw [Finset.mem_powersetCard, Finset.subset_empty] at hS
        rcases hS with ⟨rfl, ht0⟩
        simp only [Finset.card_empty] at ht0
        rw [show xorLabel ∅ = 0 from by simp [xorLabel, encode]]
        intro hx0; exact h0 ⟨hx0.symm, ht0.symm⟩
    | succ k ih =>
      intro hkm
      obtain ⟨hsz_k, hval_k⟩ := ih (by omega)
      refine ⟨xorDpStep_size hsz_k, fun x hx t ht => ?_⟩
      change (FastGenum.xorDpStep m u k (cs k) (dpSeqCodim m u cs dp0 k))[x * (u + 1) + t]! = _
      rw [xorDpStep_get (hcs_le k) hx ht hsz_k]
      -- Partition `((U (k + 1)).powersetCard t).filter (xorLabel = x)` by `j = (S ∩ B k).card`!
      let A := ((U (k + 1)).powersetCard t).filter fun S => xorLabel S = x
      let fib : ℕ → Finset (Finset (Fin a)) := fun j => A.filter fun S => (S ∩ B k).card = j
      have hU_union : U (k + 1) = U k ∪ B k := by
        ext i; simp only [U, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hUB_disj : Disjoint (U k) (B k) := Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hpart : A = (Finset.range (min (cs k) t + 1)).biUnion fib := by
        ext S; simp only [A, fib, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hSsub, hScard⟩, hSxor⟩
          have h1 : (S ∩ B k).card ≤ cs k := Finset.card_le_card Finset.inter_subset_right
          have h2 : (S ∩ B k).card ≤ t := hScard ▸ Finset.card_le_card Finset.inter_subset_left
          exact ⟨(S ∩ B k).card, by omega, ⟨⟨hSsub, hScard⟩, hSxor⟩, rfl⟩
        · rintro ⟨_, _, hSA, _⟩; exact hSA
      have hdisj : Set.PairwiseDisjoint (Finset.range (min (cs k) t + 1) : Set ℕ) fib := by
        intro i _ j _ hij; change Disjoint (fib i) (fib j)
        rw [Finset.disjoint_left]; intro S h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hfib : ∀ j ∈ Finset.range (min (cs k) t + 1),
          (fib j).card = Nat.choose (cs k) j *
            (dpSeqCodim m u cs dp0 k)[(if j % 2 = 0 then x else x ^^^ k) * (u + 1) + (t - j)]! := by
        intro j hj
        have hj_le : j ≤ min (cs k) t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hxk_lt : (if j % 2 = 0 then x else x ^^^ k) < m := by
          split_ifs
          · exact hx
          · exact Nat.xor_lt_two_pow hx (by omega)
        rw [hval_k _ hxk_lt (t - j) (by omega)]
        let LHS := (B k).powersetCard j ×ˢ (((U k).powersetCard (t - j)).filter fun S1 =>
          xorLabel S1 = if j % 2 = 0 then x else x ^^^ k)
        have hcardL : LHS.card = Nat.choose (cs k) j *
            (((U k).powersetCard (t - j)).filter fun S1 =>
              xorLabel S1 = if j % 2 = 0 then x else x ^^^ k).card := by
          rw [Finset.card_product, Finset.card_powersetCard]
        rw [← hcardL]
        refine Finset.card_bij (fun S _ => (S ∩ B k, S ∩ U k)) ?_ ?_ ?_
        · intro S hS
          have hSA := (Finset.mem_filter.mp hS).1
          have hSj := (Finset.mem_filter.mp hS).2
          have hSsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSA).1).1
          have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSA).1).2
          have hSxor := (Finset.mem_filter.mp hSA).2
          have hdisj_S : Disjoint (S ∩ U k) (S ∩ B k) :=
            Finset.disjoint_left.mpr fun i h1 h2 =>
              Finset.disjoint_left.mp hUB_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          have hunion_S : (S ∩ U k) ∪ (S ∩ B k) = S := by
            ext i; simp only [Finset.mem_union, Finset.mem_inter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hi; have := hU_union ▸ hSsub hi
              rcases Finset.mem_union.mp this with h1 | h2
              · exact Or.inl ⟨hi, h1⟩
              · exact Or.inr ⟨hi, h2⟩
          have hcard_eq : (S ∩ U k).card = t - j := by
            have := Finset.card_union_of_disjoint hdisj_S; rw [hunion_S, hScard, hSj] at this; omega
          have hxor_eq : xorLabel (S ∩ U k) = if j % 2 = 0 then x else x ^^^ k := by
            have hx2 := hxor_union (S ∩ U k) (S ∩ B k) hdisj_S
            rw [hunion_S, hSxor, hxor_sub_B k (S ∩ B k) Finset.inter_subset_right, hSj] at hx2
            split_ifs at hx2 ⊢
            · simpa using hx2.symm
            · have := congrArg (· ^^^ k) hx2; simpa [Nat.xor_assoc] using this.symm
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.inter_subset_right, hSj⟩, ⟨⟨Finset.inter_subset_right, hcard_eq⟩, hxor_eq⟩⟩
        · intro S1 hS1 S2 hS2 heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          have hu1 : (S1 ∩ U k) ∪ (S1 ∩ B k) = S1 := by
            have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS1).1).1).1
            ext i; simp only [Finset.mem_union, Finset.mem_inter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hi; rcases Finset.mem_union.mp (hU_union ▸ hsub hi) with h | h
              · exact Or.inl ⟨hi, h⟩
              · exact Or.inr ⟨hi, h⟩
          have hu2 : (S2 ∩ U k) ∪ (S2 ∩ B k) = S2 := by
            have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS2).1).1).1
            ext i; simp only [Finset.mem_union, Finset.mem_inter]; constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hi; rcases Finset.mem_union.mp (hU_union ▸ hsub hi) with h | h
              · exact Or.inl ⟨hi, h⟩
              · exact Or.inr ⟨hi, h⟩
          rw [← hu1, ← hu2, h1, h2]
        · rintro ⟨S2, S1⟩ hP
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powersetCard] at hP
          rcases hP with ⟨⟨hS2B, hS2c⟩, ⟨⟨hS1U, hS1c⟩, hS1xor⟩⟩
          have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i h1 h2 =>
            Finset.disjoint_left.mp hUB_disj (hS1U h1) (hS2B h2)
          have hintB : (S1 ∪ S2) ∩ B k = S2 := by
            ext i; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hB⟩ => h.elim (fun h1 => absurd hB (Finset.disjoint_left.mp hUB_disj (hS1U h1))) id,
              fun h2 => ⟨Or.inr h2, hS2B h2⟩⟩
          have hintU : (S1 ∪ S2) ∩ U k = S1 := by
            ext i; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hU⟩ => h.elim id (fun h2 => absurd (hS2B h2) (Finset.disjoint_left.mp hUB_disj hU)),
              fun h1 => ⟨Or.inl h1, hS1U h1⟩⟩
          refine ⟨S1 ∪ S2, ?_, Prod.ext hintB hintU⟩
          simp only [fib, A, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨⟨by rw [hU_union]; exact Finset.union_subset_union hS1U hS2B,
            by rw [Finset.card_union_of_disjoint hd12, hS1c, hS2c]; omega⟩, ?_⟩, by rw [hintB, hS2c]⟩
          rw [hxor_union S1 S2 hd12, hS1xor, hxor_sub_B k S2 hS2B, hS2c]
          split_ifs
          · simp
          · simp
      change _ = A.card
      rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib]
  -- Prove `affRankFull d (maskSeqCodim cs m) = true` from linear independence + `1 ∉ Kperp`!
  have haff : FastGenum.affRankFull d (maskSeqCodim cs m) = true := by
    apply affRankFull_of_forall
    intro c hc1 hclt
    let δ : ZMod 2 := if c.testBit 0 then 1 else 0
    let α : Fin d → ZMod 2 := fun j => if c.testBit (j.1 + 1) then 1 else 0
    let comb : Fin a → ZMod 2 := (∑ j : Fin d, α j • ws j) + δ • (fun _ => 1)
    have hcomb_ne : comb ≠ 0 := by
      intro h0
      by_cases hδ0 : δ = 0
      · have hsum0 : ∑ j : Fin d, α j • ws j = 0 := by simpa [comb, hδ0] using h0
        have hα0 : ∀ j : Fin d, α j = 0 := fun j => (Fintype.linearIndependent_iff.mp hws_li) α hsum0 j
        have hc0 : c = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit]
          by_cases hk0 : k = 0
          · subst hk0; cases hb : c.testBit 0 <;> simp_all [δ]
          · by_cases hkd : k ≤ d
            · have hj := hα0 ⟨k - 1, by omega⟩
              dsimp only [α] at hj
              rw [show k - 1 + 1 = k by omega] at hj
              cases hb : c.testBit k <;> simp_all
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hclt (Nat.pow_le_pow_right (by omega) (by omega)))
        omega
      · have hδ1 : δ = 1 := (hz2 δ).resolve_left hδ0
        have h1eq : (fun _ : Fin a => (1 : ZMod 2)) = ∑ j : Fin d, α j • ws j := by
          ext i
          have hi := congrFun h0 i
          simp only [comb, hδ1, one_smul, Pi.add_apply, Pi.zero_apply] at hi
          have := hz2 ((∑ j : Fin d, α j • ws j) i)
          rcases this with h | h <;> simp_all
        apply h1_not_K; rw [h1eq]
        exact Submodule.sum_mem Kperp fun j _ => Submodule.smul_mem Kperp (α j) (hws_mem j)
    have hex_i : ∃ i : Fin a, comb i = 1 := by
      by_contra hno; push Not at hno; apply hcomb_ne; ext i
      exact (hz2 (comb i)).resolve_right (hno i)
    obtain ⟨i0, hi0⟩ := hex_i
    refine ⟨label i0, henc_lt _, ?_, ?_⟩
    · apply maskSeqCodim_bit m (label i0) (henc_lt _)
      exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, rfl⟩⟩
    · rw [pop4Parity_eq_zmod2 hd (henc_lt _) hclt, decide_eq_true_eq]
      have hterm : ∀ j : Fin d, (if (label i0).testBit j.1 && c.testBit (j.1 + 1) then (1 : ZMod 2) else 0) =
          α j * ws j i0 := fun j => by
        rw [show (label i0).testBit j.1 = decide (ws j i0 = 1) from henc_bit (fun j => ws j i0) j]
        rcases hz2 (ws j i0) with h | h <;> cases hb : c.testBit (j.1 + 1) <;> simp [α, h, hb]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      have hci : comb i0 = (if c.testBit 0 then (1 : ZMod 2) else 0) + ∑ j : Fin d, α j * ws j i0 := by
        simp only [comb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, δ]
        split_ifs <;> ring
      rw [← hci, hi0]
  -- Assemble final inequality!
  have hsum_cs : ∑ p ∈ Finset.Ico (m - m) m, cs p = a := by
    rw [Nat.sub_self]
    have hIco : Finset.Ico 0 m = Finset.range m := by ext p; simp
    rw [hIco]
    have hbi : (Finset.univ : Finset (Fin a)) = (Finset.range m).biUnion B := by
      ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter, true_and, true_iff]
      exact ⟨label i, henc_lt _, rfl⟩
    have hdisjB : Set.PairwiseDisjoint (Finset.range m : Set ℕ) B := by
      intro p _ q _ hpq; change Disjoint (B p) (B q)
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hpq ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisjB] at hcard
    exact hcard.symm
  have hUm : U m = Finset.univ := by
    ext i; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact henc_lt _
  have hS_sub : Sset ⊆ ((U m).powersetCard u).filter fun S => xorLabel S = 0 := by
    intro S hS
    rw [hUm, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hS_card S hS⟩, ?_⟩
    rw [henc_eq_zero]; ext j; exact horth_K S hS (ws j) (hws_mem j)
  have hS_le_dp : Sset.card ≤ (dpSeqCodim m u cs dp0 m)[0 * (u + 1) + u]! := by
    rw [(hdp_inv m le_rfl).2 0 (Nat.pow_pos (by omega)) u le_rfl]
    exact Finset.card_le_card hS_sub
  have hdp_m_eq : (dpSeqCodim m u cs dp0 m)[0 * (u + 1) + u]! =
      FastGenum.xorDpStepEntry u (m - 1) (cs (m - 1)) (dpSeqCodim m u cs dp0 (m - 1)) 0 u := by
    have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
    have hstep : ∀ n, n = (m - 1) + 1 →
        dpSeqCodim m u cs dp0 n = FastGenum.xorDpStep m u (m - 1) (cs (m - 1)) (dpSeqCodim m u cs dp0 (m - 1)) := by
      rintro _ rfl; rfl
    rw [hstep m (by omega),
      xorDpStep_get (hcs_le (m - 1)) (Nat.pow_pos (by omega)) le_rfl (hdp_inv (m - 1) (by omega)).1,
      ← xorDpStepEntry_eq (hcs_le (m - 1))]
  unfold FastGenum.maxWtCodimD
  have hcond : (a <= d || u > a) = false := by
    have h1 : decide (a ≤ d) = false := decide_eq_false (by omega)
    have h2 : decide (u > a) = false := decide_eq_false (by omega)
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  have hm_shift : (1 <<< d : ℕ) = m := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hm_shift]
  have hrec := maxWtCodimRec_ge (d := d) (m := m) (w := u) cs dp0 haff m (Nat.one_le_pow _ _ (by omega)) le_rfl
  rw [hsum_cs, Nat.sub_self] at hrec
  exact le_trans hS_le_dp (by rw [hdp_m_eq]; exact hrec)

/-- **Combined Subspace Odd-Weight Cap (`card_supps_le_fg_subspaceOddWtCap`):**
Strengthens `card_supps_le_fg_hyperplaneOddWtCap` with exact codimension-2 (`a ≤ 20`) and
codimension-3 (`a ≤ 10`) caps matching `FastGenum.subspaceOddWtCap`. -/
theorem card_supps_le_fg_subspaceOddWtCap {a r u : ℕ} {v : Fin a → ℕ}
    {h : Fin r → Fin a → ℤ}
    (ha20 : a ≤ 20) (hr1 : 1 ≤ r) (hra : r < a) (hu_odd : Odd u) (hua : u ≤ a)
    (hh_li : LinearIndependent ℚ (fun k : Fin r => vecQ (h k)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0)
    (Sset : Finset (Finset (Fin a)))
    (hS_card : ∀ S ∈ Sset, S.card = u)
    (hS_orth : ∃ b : Fin r → Fin a → ℤ,
      (∀ x : Fin a → ℤ, vecQ x ∈ Submodule.span ℚ (Set.range fun k => vecQ (h k)) →
        ∃ c : Fin r → ℤ, x = ∑ k : Fin r, c k • b k) ∧
      ∀ S ∈ Sset, ∀ w : Fin a → ZMod 2,
        (∀ k : Fin r, ∑ i : Fin a, w i * (b k i : ZMod 2) = 0) →
        ∑ i ∈ S, w i = 0) :
    Sset.card ≤ FastGenum.subspaceOddWtCap a (a - r) u := by
  have hhyp := card_supps_le_fg_hyperplaneOddWtCap ha20 hr1 hra hu_odd hua hh_li hh_orth Sset hS_card hS_orth
  rcases hS_orth with ⟨b, _, horth⟩
  unfold FastGenum.subspaceOddWtCap
  have hcond_f : (u > a || u % 2 == 0) = false := by
    have h1 : decide (u > a) = false := decide_eq_false (by omega)
    have h2 : (u % 2 == 0) = false := beq_false_of_ne (by obtain ⟨m, hm⟩ := hu_odd; omega)
    simp [h1, h2]
  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h3 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    refine le_min hhyp (le_min ?_ ?_)
    · exact card_supps_le_fg_maxWtCodimD (Or.inl rfl) ha20 (by omega) (by omega) hu_odd hua Sset hS_card ⟨b, horth⟩
    · exact card_supps_le_fg_maxWtCodimD (Or.inr rfl) ha20 (by omega) (by omega) hu_odd hua Sset hS_card ⟨b, horth⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    refine le_min hhyp ?_
    exact card_supps_le_fg_maxWtCodimD (Or.inl rfl) ha20 (by omega) (by omega) hu_odd hua Sset hS_card ⟨b, horth⟩
  · exact hhyp

/-! ## §4B. `f2Reduce`, `maxRemRiesz`, and `F2State` Soundness -/

/-- Exact specification of `f2Reduce`: output differs from input by a vector in `span_{𝔽₂}(ech[0..rank-1])`
and has `0` at every pivot bit `msbIdx32 (ech[i])` (`i < rank`). -/
lemma f2Reduce_spec {a rank : ℕ} (_ha : a ≤ 20) (ech piv : Array UInt32) (m : UInt32)
    (hech_hi : ∀ i < rank, ∀ c ≥ a, bitAt32 ech[i]! c = false)
    (hech_nz : ∀ i < rank, ech[i]! ≠ 0)
    (hpiv : ∀ i < rank, piv[i]! = (1 : UInt32) <<< UInt32.ofNat (msbIdx32 ech[i]!))
    (hdiag : ∀ i j, i < j → j < rank → bitAt32 ech[j]! (msbIdx32 ech[i]!) = false)
    (hm_hi : ∀ c ≥ a, bitAt32 m c = false) :
    let r := f2Reduce m ech piv rank
    (∀ c ≥ a, bitAt32 r c = false) ∧
    (∀ i < rank, bitAt32 r (msbIdx32 ech[i]!) = false) ∧
    (∃ coeff : Fin rank → Bool,
      maskToF2 a r = maskToF2 a m + ∑ i : Fin rank, if coeff i then maskToF2 a ech[i.1]! else 0) := by
  have hgo : ∀ (i : ℕ) (hi : i ≤ rank) (cur : UInt32),
      (∀ c ≥ a, bitAt32 cur c = false) →
      (∀ j < i, bitAt32 cur (msbIdx32 ech[j]!) = false) →
      (∃ coeff : Fin i → Bool,
        maskToF2 a cur = maskToF2 a m + ∑ j : Fin i, if coeff j then maskToF2 a ech[j.1]! else 0) →
      let r := f2Reduce.go ech piv rank i cur
      (∀ c ≥ a, bitAt32 r c = false) ∧
      (∀ j < rank, bitAt32 r (msbIdx32 ech[j]!) = false) ∧
      (∃ coeff : Fin rank → Bool,
        maskToF2 a r = maskToF2 a m + ∑ j : Fin rank, if coeff j then maskToF2 a ech[j.1]! else 0) := by
    intro i
    induction hrem : rank - i generalizing i with
    | zero =>
      intro hi cur hhi hcl hsp
      have hie : i = rank := by omega
      subst hie
      rw [f2Reduce.go]; simp only [ge_iff_le, le_rfl, ↓reduceIte]
      exact ⟨hhi, hcl, hsp⟩
    | succ d ih =>
      intro hi cur hhi hcl ⟨coeff, hcoeff⟩
      have hilt : i < rank := by omega
      rw [f2Reduce.go]; simp only [ge_iff_le, show ¬(rank ≤ i) by omega, ↓reduceIte]
      have hmsb := msbIdx32_spec (hech_nz i hilt)
      have hbit_and : ((cur &&& piv[i]!) != 0) = bitAt32 cur (msbIdx32 ech[i]!) := by
        rw [hpiv i hilt, uint32_and_one_shl_ne_zero hmsb.1]
      let take : Bool := (cur &&& piv[i]!) != 0
      let cur' : UInt32 := if take then cur ^^^ ech[i]! else cur
      apply ih (i + 1) (by omega) (by omega) cur'
      · intro c hc; dsimp only [cur']; split_ifs
        · rw [bitAt32_xor, hhi c hc, hech_hi i hilt c hc]; rfl
        · exact hhi c hc
      · intro j hj
        by_cases hji : j < i
        · dsimp only [cur']; split_ifs
          · rw [bitAt32_xor, hcl j hji, hdiag j i hji hilt]; rfl
          · exact hcl j hji
        · have hje : j = i := by omega
          subst j
          dsimp only [cur', take]
          by_cases hb : bitAt32 cur (msbIdx32 ech[i]!) = true
          · simp only [hbit_and, hb, ↓reduceIte, bitAt32_xor, hmsb.2.1]; rfl
          · have hbf : bitAt32 cur (msbIdx32 ech[i]!) = false := Bool.eq_false_iff.mpr hb
            simp only [hbit_and, hbf, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨fun j => if hj : j.1 < i then coeff ⟨j.1, hj⟩ else take, ?_⟩
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ j : Fin i, if (if hj : j.castSucc.1 < i then coeff ⟨j.castSucc.1, hj⟩ else take) = true
            then maskToF2 a ech[j.castSucc.1]! else 0) =
            ∑ j : Fin i, if coeff j then maskToF2 a ech[j.1]! else 0 :=
          Finset.sum_congr rfl fun j _ => by simp [j.2]
        have h2 : (if (if hj : (Fin.last i).1 < i then coeff ⟨(Fin.last i).1, hj⟩ else take) = true
            then maskToF2 a ech[(Fin.last i).1]! else 0) =
            if take then maskToF2 a ech[i]! else 0 := by simp
        rw [h1, h2, ← add_assoc, ← hcoeff]
        dsimp only [cur']; split_ifs <;> simp [maskToF2_xor]
  unfold f2Reduce
  exact hgo 0 (Nat.zero_le rank) m hm_hi (fun _ h => by omega) ⟨Fin.elim0, by simp⟩

/-- Corollary: `f2Reduce m ech piv rank = 0 ↔ maskToF2 a m ∈ span_{𝔽₂}(ech[0..rank-1])`! -/
lemma f2Reduce_eq_zero_iff {a rank : ℕ} (ha : a ≤ 20) (ech piv : Array UInt32) (m : UInt32)
    (hech_hi : ∀ i < rank, ∀ c ≥ a, bitAt32 ech[i]! c = false)
    (hech_nz : ∀ i < rank, ech[i]! ≠ 0)
    (hpiv : ∀ i < rank, piv[i]! = (1 : UInt32) <<< UInt32.ofNat (msbIdx32 ech[i]!))
    (hdiag : ∀ i j, i < j → j < rank → bitAt32 ech[j]! (msbIdx32 ech[i]!) = false)
    (hm_hi : ∀ c ≥ a, bitAt32 m c = false) :
    f2Reduce m ech piv rank = 0 ↔
      maskToF2 a m ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin rank => maskToF2 a ech[i.1]!) := by
  obtain ⟨hr_hi, hr_cl, ⟨coeff, hr_eq⟩⟩ := f2Reduce_spec ha ech piv m hech_hi hech_nz hpiv hdiag hm_hi
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
    funext c; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x c) with h | h <;> rw [h] <;> decide
  constructor
  · intro hr0
    rw [hr0, maskToF2_zero] at hr_eq
    have hm_eq : maskToF2 a m = ∑ i : Fin rank, (if coeff i then (1 : ZMod 2) else 0) • maskToF2 a ech[i.1]! := by
      have hadd := congrArg (fun z => z + maskToF2 a m) hr_eq.symm
      simp only [zero_add] at hadd
      have hre : maskToF2 a m + (∑ i : Fin rank, if coeff i then maskToF2 a ech[i.1]! else 0) + maskToF2 a m =
          ∑ i : Fin rank, if coeff i then maskToF2 a ech[i.1]! else 0 := by
        rw [add_comm (maskToF2 a m), add_assoc, hchar2, add_zero]
      rw [hre] at hadd
      rw [← hadd]
      refine Finset.sum_congr rfl fun i _ => by cases coeff i <;> simp
    rw [hm_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, hc⟩
    -- Express `maskToF2 a r = ∑ i : Fin rank, d i • maskToF2 a ech[i]`!
    let d : Fin rank → ZMod 2 := fun i => c i + (if coeff i then 1 else 0)
    have hr_lin : maskToF2 a (f2Reduce m ech piv rank) = ∑ i : Fin rank, d i • maskToF2 a ech[i.1]! := by
      rw [hr_eq, ← hc]
      simp only [Finsupp.sum, d]
      have hc_full : (∑ i ∈ c.support, c i • maskToF2 a ech[i.1]!) = ∑ i : Fin rank, c i • maskToF2 a ech[i.1]! :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      rw [hc_full, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [add_smul]; cases coeff i <;> simp
    -- Every `d i = 0` by strong induction on `i` (evaluating at `msbIdx32 ech[i]`!)
    have hd0 : ∀ i : Fin rank, d i = 0 := by
      intro i
      induction hi : i.1 using Nat.strong_induction_on generalizing i with
      | ind k ih =>
        have hmsb := msbIdx32_spec (hech_nz k (by omega))
        have hka : msbIdx32 ech[k]! < a := by
          by_contra hge; have := hech_hi k (by omega) (msbIdx32 ech[k]!) (by omega); rw [hmsb.2.1] at this; exact Bool.false_ne_true this.symm
        let c0 : Fin a := ⟨msbIdx32 ech[k]!, hka⟩
        have hlhs : maskToF2 a (f2Reduce m ech piv rank) c0 = 0 := by
          simp [maskToF2, c0, hr_cl k (by omega)]
        have hrhs : (∑ j : Fin rank, d j • maskToF2 a ech[j.1]!) c0 = d i := by
          rw [Finset.sum_apply, Finset.sum_eq_single i]
          · simp [Pi.smul_apply, maskToF2, c0, hi, hmsb.2.1]
          · intro j _ hji
            by_cases hjk : j.1 < k
            · rw [ih j.1 hjk j rfl, zero_smul, Pi.zero_apply]
            · have hkj : k < j.1 := by have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); omega
              simp [Pi.smul_apply, maskToF2, c0, hdiag k j.1 hkj j.2]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
        rw [hr_lin, hrhs] at hlhs
        exact hlhs
    apply maskToF2_inj hr_hi (fun c _ => bitAt32_zero c)
    rw [hr_lin, maskToF2_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [hd0 i, zero_smul]

/-- Exact `Int64` value of `fInt[u]` (`2 * (dNum + u * dDen) * 2^(a - u)`) and monotonicity. -/
def fIntVal (a dNum dDen u : ℕ) : ℕ :=
  2 * (dNum + u * dDen) * 2 ^ (a - u)

lemma fIntVal_anti {a dNum dDen u1 u2 : ℕ} (h1 : 3 ≤ u1) (h12 : u1 ≤ u2) (hodd : (u2 - u1) % 2 = 0) (hu2 : u2 ≤ a) :
    fIntVal a dNum dDen u2 ≤ fIntVal a dNum dDen u1 := by
  have hstep : ∀ u, 3 ≤ u → u + 2 ≤ a → fIntVal a dNum dDen (u + 2) ≤ fIntVal a dNum dDen u := by
    intro u hu hua
    unfold fIntVal
    have hpow : 2 ^ (a - u) = 4 * 2 ^ (a - (u + 2)) := by
      have : a - u = (a - (u + 2)) + 2 := by omega
      rw [this, pow_add]; ring
    rw [hpow]
    have h1' : 2 * (dNum + (u + 2) * dDen) ≤ 2 * (dNum + u * dDen) * 4 := by nlinarith
    calc 2 * (dNum + (u + 2) * dDen) * 2 ^ (a - (u + 2))
        ≤ (2 * (dNum + u * dDen) * 4) * 2 ^ (a - (u + 2)) := Nat.mul_le_mul_right _ h1'
      _ = 2 * (dNum + u * dDen) * (4 * 2 ^ (a - (u + 2))) := by ring
  obtain ⟨k, hk⟩ : ∃ k, u2 = u1 + 2 * k := ⟨(u2 - u1) / 2, by omega⟩
  subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    exact le_trans (hstep (u1 + 2 * k) (by omega) (by omega)) (ih (by omega) (by omega) (by omega))

set_option maxHeartbeats 800000 in
/-- **Abel-Majorization Soundness of `maxRemRiesz` (`maxRemRiesz_sound`):**
For any remaining odd-support weight distribution `cM : Fin r → ℕ → ℕ` (counts of supports of weight `u`
in layer `m ∈ [startEll, r)`) satisfying:
1. `cM m u = 0` unless `u` is odd, `profile[m] ≤ u ≤ a`,
2. `∀ u, (∑ m ∈ [startEll, r), cM m u) ≤ avail0 u` (`avail0 u = binomA[u] - min binomA[u] usedWt[u]`),
3. `∀ t ∈ [startEll, r], ∑ m ∈ [startEll, t), ∑ u, cM m u ≤ ∑ m ∈ [startEll, t), 2^(m - 1)`,
we have `∑ m ∈ [startEll, r), ∑ u, cM m u * fIntVal a dNum dDen u ≤ (maxRemRiesz ...).toInt` (with zero Int64 overflow)! -/
theorem maxRemRiesz_sound {startEll r a dNum dDen : ℕ}
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (ha20 : a ≤ 20) (hstart1 : 1 ≤ startEll)
    (hdNum : dNum ≤ 20000) (hdDen : dDen ≤ 10000)
    (profile usedWt binomA : Array Nat) (fInt : Array Int64)
    (hprof_sz : profile.size = r)
    (hprof_ok : ∀ i < r, 3 ≤ profile[i]! ∧ profile[i]! ≤ a ∧ profile[i]! % 2 = 1)
    (hprof_mono : ∀ i j, i ≤ j → j < r → profile[i]! ≤ profile[j]!)
    (hfInt_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → (fInt[u]!).toInt = (fIntVal a dNum dDen u : ℤ))
    (cM : ℕ → ℕ → ℕ)
    (hcM_supp : ∀ m u, startEll ≤ m → m < r → cM m u > 0 → profile[m]! ≤ u ∧ u ≤ a ∧ u % 2 = 1)
    (hcM_avail : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 →
      (∑ m ∈ Finset.Ico startEll r, cM m u) ≤ binomA[u]! - min binomA[u]! usedWt[u]!)
    (hcM_cum : ∀ t, startEll ≤ t → t ≤ r →
      (∑ m ∈ Finset.Ico startEll t, ∑ u ∈ Finset.range (a + 1), cM m u) ≤
        ∑ m ∈ Finset.Ico startEll t, 2 ^ (m - 1)) :
    0 ≤ (maxRemRiesz startEll r a profile usedWt binomA fInt).toInt ∧
    ((∑ m ∈ Finset.Ico startEll r, ∑ u ∈ Finset.range (a + 1), cM m u * fIntVal a dNum dDen u : ℕ) : ℤ) ≤
      (maxRemRiesz startEll r a profile usedWt binomA fInt).toInt ∧
    (maxRemRiesz startEll r a profile usedWt binomA fInt).toInt ≤ 64 * 60000000000 := by
  classical
  -- First handle `startEll ≥ r`: both sides are 0!
  by_cases hge : r ≤ startEll
  · unfold maxRemRiesz
    simp only [ge_iff_le, hge, ↓reduceIte]
    have hemp : Finset.Ico startEll r = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp]; simp
  have hlt_r : startEll < r := by omega
  -- Helper: bound `fIntVal a dNum dDen u ≤ 60000000000` for all `3 ≤ u ≤ a ≤ 20`!
  have hfInt_ub : ∀ u, 3 ≤ u → u ≤ a → fIntVal a dNum dDen u ≤ 60000000000 := fun u hu hua => by
    unfold fIntVal
    have hpow : 2 ^ (a - u) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
    have h217 : 2 ^ 17 = 131072 := by decide
    have hlin : 2 * (dNum + u * dDen) ≤ 2 * (20000 + 20 * 10000) := by nlinarith
    calc 2 * (dNum + u * dDen) * 2 ^ (a - u) ≤ 2 * (20000 + 20 * 10000) * 131072 :=
          Nat.mul_le_mul hlin (h217 ▸ hpow)
      _ ≤ 60000000000 := by decide
  -- Define pure functional mirror of `maxRemRiesz` tracking exact `avail : ℕ → ℕ`, `taken : ℕ → ℕ`, `sumNat : ℕ`!
  let avail0 (u : ℕ) : ℕ := if u ≥ 3 ∧ u ≤ a ∧ u % 2 = 1 then binomA[u]! - min binomA[u]! usedWt[u]! else 0
  let stepInner (wStart : ℕ) (st : ℕ × (ℕ → ℕ) × (ℕ → ℕ) × ℕ) (step : ℕ) : ℕ × (ℕ → ℕ) × (ℕ → ℕ) × ℕ :=
    let (rem, av, tk, s) := st
    let w := wStart + 2 * step
    if rem > 0 ∧ w ≤ a then
      let take := min rem (av w)
      if take > 0 then
        (rem - take, fun u => if u = w then av w - take else av u,
         fun u => if u = w then tk w + take else tk u,
         s + take * fIntVal a dNum dDen w)
      else st
    else st
  let stepM (st : (ℕ → ℕ) × (ℕ → ℕ) × ℕ) (m : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) × ℕ :=
    let (av, tk, s) := st
    let wStart := profile[m]!
    let nSteps := (a + 2 - min (a + 2) wStart) / 2
    let (_, av', tk', s') := (List.range nSteps).foldl (stepInner wStart) (2 ^ (m - 1), av, tk, s)
    (av', tk', s')
  -- Prove by induction on `k` (`startEll ≤ k ≤ r`) the exact invariants of `foldl stepM`:
  -- (1) `∀ u, av u + tk u = avail0 u`
  -- (2) `s = ∑ u ∈ range (a+1), tk u * fIntVal a dNum dDen u`
  -- (3) `∑ u ∈ range (a+1), tk u ≤ ∑ m ∈ Ico startEll k, 2^(m-1)`
  -- (4) **Key greedy invariant:** for every odd `u0` (`3 ≤ u0 ≤ a`), if `av u0 > 0`, then
  --     `∑ u ∈ (range (a+1)).filter (· ≤ u0), tk u ≥ ∑ m ∈ (Ico startEll k).filter (fun m => profile[m]! ≤ u0), 2^(m-1)`!
  have hgreedy_inv : ∀ (k : ℕ) (hk1 : startEll ≤ k) (hk2 : k ≤ r),
      let (av, tk, s) := ((List.range (k - startEll)).map (· + startEll)).foldl stepM (avail0, fun _ => 0, 0)
      (∀ u, av u + tk u = avail0 u) ∧
      (∀ u, tk u > 0 → 3 ≤ u ∧ u ≤ a ∧ u % 2 = 1) ∧
      s = ∑ u ∈ Finset.range (a + 1), tk u * fIntVal a dNum dDen u ∧
      (∑ u ∈ Finset.range (a + 1), tk u) ≤ ∑ m ∈ Finset.Ico startEll k, 2 ^ (m - 1) ∧
      (∀ u0, 3 ≤ u0 → u0 ≤ a → u0 % 2 = 1 → av u0 > 0 →
        ∑ m ∈ (Finset.Ico startEll k).filter (fun m => profile[m]! ≤ u0), 2 ^ (m - 1) ≤
          ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), tk u) := by
    intro k hk1 hk2
    induction hlen : k - startEll generalizing k with
    | zero =>
      have hke : k = startEll := by omega
      subst hke
      simp
    | succ d ih =>
      have hkm : startEll ≤ k - 1 := by omega
      have hres := ih (k - 1) hkm (by omega) (by omega)
      rcases hprev_eq : ((List.range d).map (· + startEll)).foldl stepM (avail0, fun _ => 0, 0) with ⟨av0, tk0, s0⟩
      rw [hprev_eq] at hres
      rcases hres with ⟨hcons0, hsupp0, hs0, htot0, hgr0⟩
      have hstep_list : ((List.range (d + 1)).map (· + startEll)).foldl stepM (avail0, fun _ => 0, 0) =
          stepM (av0, tk0, s0) (k - 1) := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, hprev_eq]
        have hd_eq : d + startEll = k - 1 := by omega
        rw [hd_eq]
      rw [hstep_list]
      dsimp only [stepM]
      set m := k - 1
      have hmr : m < r := by omega
      obtain ⟨hw3, hwa, hwodd⟩ := hprof_ok m hmr
      set wStart := profile[m]!
      set nSteps := (a + 2 - min (a + 2) wStart) / 2
      -- Prove invariant of the inner loop `foldl (stepInner wStart)` over `List.range j` (`j ≤ nSteps`)!
      have hinner : ∀ (j : ℕ) (hj : j ≤ nSteps),
          let (rem, av, tk, s) := (List.range j).foldl (stepInner wStart) (2 ^ (m - 1), av0, tk0, s0)
          (∀ u, av u + tk u = avail0 u) ∧
          (∀ u, av u ≤ av0 u ∧ tk0 u ≤ tk u) ∧
          (∀ u, tk u > 0 → 3 ≤ u ∧ u ≤ a ∧ u % 2 = 1) ∧
          s = ∑ u ∈ Finset.range (a + 1), tk u * fIntVal a dNum dDen u ∧
          rem + ∑ u ∈ Finset.range (a + 1), (tk u - tk0 u) = 2 ^ (m - 1) ∧
          (∀ u, tk u > tk0 u → u < wStart + 2 * j) ∧
          (∀ st' < j, wStart + 2 * st' ≤ a → av (wStart + 2 * st') > 0 → rem = 0) := by
        intro j
        induction j with
        | zero =>
          intro _
          refine ⟨hcons0, fun _ => ⟨le_rfl, le_rfl⟩, hsupp0, hs0, by simp, fun _ h => by omega, fun _ h => by omega⟩
        | succ j ihj =>
          intro hj
          have hpre := ihj (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set stj := (List.range j).foldl (stepInner wStart) (2 ^ (m - 1), av0, tk0, s0)
          rcases stj with ⟨rem, av, tk, s⟩
          rcases hpre with ⟨hcj, hmj, hspj, hsj, hremj, hltj, havj⟩
          dsimp only [stepInner]
          set w := wStart + 2 * j
          by_cases hcond : rem > 0 ∧ w ≤ a
          · simp only [hcond, and_self, ↓reduceIte]
            set take := min rem (av w)
            by_cases htpos : take > 0
            · simp only [htpos, ↓reduceIte]
              have htake_le_rem : take ≤ rem := min_le_left _ _
              have htake_le_av : take ≤ av w := min_le_right _ _
              have hmem_w : w ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
              refine ⟨fun u => by
                  split_ifs with hu
                  · subst hu; have := hcj w; omega
                  · exact hcj u,
                fun u => by
                  split_ifs with hu
                  · subst hu; have := hmj w; omega
                  · exact hmj u,
                fun u hu => by
                  split_ifs at hu with heq
                  · subst heq; exact ⟨by omega, hcond.2, by omega⟩
                  · exact hspj u hu,
                ?_, ?_, ?_, ?_⟩
              · rw [hsj, ← Finset.add_sum_erase (Finset.range (a + 1)) (fun u => tk u * fIntVal a dNum dDen u) hmem_w,
                    ← Finset.add_sum_erase (Finset.range (a + 1)) (fun u => (if u = w then tk w + take else tk u) * fIntVal a dNum dDen u) hmem_w]
                have hrest : ∑ u ∈ (Finset.range (a + 1)).erase w, (if u = w then tk w + take else tk u) * fIntVal a dNum dDen u =
                    ∑ u ∈ (Finset.range (a + 1)).erase w, tk u * fIntVal a dNum dDen u :=
                  Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
                rw [hrest]; simp only [↓reduceIte]; ring
              · rw [← Finset.add_sum_erase (Finset.range (a + 1)) (fun u => (if u = w then tk w + take else tk u) - tk0 u) hmem_w]
                rw [← Finset.add_sum_erase (Finset.range (a + 1)) (fun u => tk u - tk0 u) hmem_w] at hremj
                have hrest : ∑ u ∈ (Finset.range (a + 1)).erase w, ((if u = w then tk w + take else tk u) - tk0 u) =
                    ∑ u ∈ (Finset.range (a + 1)).erase w, (tk u - tk0 u) :=
                  Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
                rw [hrest]; simp only [↓reduceIte]
                have hle0 := (hmj w).2; omega
              · intro u hu
                split_ifs at hu with heq
                · subst heq; omega
                · have := hltj u hu; omega
              · intro st' hst' hw' hav'
                by_cases hst_lt : st' < j
                · have hne : wStart + 2 * st' ≠ w := by omega
                  simp only [hne, ↓reduceIte] at hav'
                  have := havj st' hst_lt hw' hav'; omega
                · have hse : st' = j := by omega
                  rw [hse] at hav'
                  have heq_w : wStart + 2 * j = w := rfl
                  rw [heq_w] at hav'
                  simp only [↓reduceIte] at hav'
                  have : take < av w := by omega
                  have : take = rem := by dsimp only [take] at this ⊢; omega
                  omega
            · simp only [htpos, ↓reduceIte]
              refine ⟨hcj, hmj, hspj, hsj, hremj, fun u hu => by have := hltj u hu; omega, fun st' hst' hw' hav' => ?_⟩
              by_cases hst_lt : st' < j
              · exact havj st' hst_lt hw' hav'
              · have hse : st' = j := by omega
                rw [hse] at hav'
                have heq_w : wStart + 2 * j = w := rfl
                rw [heq_w] at hav'
                dsimp only [take] at htpos; omega
          · simp only [hcond, ↓reduceIte]
            refine ⟨hcj, hmj, hspj, hsj, hremj, fun u hu => by have := hltj u hu; omega, fun st' hst' hw' hav' => ?_⟩
            by_cases hst_lt : st' < j
            · exact havj st' hst_lt hw' hav'
            · have hse : st' = j := by omega
              rw [hse] at hw'
              have : ¬(rem > 0) := fun hrp => hcond ⟨hrp, hw'⟩; omega
      have hfin := hinner nSteps le_rfl
      rcases hstFin : (List.range nSteps).foldl (stepInner wStart) (2 ^ (m - 1), av0, tk0, s0) with ⟨remF, avF, tkF, sF⟩
      rw [hstFin] at hfin
      dsimp only
      rcases hfin with ⟨hconsF, hmonoF, hsuppF, hsF, hremF, hltF, havF⟩
      have hIco_succ : Finset.Ico startEll k = insert m (Finset.Ico startEll m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hm_notin : m ∉ Finset.Ico startEll m := by simp
      refine ⟨hconsF, hsuppF, hsF, ?_, ?_⟩
      · -- Total taken `≤ ∑_{Ico startEll k} 2^(j-1)`!
        have hsum_split : ∑ u ∈ Finset.range (a + 1), tkF u =
            (∑ u ∈ Finset.range (a + 1), tk0 u) + ∑ u ∈ Finset.range (a + 1), (tkF u - tk0 u) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by have := (hmonoF u).2; omega
        rw [hsum_split, hIco_succ, Finset.sum_insert hm_notin]
        omega
      · -- Key greedy invariant at `u0` with `avF u0 > 0`!
        intro u0 hu3 hua0 huodd hav0_pos
        have hav0_prev : av0 u0 > 0 := by have := (hmonoF u0).1; omega
        have hgr_prev := hgr0 u0 hu3 hua0 huodd hav0_prev
        have hfilt_split : (Finset.Ico startEll k).filter (fun x => profile[x]! ≤ u0) =
            if profile[m]! ≤ u0 then insert m ((Finset.Ico startEll m).filter (fun x => profile[x]! ≤ u0))
            else (Finset.Ico startEll m).filter (fun x => profile[x]! ≤ u0) := by
          rw [hIco_succ, Finset.filter_insert]
        rw [hfilt_split]
        by_cases hpm : profile[m]! ≤ u0
        · simp only [hpm, ↓reduceIte]
          have hm_not : m ∉ (Finset.Ico startEll m).filter (fun x => profile[x]! ≤ u0) := by simp
          rw [Finset.sum_insert hm_not]
          -- Since `wStart = profile[m]! ≤ u0` and both are odd and `u0 ≤ a`, `u0 = wStart + 2 * st0` with `st0 < nSteps`!
          let st0 := (u0 - wStart) / 2
          have hst0_eq : wStart + 2 * st0 = u0 := by omega
          have hst0_lt : st0 < nSteps := by dsimp only [nSteps, st0]; omega
          have hrem0 : remF = 0 := havF st0 hst0_lt (by omega) (by rwa [hst0_eq])
          -- Moreover, EVERY `u` where `tkF u > tk0 u` has `u ≤ u0`? Wait: since `remF = 0`, could some `u > u0` have been taken?
          -- NO! Because the loop processes `wStart, wStart+2, ..., u0, ...` in INCREASING order, and `av u0` was STILL `> 0` AFTER `st0`,
          -- so `rem` ALREADY hit `0` at step `≤ st0`, hence NO step `> st0` took anything!
          -- Wait: prove that directly from `hinner (st0 + 1)`!
          have hno_above : ∀ u, u0 < u → tkF u = tk0 u := by
            intro u hu
            -- At step `j = st0 + 1`, `rem` is ALREADY `0` (by `hinner (st0 + 1)` since `av_{st0+1} u0 ≥ avF u0 > 0`)!
            have hst1 := hinner (st0 + 1) (by omega)
            rcases hmid_eq : (List.range (st0 + 1)).foldl (stepInner wStart) (2 ^ (m - 1), av0, tk0, s0) with ⟨remM, avM, tkM, sM⟩
            rw [hmid_eq] at hst1
            have hrem_mid : remM = 0 := by
              -- Monotonicity of `av` from `st0 + 1` to `nSteps`!
              have hav_mono : ∀ (l : List ℕ) (st : ℕ × (ℕ → ℕ) × (ℕ → ℕ) × ℕ),
                  (l.foldl (stepInner wStart) st).2.1 u0 ≤ st.2.1 u0 := by
                intro l
                induction l with
                | nil => intro _; exact le_rfl
                | cons x xs ihl =>
                  intro st; rw [List.foldl_cons]
                  refine le_trans (ihl _) ?_
                  rcases st with ⟨r', av', tk', s'⟩
                  dsimp only [stepInner]; split_ifs
                  · dsimp only; split_ifs with heq
                    · subst heq; exact Nat.sub_le _ _
                    · exact le_rfl
                  · exact le_rfl
                  · exact le_rfl
              have hsplit_r : List.range nSteps = List.range (st0 + 1) ++ (List.range (nSteps - (st0 + 1))).map (· + (st0 + 1)) := by
                apply List.ext_getElem (by simp; omega)
                intro i h1 h2
                by_cases hi : i < st0 + 1
                · rw [List.getElem_append_left (by simp; omega)]; simp
                · rw [List.getElem_append_right (by simp; omega)]; simp; omega
              have hav_ge : avF u0 ≤ avM u0 := by
                have h1 := hav_mono ((List.range (nSteps - (st0 + 1))).map (· + (st0 + 1))) (remM, avM, tkM, sM)
                have h2 : ((List.range (nSteps - (st0 + 1))).map (· + (st0 + 1))).foldl (stepInner wStart) (remM, avM, tkM, sM) = (remF, avF, tkF, sF) := by
                  rw [← hmid_eq, ← List.foldl_append, ← hsplit_r, hstFin]
                rw [h2] at h1; exact h1
              exact hst1.2.2.2.2.2.2 st0 (Nat.lt_succ_self st0) (by omega) (by rw [hst0_eq]; omega)
            have hconst_after : ∀ (l : List ℕ) (st : ℕ × (ℕ → ℕ) × (ℕ → ℕ) × ℕ),
                st.1 = 0 → l.foldl (stepInner wStart) st = st := by
              intro l
              induction l with
              | nil => intro _ _; rfl
              | cons x xs ihl =>
                intro st h0; rw [List.foldl_cons]
                have hst_eq : stepInner wStart st x = st := by
                  rcases st with ⟨r', av', tk', s'⟩; simp only at h0; subst h0; simp [stepInner]
                rw [hst_eq]; exact ihl st h0
            have hsplit_r : List.range nSteps = List.range (st0 + 1) ++ (List.range (nSteps - (st0 + 1))).map (· + (st0 + 1)) := by
              apply List.ext_getElem (by simp; omega)
              intro i h1 h2
              by_cases hi : i < st0 + 1
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]; simp; omega
            have hst_eq : (remF, avF, tkF, sF) = (remM, avM, tkM, sM) := by
              rw [← hstFin, hsplit_r, List.foldl_append, hmid_eq]
              exact hconst_after _ (remM, avM, tkM, sM) hrem_mid
            have htk_eq : tkF u = tkM u := by
              have := congrArg (fun z => z.2.2.1 u) hst_eq; exact this
            rw [htk_eq]
            by_contra hne
            have hgt : tkM u > tk0 u := by have := (hst1.2.1 u).2; omega
            have hlt := hst1.2.2.2.2.2.1 u hgt
            have hu_odd := (hst1.2.2.1 u (by omega)).2.2
            omega
          -- Therefore ALL `2^(m-1)` units taken in step `m` lie in `u ≤ u0`!
          have hdelta_le : ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), (tkF u - tk0 u) = 2 ^ (m - 1) := by
            have heq_sum : ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), (tkF u - tk0 u) =
                ∑ u ∈ Finset.range (a + 1), (tkF u - tk0 u) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
              simp only [Finset.mem_filter, hu, true_and, not_le] at hnot
              rw [hno_above u hnot, Nat.sub_self]
            rw [heq_sum]; omega
          have hsum_add : ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), tkF u =
              (∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), tk0 u) +
              ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), (tkF u - tk0 u) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by have := (hmonoF u).2; omega
          rw [hsum_add, hdelta_le]; omega
        · simp only [hpm, ↓reduceIte]
          exact le_trans hgr_prev (Finset.sum_le_sum fun u _ => (hmonoF u).2)
  -- Now extract the final `(avF, tkF, sF)` at `k = r` and prove majorization + Abel summation!
  have hfin := hgreedy_inv r (le_of_lt hlt_r) le_rfl
  rcases hresF : ((List.range (r - startEll)).map (· + startEll)).foldl stepM (avail0, fun _ => 0, 0) with ⟨avF, tkF, sF⟩
  rw [hresF] at hfin
  rcases hfin with ⟨hconsF, hsuppF, hsF, htotF, hgrF⟩
  -- Define actual weight totals `rU u := ∑ m ∈ Ico startEll r, cM m u`!
  let rU (u : ℕ) : ℕ := ∑ m ∈ Finset.Ico startEll r, cM m u
  -- **CUMULATIVE MAJORIZATION:** for every `W ≤ a`, `∑_{u ≤ W} rU u ≤ ∑_{u ≤ W} tkF u`!
  have hmaj : ∀ W ≤ a,
      (∑ u ∈ (Finset.range (a + 1)).filter (· ≤ W), rU u) ≤
        ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ W), tkF u := by
    intro W hWa
    -- Check if any odd `u ∈ [3, W]` has `avF u > 0`!
    by_cases hex : ∃ u ∈ (Finset.range (a + 1)).filter (fun u => u ≤ W ∧ 3 ≤ u ∧ u % 2 = 1), avF u > 0
    · -- Let `u0` be the LARGEST odd `u ≤ W` with `avF u > 0`!
      let Spos := ((Finset.range (a + 1)).filter (fun u => u ≤ W ∧ 3 ≤ u ∧ u % 2 = 1)).filter fun u => avF u > 0
      have hne : Spos.Nonempty := by
        rcases hex with ⟨u, hu, hp⟩; exact ⟨u, Finset.mem_filter.mpr ⟨hu, hp⟩⟩
      let u0 := Spos.max' hne
      have hu0_mem : u0 ∈ Spos := Finset.max'_mem Spos hne
      have hu0_f := Finset.mem_filter.mp hu0_mem
      have hu0_r := Finset.mem_filter.mp hu0_f.1
      have hu0_le_W : u0 ≤ W := hu0_r.2.1
      have hu0_ge3 : 3 ≤ u0 := hu0_r.2.2.1
      have hu0_odd : u0 % 2 = 1 := hu0_r.2.2.2
      have hu0_av : avF u0 > 0 := hu0_f.2
      -- Split `u ≤ W` into `u ≤ u0` and `u0 < u ≤ W`!
      have hsplit : ∀ f : ℕ → ℕ,
          ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ W), f u =
          (∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), f u) +
          ∑ u ∈ (Finset.range (a + 1)).filter (fun u => u0 < u ∧ u ≤ W), f u := by
        intro f
        rw [← Finset.sum_union]
        · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
        · rw [Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; omega
      rw [hsplit rU, hsplit tkF]
      -- Part A (`u ≤ u0`): `rU` only gets contributions from `m` with `profile[m]! ≤ u0`!
      have hpartA : (∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), rU u) ≤
          ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), tkF u := by
        -- Because `profile` is nondecreasing, `{m ∈ Ico startEll r | profile[m]! ≤ u0} = Ico startEll t0`!
        let Mle := (Finset.Ico startEll r).filter fun m => profile[m]! ≤ u0
        let t0 := startEll + Mle.card
        have hMle_eq : Mle = Finset.Ico startEll t0 := by
          -- Every `m ∈ Mle` precedes every `m' ∈ Ico startEll r \ Mle` by `hprof_mono`!
          have hdown : ∀ m1 m2, startEll ≤ m1 → m1 ≤ m2 → m2 ∈ Mle → m1 ∈ Mle := by
            intro m1 m2 h1 h12 hm2
            simp only [Mle, Finset.mem_filter, Finset.mem_Ico] at hm2 ⊢
            exact ⟨⟨h1, by omega⟩, le_trans (hprof_mono m1 m2 h12 hm2.1.2) hm2.2⟩
          -- Prove `Mle = Ico startEll (startEll + Mle.card)` by showing `∀ m ∈ Mle, m < t0`!
          have hsub : Mle ⊆ Finset.Ico startEll t0 := by
            intro m hm
            have hm_ico := (Finset.mem_filter.mp hm).1
            have hle_m : Finset.Ico startEll (m + 1) ⊆ Mle := fun x hx =>
              hdown x m (Finset.mem_Ico.mp hx).1 (by have := (Finset.mem_Ico.mp hx).2; omega) hm
            have hc := Finset.card_le_card hle_m
            rw [Nat.card_Ico] at hc
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm_ico).1, by omega⟩
          exact Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Ico]; dsimp only [t0]; omega)
        have ht0_le : t0 ≤ r := by
          have hc : Mle.card ≤ (Finset.Ico startEll r).card := Finset.card_le_card (Finset.filter_subset _ _)
          rw [Nat.card_Ico] at hc; omega
        calc ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), rU u
            = ∑ m ∈ Finset.Ico startEll r, ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), cM m u := Finset.sum_comm
          _ = ∑ m ∈ Mle, ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), cM m u := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
              simp only [Mle, Finset.mem_filter, hm, true_and, not_le] at hnot
              refine Finset.sum_eq_zero fun u hu => ?_
              by_contra hnz
              have := (hcM_supp m u (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 (Nat.pos_of_ne_zero hnz)).1
              have := (Finset.mem_filter.mp hu).2; omega
          _ ≤ ∑ m ∈ Mle, ∑ u ∈ Finset.range (a + 1), cM m u :=
              Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ ∑ m ∈ Mle, 2 ^ (m - 1) := by rw [hMle_eq]; exact hcM_cum t0 (by omega) ht0_le
          _ ≤ ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ u0), tkF u := hgrF u0 hu0_ge3 (by omega) hu0_odd hu0_av
      -- Part B (`u0 < u ≤ W`): every odd `u ∈ (u0, W]` has `avF u = 0`, so `tkF u = avail0 u ≥ rU u`!
      have hpartB : (∑ u ∈ (Finset.range (a + 1)).filter (fun u => u0 < u ∧ u ≤ W), rU u) ≤
          ∑ u ∈ (Finset.range (a + 1)).filter (fun u => u0 < u ∧ u ≤ W), tkF u := by
        refine Finset.sum_le_sum fun u hu => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        by_cases hodd : u % 2 = 1
        · have hav0_eq : avF u = 0 := by
            by_contra hne
            have hmem : u ∈ Spos := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.1, hu.2.2, by omega, hodd⟩, Nat.pos_of_ne_zero hne⟩
            have hle := Finset.le_max' Spos u hmem; omega
          have htk_eq : tkF u = avail0 u := by have := hconsF u; omega
          rw [htk_eq]; simp only [avail0, show u ≥ 3 ∧ u ≤ a ∧ u % 2 = 1 by omega]
          exact hcM_avail u (by omega) (by omega) hodd
        · have hr0 : rU u = 0 := Finset.sum_eq_zero fun m hm => by
            by_contra hnz
            have := (hcM_supp m u (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 (Nat.pos_of_ne_zero hnz)).2.2
            omega
          rw [hr0]; exact Nat.zero_le _
      exact Nat.add_le_add hpartA hpartB
    · -- No odd `u ∈ [3, W]` has `avF u > 0` -> EVERY odd `u ∈ [3, W]` has `tkF u = avail0 u ≥ rU u`!
      refine Finset.sum_le_sum fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      by_cases hok : 3 ≤ u ∧ u % 2 = 1
      · have hav0_eq : avF u = 0 := by
          by_contra hne
          exact hex ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.1, hu.2, hok.1, hok.2⟩, Nat.pos_of_ne_zero hne⟩
        have htk_eq : tkF u = avail0 u := by have := hconsF u; omega
        rw [htk_eq]; simp only [avail0, show u ≥ 3 ∧ u ≤ a ∧ u % 2 = 1 by omega]
        exact hcM_avail u (by omega) hok.1 hok.2
      · have hr0 : rU u = 0 := Finset.sum_eq_zero fun m hm => by
          by_contra hnz
          have hsp := hcM_supp m u (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 (Nat.pos_of_ne_zero hnz)
          have h3 := (hprof_ok m (Finset.mem_Ico.mp hm).2).1
          omega
        rw [hr0]; exact Nat.zero_le _
  -- **ABEL SUMMATION BY PARTS** from `hmaj` (using `fIntVal` nonincreasing on odd `u ∈ [3, a]`):
  have habel : (∑ u ∈ Finset.range (a + 1), rU u * fIntVal a dNum dDen u) ≤ sF := by
    rw [hsF]
    let K := (a - 1) / 2
    have hsum_odd : ∀ f : ℕ → ℕ, (∀ u, f u > 0 → 3 ≤ u ∧ u ≤ a ∧ u % 2 = 1) →
        ∑ u ∈ Finset.range (a + 1), f u * fIntVal a dNum dDen u =
          ∑ k ∈ Finset.range K, f (2 * k + 3) * fIntVal a dNum dDen (2 * k + 3) := by
      intro f hf
      have hsub : ∑ u ∈ Finset.range (a + 1), f u * fIntVal a dNum dDen u =
          ∑ u ∈ (Finset.range (a + 1)).filter (fun u => 3 ≤ u ∧ u % 2 = 1), f u * fIntVal a dNum dDen u := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
        simp only [Finset.mem_filter, hu, true_and, not_and] at hnot
        have h0 : f u = 0 := by
          by_contra hne; have h1 := hf u (Nat.pos_of_ne_zero hne); exact hnot h1.1 h1.2.2
        rw [h0, zero_mul]
      rw [hsub]
      symm
      refine Finset.sum_bij (fun k _ => 2 * k + 3)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; dsimp only [K] at this; omega), by omega, by omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_range] at hu
          exact ⟨(u - 3) / 2, Finset.mem_range.mpr (by dsimp only [K]; omega), by omega⟩)
        (fun _ _ => rfl)
    have hrU_supp : ∀ u, rU u > 0 → 3 ≤ u ∧ u ≤ a ∧ u % 2 = 1 := by
      intro u hu
      have hex : ∃ m ∈ Finset.Ico startEll r, cM m u > 0 := by
        by_contra hall; push Not at hall
        have : rU u = 0 := Finset.sum_eq_zero fun m hm => by have := hall m hm; omega
        omega
      rcases hex with ⟨m, hm, hpos⟩
      have hsp := hcM_supp m u (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 hpos
      have h3 := (hprof_ok m (Finset.mem_Ico.mp hm).2).1
      exact ⟨by omega, hsp.2.1, hsp.2.2⟩
    rw [hsum_odd rU hrU_supp, hsum_odd tkF hsuppF]
    -- Standard Abel summation lemma on `Finset.range n` for nonincreasing `g : ℕ → ℕ`!
    have habel_gen : ∀ (n : ℕ) (x y g : ℕ → ℕ),
        (∀ i j, i ≤ j → j < n → g j ≤ g i) →
        (∀ m < n, (∑ i ∈ Finset.range (m + 1), x i) ≤ ∑ i ∈ Finset.range (m + 1), y i) →
        (∑ i ∈ Finset.range n, x i * g i) ≤ ∑ i ∈ Finset.range n, y i * g i := by
      intro n
      induction n with
      | zero => intro _ _ _ _ _; simp
      | succ n ih =>
        intro x y g hanti hcum
        -- Shift `g` down by `g n`: `g i = (g i - g n) + g n`, use `ih` on `g' i = g i - g n` and `hcum n` on `g n`!
        let g' : ℕ → ℕ := fun i => g i - g n
        have hsplit : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range (n + 1), f i * g i =
            (∑ i ∈ Finset.range n, f i * g' i) + (∑ i ∈ Finset.range (n + 1), f i) * g n := by
          intro f
          rw [Finset.sum_range_succ, Finset.sum_mul, Finset.sum_range_succ]
          have hadd : (∑ i ∈ Finset.range n, f i * g' i) + ∑ i ∈ Finset.range n, f i * g n =
              ∑ i ∈ Finset.range n, f i * g i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hle : g n ≤ g i := hanti i n (by have := Finset.mem_range.mp hi; omega) (Nat.lt_succ_self n)
            dsimp only [g']; rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          omega
        rw [hsplit x, hsplit y]
        refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (hcum n (Nat.lt_succ_self n)))
        exact ih x y g' (fun i j hij hjn => Nat.sub_le_sub_right (hanti i j hij (by omega)) (g n))
          (fun m hmn => hcum m (by omega))
    apply habel_gen K (fun k => rU (2 * k + 3)) (fun k => tkF (2 * k + 3)) (fun k => fIntVal a dNum dDen (2 * k + 3))
    · intro i j hij hjK
      exact fIntVal_anti (by omega) (by omega) (by omega) (by dsimp only [K] at hjK; omega)
    · intro m hmK
      have hwm : 2 * m + 3 ≤ a := by dsimp only [K] at hmK; omega
      have heq_cum : ∀ f : ℕ → ℕ, (∀ u, f u > 0 → 3 ≤ u ∧ u ≤ a ∧ u % 2 = 1) →
          ∑ i ∈ Finset.range (m + 1), f (2 * i + 3) =
            ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ 2 * m + 3), f u := by
        intro f hf
        have hsub : ∑ u ∈ (Finset.range (a + 1)).filter (· ≤ 2 * m + 3), f u =
            ∑ u ∈ (Finset.range (a + 1)).filter (fun u => u ≤ 2 * m + 3 ∧ 3 ≤ u ∧ u % 2 = 1), f u := by
          symm; refine Finset.sum_subset (fun u hu => by simp at hu ⊢; exact ⟨hu.1, hu.2.1⟩) fun u hu hnot => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hu hnot
          by_contra hne; have h1 := hf u (Nat.pos_of_ne_zero hne); exact hnot ⟨hu.1, hu.2, h1.1, h1.2.2⟩
        rw [hsub]
        refine Finset.sum_bij (fun i _ => 2 * i + 3)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
            by have := Finset.mem_range.mp hi; omega, by omega, by omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_range] at hu
            exact ⟨(u - 3) / 2, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ => rfl)
      rw [heq_cum rU hrU_supp, heq_cum tkF hsuppF]
      exact hmaj (2 * m + 3) hwm
  -- Bound `sF ≤ 64 * 60000000000` (so ZERO `Int64` overflow)!
  have hsF_le : sF ≤ 64 * 60000000000 := by
    rw [hsF]
    have hsum_le : ∑ m ∈ Finset.Ico startEll r, 2 ^ (m - 1) ≤ 64 := by
      have hsub : Finset.Ico startEll r ⊆ Finset.Ico 1 7 := fun m hm => by
        simp only [Finset.mem_Ico] at hm ⊢; omega
      calc ∑ m ∈ Finset.Ico startEll r, 2 ^ (m - 1)
          ≤ ∑ m ∈ Finset.Ico 1 7, 2 ^ (m - 1) := Finset.sum_le_sum_of_subset hsub
        _ ≤ 64 := by decide
    calc ∑ u ∈ Finset.range (a + 1), tkF u * fIntVal a dNum dDen u
        ≤ ∑ u ∈ Finset.range (a + 1), tkF u * 60000000000 := Finset.sum_le_sum fun u _ => by
          by_cases h0 : tkF u = 0
          · rw [h0]; simp
          · have hsp := hsuppF u (Nat.pos_of_ne_zero h0)
            exact Nat.mul_le_mul_left _ (hfInt_ub u hsp.1 hsp.2.1)
      _ = (∑ u ∈ Finset.range (a + 1), tkF u) * 60000000000 := (Finset.sum_mul ..).symm
      _ ≤ 64 * 60000000000 := Nat.mul_le_mul_right _ (le_trans htotF hsum_le)
  -- Finally prove `(maxRemRiesz startEll r a profile usedWt binomA fInt).toInt = (sF : ℤ)` by exact simulation!
  have hsim : (maxRemRiesz startEll r a profile usedWt binomA fInt).toInt = (sF : ℤ) := by
    unfold maxRemRiesz
    simp only [ge_iff_le, show ¬(r ≤ startEll) by omega, ↓reduceIte]
    -- Phase 1: `avail` initialization loop sets `avail[u] = avail0 u` for all `u ≤ a`!
    let avInit : Array Nat := Id.run (forIn [0 : (a + 1) / 2] (Array.replicate (a + 1) 0) fun idx arr =>
      pure (ForInStep.yield (
        let u := 2 * idx + 3
        if u <= a then arr.set! u (binomA[u]! - min binomA[u]! usedWt[u]!) else arr)))
    have havInit_spec : avInit.size = a + 1 ∧ ∀ u ≤ a, avInit[u]! = avail0 u := by
      dsimp only [avInit]
      rw [forIn_range_foldl]
      have hmap0 : (List.range ((a + 1) / 2 - 0)).map (· + 0) = List.range ((a + 1) / 2) := by simp
      rw [hmap0]
      have hfold : ∀ (m : ℕ),
          ((List.range m).foldl (fun arr idx =>
              let u := 2 * idx + 3
              if u <= a then arr.set! u (binomA[u]! - min binomA[u]! usedWt[u]!) else arr)
            (Array.replicate (a + 1) 0)).size = a + 1 ∧
          ∀ u ≤ a, ((List.range m).foldl (fun arr idx =>
              let u := 2 * idx + 3
              if u <= a then arr.set! u (binomA[u]! - min binomA[u]! usedWt[u]!) else arr)
            (Array.replicate (a + 1) 0))[u]! =
            if u ≥ 3 ∧ u % 2 = 1 ∧ (u - 3) / 2 < m then binomA[u]! - min binomA[u]! usedWt[u]! else 0 := by
        intro m
        induction m with
        | zero =>
          refine ⟨by simp, fun u hu => ?_⟩
          have hlt : u < (Array.replicate (a + 1) 0).size := by simp; omega
          rw [getElem!_pos _ u hlt]; simp
        | succ m ihm =>
          obtain ⟨hs_m, hv_m⟩ := ihm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set arr := (List.range m).foldl _ (Array.replicate (a + 1) 0)
          by_cases hle : 2 * m + 3 ≤ a
          · simp only [hle, ↓reduceIte, Array.set!_eq_setIfInBounds]
            refine ⟨by simp [hs_m], fun u hu => ?_⟩
            have hlt : u < arr.size := by omega
            rw [getElem!_pos _ u (by simp [hlt]), Array.getElem_setIfInBounds (hj := hlt)]
            by_cases heq : 2 * m + 3 = u
            · subst heq
              have hcond : 2 * m + 3 ≥ 3 ∧ (2 * m + 3) % 2 = 1 ∧ (2 * m + 3 - 3) / 2 < m + 1 := by omega
              simp [hcond]
            · simp only [heq, ↓reduceIte]
              rw [← getElem!_pos arr u hlt, hv_m u hu]
              by_cases hc : u ≥ 3 ∧ u % 2 = 1 ∧ (u - 3) / 2 < m
              · simp [hc, show u ≥ 3 ∧ u % 2 = 1 ∧ (u - 3) / 2 < m + 1 by omega]
              · have hne2 : ¬(u ≥ 3 ∧ u % 2 = 1 ∧ (u - 3) / 2 < m + 1) := by omega
                simp only [hc, hne2, ↓reduceIte]
          · simp only [hle, ↓reduceIte]
            refine ⟨hs_m, fun u hu => ?_⟩
            rw [hv_m u hu]
            have heqv : (u ≥ 3 ∧ u % 2 = 1 ∧ (u - 3) / 2 < m) ↔ (u ≥ 3 ∧ u % 2 = 1 ∧ (u - 3) / 2 < m + 1) := by omega
            simp [heqv]
      obtain ⟨hsz, hval⟩ := hfold ((a + 1) / 2)
      refine ⟨hsz, fun u hu => ?_⟩
      rw [hval u hu]; dsimp only [avail0]
      have heqv : (u ≥ 3 ∧ u % 2 = 1 ∧ (u - 3) / 2 < (a + 1) / 2) ↔ (u ≥ 3 ∧ u ≤ a ∧ u % 2 = 1) := by omega
      simp [heqv]
    -- Phase 2: simulate the `(avail, capSum)` outer loop against `foldl stepM`!
    let runInner (wStart : ℕ) (st : ℕ × Array Nat × Int64) (step : ℕ) : ℕ × Array Nat × Int64 :=
      let (rem, av, cs) := st
      if rem > 0 then
        let w := wStart + 2 * step
        if w <= a then
          let avw := av[w]!
          let take := min rem avw
          if take > 0 then (rem - take, av.set! w (avw - take), cs + Int64.ofNat take * fInt[w]!)
          else (rem, av, cs)
        else (rem, av, cs)
      else (rem, av, cs)
    let runM (st : Array Nat × Int64) (m : ℕ) : Array Nat × Int64 :=
      let (av, cs) := st
      let wStart := profile[m]!
      let nSteps := (a + 2 - min (a + 2) wStart) / 2
      let (_, av', cs') := (List.range nSteps).foldl (runInner wStart) (1 <<< (m - 1), av, cs)
      (av', cs')
    -- Relate `runM` to `stepM` by induction on `k` (`startEll ≤ k ≤ r`)!
    have hsimM : ∀ (k : ℕ) (hk1 : startEll ≤ k) (hk2 : k ≤ r),
        let (avA, csA) := ((List.range (k - startEll)).map (· + startEll)).foldl runM (avInit, 0)
        let (avP, _, sP) := ((List.range (k - startEll)).map (· + startEll)).foldl stepM (avail0, fun _ => 0, 0)
        avA.size = a + 1 ∧ (∀ u ≤ a, avA[u]! = avP u) ∧ csA.toInt = (sP : ℤ) ∧ sP ≤ 64 * 60000000000 := by
      intro k hk1 hk2
      induction hlen : k - startEll generalizing k with
      | zero =>
        have hke : k = startEll := by omega
        subst hke
        exact ⟨havInit_spec.1, havInit_spec.2, rfl, Nat.zero_le _⟩
      | succ d ih =>
        have hres := ih (k - 1) (by omega) (by omega) (by omega)
        rcases hprevA : ((List.range d).map (· + startEll)).foldl runM (avInit, 0) with ⟨avA0, csA0⟩
        rcases hprevP : ((List.range d).map (· + startEll)).foldl stepM (avail0, fun _ => 0, 0) with ⟨avP0, tkP0, sP0⟩
        rw [hprevA, hprevP] at hres
        rcases hres with ⟨hsz0, heq0, hcs0, hs0_le⟩
        have hstepA : ((List.range (d + 1)).map (· + startEll)).foldl runM (avInit, 0) = runM (avA0, csA0) (k - 1) := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, hprevA]
          have hd_eq : d + startEll = k - 1 := by omega
          rw [hd_eq]
        have hstepP : ((List.range (d + 1)).map (· + startEll)).foldl stepM (avail0, fun _ => 0, 0) = stepM (avP0, tkP0, sP0) (k - 1) := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, hprevP]
          have hd_eq : d + startEll = k - 1 := by omega
          rw [hd_eq]
        rw [hstepA, hstepP]
        dsimp only [runM, stepM]
        set m := k - 1
        have hmr : m < r := by omega
        obtain ⟨hw3, hwa, hwodd⟩ := hprof_ok m hmr
        set wStart := profile[m]!
        set nSteps := (a + 2 - min (a + 2) wStart) / 2
        have hshl : (1 <<< (m - 1) : ℕ) = 2 ^ (m - 1) := by rw [Nat.shiftLeft_eq, one_mul]
        rw [hshl]
        -- Also get upper bound on `sP` at `k` from `hgreedy_inv k`!
        have hsP_k_ub : (stepM (avP0, tkP0, sP0) m).2.2 ≤ 64 * 60000000000 := by
          have hg := hgreedy_inv k hk1 hk2
          rw [hlen, hstepP] at hg
          rcases hg with ⟨_, hsp_k, hs_k, htot_k, _⟩
          rw [hs_k]
          have hsum_le : ∑ j ∈ Finset.Ico startEll k, 2 ^ (j - 1) ≤ 64 := by
            have hsub : Finset.Ico startEll k ⊆ Finset.Ico 1 7 := fun j hj => by simp at hj ⊢; omega
            calc ∑ j ∈ Finset.Ico startEll k, 2 ^ (j - 1)
                ≤ ∑ j ∈ Finset.Ico 1 7, 2 ^ (j - 1) := Finset.sum_le_sum_of_subset hsub
              _ ≤ 64 := by decide
          calc ∑ u ∈ Finset.range (a + 1), (stepM (avP0, tkP0, sP0) m).2.1 u * fIntVal a dNum dDen u
              ≤ ∑ u ∈ Finset.range (a + 1), (stepM (avP0, tkP0, sP0) m).2.1 u * 60000000000 := Finset.sum_le_sum fun u _ => by
                by_cases h0 : (stepM (avP0, tkP0, sP0) m).2.1 u = 0
                · rw [h0]; simp
                · have hsp := hsp_k u (Nat.pos_of_ne_zero h0)
                  exact Nat.mul_le_mul_left _ (hfInt_ub u hsp.1 hsp.2.1)
            _ = (∑ u ∈ Finset.range (a + 1), (stepM (avP0, tkP0, sP0) m).2.1 u) * 60000000000 := (Finset.sum_mul ..).symm
            _ ≤ 64 * 60000000000 := Nat.mul_le_mul_right _ (le_trans htot_k hsum_le)
        -- Simulate inner loop over `j ≤ nSteps`!
        have hsimIn : ∀ (j : ℕ) (hj : j ≤ nSteps),
            let (rA, avA, csA) := (List.range j).foldl (runInner wStart) (2 ^ (m - 1), avA0, csA0)
            let (rP, avP, _, sP) := (List.range j).foldl (stepInner wStart) (2 ^ (m - 1), avP0, tkP0, sP0)
            rA = rP ∧ avA.size = a + 1 ∧ (∀ u ≤ a, avA[u]! = avP u) ∧ csA.toInt = (sP : ℤ) ∧
            rP ≤ 2 ^ (m - 1) ∧ sP ≤ (stepM (avP0, tkP0, sP0) m).2.2 := by
          intro j
          induction j with
          | zero =>
            intro _
            -- `sP0 ≤ final sP` by monotonicity of `s` in `stepInner`
            have hmono_s : ∀ (l : List ℕ) (st : ℕ × (ℕ → ℕ) × (ℕ → ℕ) × ℕ), st.2.2.2 ≤ (l.foldl (stepInner wStart) st).2.2.2 := by
              intro l; induction l with
              | nil => intro _; exact le_rfl
              | cons x xs ihl =>
                intro st; rw [List.foldl_cons]
                refine le_trans ?_ (ihl _)
                rcases st with ⟨r', av', tk', s'⟩; dsimp only [stepInner]; split_ifs <;> simp
            exact ⟨rfl, hsz0, heq0, hcs0, le_rfl, hmono_s (List.range nSteps) (2 ^ (m - 1), avP0, tkP0, sP0)⟩
          | succ j ihj =>
            intro hj
            have hpre := ihj (by omega)
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                List.foldl_append, List.foldl_cons, List.foldl_nil]
            rcases hstA : (List.range j).foldl (runInner wStart) (2 ^ (m - 1), avA0, csA0) with ⟨rA, avA, csA⟩
            rcases hstP : (List.range j).foldl (stepInner wStart) (2 ^ (m - 1), avP0, tkP0, sP0) with ⟨rP, avP, tkP, sP⟩
            rw [hstA, hstP] at hpre
            rcases hpre with ⟨hr_eq, hsz_j, heq_j, hcs_j, hr_le, hs_le⟩
            subst hr_eq
            have hs_mono_tail : (stepInner wStart (rA, avP, tkP, sP) j).2.2.2 ≤ (stepM (avP0, tkP0, sP0) m).2.2 := by
              have hmono_s : ∀ (l : List ℕ) (st : ℕ × (ℕ → ℕ) × (ℕ → ℕ) × ℕ), st.2.2.2 ≤ (l.foldl (stepInner wStart) st).2.2.2 := by
                intro l; induction l with
                | nil => intro _; exact le_rfl
                | cons x xs ihl =>
                  intro st; rw [List.foldl_cons]
                  refine le_trans ?_ (ihl _)
                  rcases st with ⟨r', av', tk', s'⟩; dsimp only [stepInner]; split_ifs <;> simp
              have hsplit_r : List.range nSteps = List.range (j + 1) ++ (List.range (nSteps - (j + 1))).map (· + (j + 1)) := by
                apply List.ext_getElem (by simp; omega)
                intro i h1 h2
                by_cases hi : i < j + 1
                · rw [List.getElem_append_left (by simp; omega)]; simp
                · rw [List.getElem_append_right (by simp; omega)]; simp; omega
              dsimp only [stepM]
              rw [hsplit_r, List.foldl_append, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hstP]
              exact hmono_s _ _
            dsimp only [runInner, stepInner]
            set w := wStart + 2 * j
            by_cases hrp : rA > 0
            · by_cases hwa' : w ≤ a
              · simp only [hrp, hwa', and_self, ↓reduceIte, heq_j w hwa']
                set take := min rA (avP w)
                by_cases ht : take > 0
                · simp only [ht, ↓reduceIte, Array.set!_eq_setIfInBounds]
                  have htake_le64 : take ≤ 64 := by
                    have : 2 ^ (m - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
                    have : take ≤ rA := min_le_left _ _
                    omega
                  have hf_eq : (fInt[w]!).toInt = (fIntVal a dNum dDen w : ℤ) := hfInt_eq w hwa' (by omega) (by omega)
                  have hf_le : fIntVal a dNum dDen w ≤ 60000000000 := hfInt_ub w (by omega) hwa'
                  have htk_i64 : (Int64.ofNat take).toInt = (take : ℤ) := int64_toInt_ofNat (by omega)
                  have hmul : (Int64.ofNat take * fInt[w]!).toInt = (take : ℤ) * (fIntVal a dNum dDen w : ℤ) := by
                    rw [int64_toInt_mul (by rw [htk_i64, hf_eq]; nlinarith) (by rw [htk_i64, hf_eq]; nlinarith), htk_i64, hf_eq]
                  have hadd : (csA + Int64.ofNat take * fInt[w]!).toInt = ((sP + take * fIntVal a dNum dDen w : ℕ) : ℤ) := by
                    rw [int64_toInt_add (by rw [hcs_j, hmul]; nlinarith) (by rw [hcs_j, hmul]; nlinarith), hcs_j, hmul]
                    push_cast; ring
                  have havP_pos : 0 < avP w := by dsimp only [take] at ht; omega
                  refine ⟨trivial, by simp [hsz_j], fun u hu => ?_, hadd, by omega, by simpa [stepInner, w, hrp, hwa', ht, havP_pos, take] using hs_mono_tail⟩
                  have hlt : u < avA.size := by omega
                  have hlt' : u < (avA.setIfInBounds w (avP w - take)).size := by simp [hlt]
                  rw [getElem!_pos _ u hlt', Array.getElem_setIfInBounds (hj := hlt)]
                  by_cases heq : u = w
                  · subst heq; simp
                  · have hne : w ≠ u := Ne.symm heq
                    simp only [heq, hne, ↓reduceIte]
                    rw [← getElem!_pos avA u hlt, heq_j u hu]
                · simp only [ht, ↓reduceIte]
                  exact ⟨trivial, hsz_j, heq_j, hcs_j, hr_le, hs_le⟩
              · simp only [hrp, hwa', and_false, ↓reduceIte]
                exact ⟨trivial, hsz_j, heq_j, hcs_j, hr_le, hs_le⟩
            · simp only [hrp, false_and, ↓reduceIte]
              exact ⟨trivial, hsz_j, heq_j, hcs_j, hr_le, hs_le⟩
        have hfinIn := hsimIn nSteps le_rfl
        exact ⟨hfinIn.2.1, hfinIn.2.2.1, hfinIn.2.2.2.1, le_trans hfinIn.2.2.2.2.2 hsP_k_ub⟩
    -- Connect the `Id.run do` in `maxRemRiesz` to `foldl runM (avInit, 0)`!
    have hdo_eq : (Id.run do
        let mut avail : Array Nat := Array.replicate (a + 1) 0
        for idx in [0 : (a + 1) / 2] do
          let u := 2 * idx + 3
          if u <= a then
            let used := usedWt[u]!
            let cap := binomA[u]!
            avail := avail.set! u (cap - min cap used)
        let mut capSum : Int64 := 0
        for m in [startEll : r] do
          let mut rem := 1 <<< (m - 1)
          let wStart := profile[m]!
          let nSteps := (a + 2 - min (a + 2) wStart) / 2
          for step in [0 : nSteps] do
            if rem > 0 then
              let w := wStart + 2 * step
              if w <= a then
                let av := avail[w]!
                let take := min rem av
                if take > 0 then
                  capSum := capSum + Int64.ofNat take * fInt[w]!
                  avail := avail.set! w (av - take)
                  rem := rem - take
        return capSum) = (((List.range (r - startEll)).map (· + startEll)).foldl runM (avInit, 0)).2 := by
      have h1 : (Id.run do
          let mut avail : Array Nat := Array.replicate (a + 1) 0
          for idx in [0 : (a + 1) / 2] do
            let u := 2 * idx + 3
            if u <= a then
              let used := usedWt[u]!
              let cap := binomA[u]!
              avail := avail.set! u (cap - min cap used)
          return avail) = avInit := by
        dsimp only [avInit, Id.run, pure, bind]
        congr 1; funext idx arr; split_ifs <;> rfl
      have h2 : ∀ (av : Array Nat),
          (Id.run do
            let mut avail := av
            let mut capSum : Int64 := 0
            for m in [startEll : r] do
              let mut rem := 1 <<< (m - 1)
              let wStart := profile[m]!
              let nSteps := (a + 2 - min (a + 2) wStart) / 2
              for step in [0 : nSteps] do
                if rem > 0 then
                  let w := wStart + 2 * step
                  if w <= a then
                    let av := avail[w]!
                    let take := min rem av
                    if take > 0 then
                      capSum := capSum + Int64.ofNat take * fInt[w]!
                      avail := avail.set! w (av - take)
                      rem := rem - take
            return capSum) = (((List.range (r - startEll)).map (· + startEll)).foldl runM (av, 0)).2 := by
        intro av
        have houter : (Id.run (forIn [startEll : r] (av, (0 : Int64)) fun m st => pure (ForInStep.yield (runM st m)))) =
            ((List.range (r - startEll)).map (· + startEll)).foldl runM (av, 0) := forIn_range_foldl ..
        rw [← houter]
        dsimp only [Id.run, pure, bind]
        congr 1; congr 1
        funext m ⟨av1, cs1⟩
        dsimp only [runM]
        let stepDo (st : Array Nat × Int64 × ℕ) (step : ℕ) : Array Nat × Int64 × ℕ :=
          let (av2, cs2, r1) := st
          if r1 > 0 then
            let w := profile[m]! + 2 * step
            if w <= a then
              let take := min r1 av2[w]!
              if take > 0 then (av2.set! w (av2[w]! - take), cs2 + Int64.ofNat take * fInt[w]!, r1 - take)
              else (av2, cs2, r1)
            else (av2, cs2, r1)
          else (av2, cs2, r1)
        have hinner_do : (forIn (m := Id) [0 : (a + 2 - min (a + 2) profile[m]!) / 2] (av1, cs1, 1 <<< (m - 1))
            fun step __s => pure (ForInStep.yield (stepDo __s step))).run =
            (List.range ((a + 2 - min (a + 2) profile[m]!) / 2)).foldl stepDo (av1, cs1, 1 <<< (m - 1)) := by
          rw [forIn_range_foldl]; simp
        have hrot : ∀ (k : ℕ),
            (List.range k).foldl stepDo (av1, cs1, 1 <<< (m - 1)) =
            let st := (List.range k).foldl (runInner profile[m]!) (1 <<< (m - 1), av1, cs1)
            (st.2.1, st.2.2, st.1) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                List.foldl_append, List.foldl_cons, List.foldl_nil, ihk]
            dsimp only [stepDo, runInner]; split_ifs <;> rfl
        have hmatch_inner : (forIn (m := Id) [0 : (a + 2 - min (a + 2) profile[m]!) / 2] (av1, cs1, 1 <<< (m - 1))
            fun step __s =>
              if __s.2.2 > 0 then
                if profile[m]! + 2 * step ≤ a then
                  if min __s.2.2 __s.1[profile[m]! + 2 * step]! > 0 then
                    ForInStep.yield (__s.1.set! (profile[m]! + 2 * step) (__s.1[profile[m]! + 2 * step]! - min __s.2.2 __s.1[profile[m]! + 2 * step]!),
                      __s.2.1 + Int64.ofNat (min __s.2.2 __s.1[profile[m]! + 2 * step]!) * fInt[profile[m]! + 2 * step]!,
                      __s.2.2 - min __s.2.2 __s.1[profile[m]! + 2 * step]!)
                  else ForInStep.yield __s
                else ForInStep.yield __s
              else ForInStep.yield __s) =
            let st := (List.range ((a + 2 - min (a + 2) profile[m]!) / 2)).foldl (runInner profile[m]!) (1 <<< (m - 1), av1, cs1)
            (st.2.1, st.2.2, st.1) := by
          rw [← hrot, ← hinner_do]
          apply congrArg (fun f => (forIn (m := Id) [0 : (a + 2 - min (a + 2) profile[m]!) / 2] (av1, cs1, 1 <<< (m - 1)) f).run)
          funext step ⟨av2, cs2, r1⟩; dsimp only [stepDo, pure]; split_ifs <;> rfl
        rw [hmatch_inner]
      -- Match the two-phase `do` block!
      change (let av := (Id.run do
          let mut avail : Array Nat := Array.replicate (a + 1) 0
          for idx in [0 : (a + 1) / 2] do
            let u := 2 * idx + 3
            if u <= a then
              let used := usedWt[u]!
              let cap := binomA[u]!
              avail := avail.set! u (cap - min cap used)
          return avail)
        Id.run do
          let mut avail := av
          let mut capSum : Int64 := 0
          for m in [startEll : r] do
            let mut rem := 1 <<< (m - 1)
            let wStart := profile[m]!
            let nSteps := (a + 2 - min (a + 2) wStart) / 2
            for step in [0 : nSteps] do
              if rem > 0 then
                let w := wStart + 2 * step
                if w <= a then
                  let av := avail[w]!
                  let take := min rem av
                  if take > 0 then
                    capSum := capSum + Int64.ofNat take * fInt[w]!
                    avail := avail.set! w (av - take)
                    rem := rem - take
          return capSum) = _
      dsimp only; rw [h1, h2]
    rw [hdo_eq]
    have hfin := hsimM r (le_of_lt hlt_r) le_rfl
    rw [hresF] at hfin
    exact hfin.2.2.1
  rw [hsim]
  have hsum_eq : (∑ m ∈ Finset.Ico startEll r, ∑ u ∈ Finset.range (a + 1), cM m u * fIntVal a dNum dDen u) =
      ∑ u ∈ Finset.range (a + 1), rU u * fIntVal a dNum dDen u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
  rw [hsum_eq]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr habel, by exact_mod_cast hsF_le⟩

/-! ## §4C. `F2State` Invariant, `f2CandRieszOk_necessary`, and `f2PushAndCheck_necessary` -/

/-- Exact invariant on `F2State` at DFS depth `ell` (`1 ≤ ell ≤ r ≤ 7`) for a `CanonicalDFSBasis`. -/
structure F2Inv {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (ell dNum dDen : ℕ) (C : CanonicalDFSBasis (a := a) v h) (f2 : F2State) : Prop where
  hell1 : 1 ≤ ell
  hell_r : ell ≤ r
  hexact : f2.exact = true →
    ell ≤ MAX_F2_RANK ∧
    r ≤ f2.ech.size ∧ r ≤ f2.piv.size ∧
    64 ≤ f2.odd.size ∧ 64 ≤ f2.even.size ∧ a + 1 ≤ f2.usedWt.size ∧
    -- Echelon basis `ech[0..ell-1]` spans `V_ell = span_{𝔽₂}(supp(brows 0), ..., supp(brows (ell-1)))`
    (∀ i < ell, ∀ c ≥ a, bitAt32 f2.ech[i]! c = false) ∧
    (∀ i < ell, f2.ech[i]! ≠ 0) ∧
    (∀ i < ell, f2.piv[i]! = (1 : UInt32) <<< UInt32.ofNat (msbIdx32 f2.ech[i]!)) ∧
    (∀ i j, i < j → j < ell → bitAt32 f2.ech[j]! (msbIdx32 f2.ech[i]!) = false) ∧
    Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a f2.ech[i.1]!) =
      Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) ∧
    -- `brows[0..ell-1]` supports are linearly independent over `𝔽₂`
    LinearIndependent (ZMod 2) (fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) ∧
    -- `odd[0..2^(ell-1)-1]` and `even[0..2^(ell-1)-1]` enumerate ALL odd and even vectors of `V_ell` without duplicates!
    (∀ k < 2 ^ (ell - 1), (∀ c ≥ a, bitAt32 f2.odd[k]! c = false) ∧ (popcount32 f2.odd[k]!).toNat % 2 = 1 ∧
      maskToF2 a f2.odd[k]! ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp)) ∧
    (∀ k < 2 ^ (ell - 1), (∀ c ≥ a, bitAt32 f2.even[k]! c = false) ∧ (popcount32 f2.even[k]!).toNat % 2 = 0 ∧
      maskToF2 a f2.even[k]! ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp)) ∧
    (∀ k1 k2, k1 < 2 ^ (ell - 1) → k2 < 2 ^ (ell - 1) → f2.odd[k1]! = f2.odd[k2]! → k1 = k2) ∧
    (∀ k1 k2, k1 < 2 ^ (ell - 1) → k2 < 2 ^ (ell - 1) → f2.even[k1]! = f2.even[k2]! → k1 = k2) ∧
    -- Every odd-weight vector in `V_ell` appears in `odd[0..2^(ell-1)-1]`!
    (∀ m : UInt32, (∀ c ≥ a, bitAt32 m c = false) → (popcount32 m).toNat % 2 = 1 →
      maskToF2 a m ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) →
      ∃ k < 2 ^ (ell - 1), f2.odd[k]! = m) ∧
    -- `usedWt[u]` equals exact count of `k < 2^(ell-1)` with `popcount32 odd[k] = u`!
    (∀ u ≤ a, f2.usedWt[u]! = ((Finset.range (2 ^ (ell - 1))).filter fun k => (popcount32 f2.odd[k]!).toNat = u).card) ∧
    -- `curRiesz` upper-bounds the total `fIntVal` over EVERY odd support of `O(vS)` lying in `V_ell`!
    0 ≤ f2.curRiesz.toInt ∧ f2.curRiesz.toInt ≤ (2 ^ (ell - 1) : ℤ) * 60000000000 ∧
    (∀ S : Finset (Finset (Fin a)),
      (∀ s ∈ S, ∃ x ∈ (ternaryRels (fun c => v (C.S c))).filter (fun z => Odd (l1Weight z)),
        supp x = s ∧ ∃ k < 2 ^ (ell - 1), maskToFinset a f2.odd[k]! = s) →
      ((∑ s ∈ S, fIntVal a dNum dDen s.card : ℕ) : ℤ) ≤ f2.curRiesz.toInt)

/-- Key algebraic lemma: if `supp(h_0), ..., supp(h_{ell-1})` are linearly independent over `𝔽₂`,
then EVERY odd relation `x ∈ O(vS)` lying in `span_ℚ(hU_0..hU_{ell-1})` has
`suppVec(x) ∈ span_{𝔽₂}(supp(h_0), ..., supp(h_{ell-1}))`! -/
lemma supp_mem_f2Span_of_mem_ratSpan {a ell : ℕ} {hU : Fin ell → Fin a → ℤ}
    (hf2_li : LinearIndependent (ZMod 2) (fun i : Fin ell => fun c : Fin a => (hU i c : ZMod 2)))
    {x : Fin a → ℤ} (_hx_tern : ∀ c : Fin a, x c = -1 ∨ x c = 0 ∨ x c = 1)
    (hx_span : vecQ x ∈ Submodule.span ℚ (Set.range fun i : Fin ell => vecQ (hU i))) :
    (fun c : Fin a => (x c : ZMod 2)) ∈
      Submodule.span (ZMod 2) (Set.range fun i : Fin ell => fun c : Fin a => (hU i c : ZMod 2)) := by
  classical
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx_span
  rcases hx_span with ⟨q, hq⟩
  -- Clear denominators of `q : Fin ell →₀ ℚ`: find `d > 0` and `z : Fin ell → ℤ` with `d • x = ∑ i, z i • hU i`!
  let D : ℕ := ∏ i : Fin ell, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  let z0 : Fin ell → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hclear : ∀ c : Fin a, (D : ℤ) * x c = ∑ i : Fin ell, z0 i * hU i c := by
    intro c
    have hqc := congrFun hq c
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at hqc
    have hfull : (∑ i ∈ q.support, q i * (hU i c : ℚ)) = ∑ i : Fin ell, q i * (hU i c : ℚ) :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
    rw [hfull] at hqc
    have hmul : (D : ℚ) * (x c : ℚ) = ∑ i : Fin ell, (z0 i : ℚ) * (hU i c : ℚ) := by
      rw [← hqc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
      have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (q i).pos)
      have hrat : (D : ℚ) * q i = (z0 i : ℚ) := by
        dsimp only [z0]; rw [Int.cast_mul, Int.cast_natCast]
        have h1 : ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        conv_lhs => rw [← Rat.num_div_den (q i), ← h1]
        rw [mul_assoc, mul_div_left_comm, div_self hden_ne, mul_one, mul_comm]
      rw [← mul_assoc, hrat]
    exact_mod_cast hmul
  -- Divide out the highest power of 2 dividing `D` and all `z0 i`!
  -- Specifically, factor `2^k` out of `(D, z0)` so `¬(2 ∣ d' ∧ ∀ i, 2 ∣ z' i)`!
  have hprim : ∃ (d' : ℕ) (z' : Fin ell → ℤ),
      0 < d' ∧ (¬(2 ∣ d') ∨ ∃ i : Fin ell, ¬(2 ∣ z' i)) ∧
      ∀ c : Fin a, (d' : ℤ) * x c = ∑ i : Fin ell, z' i * hU i c := by
    -- Strong induction on `D`!
    have hrec : ∀ (m : ℕ), 0 < m → ∀ (z : Fin ell → ℤ),
        (∀ c : Fin a, (m : ℤ) * x c = ∑ i : Fin ell, z i * hU i c) →
        ∃ (d' : ℕ) (z' : Fin ell → ℤ),
          0 < d' ∧ (¬(2 ∣ d') ∨ ∃ i : Fin ell, ¬(2 ∣ z' i)) ∧
          ∀ c : Fin a, (d' : ℤ) * x c = ∑ i : Fin ell, z' i * hU i c := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm z hrel
        by_cases hall2 : 2 ∣ m ∧ ∀ i : Fin ell, 2 ∣ z i
        · rcases hall2 with ⟨⟨m', rfl⟩, hz2⟩
          have hm'_pos : 0 < m' := by omega
          have hm'_lt : m' < 2 * m' := by omega
          let z1 : Fin ell → ℤ := fun i => z i / 2
          have hrel1 : ∀ c : Fin a, (m' : ℤ) * x c = ∑ i : Fin ell, z1 i * hU i c := fun c => by
            have hc := hrel c
            have h2 : (2 : ℤ) * ((m' : ℤ) * x c) = (2 : ℤ) * ∑ i : Fin ell, z1 i * hU i c := by
              calc (2 : ℤ) * ((m' : ℤ) * x c) = ((2 * m' : ℕ) : ℤ) * x c := by push_cast; ring
                _ = ∑ i : Fin ell, z i * hU i c := hc
                _ = ∑ i : Fin ell, (2 : ℤ) * (z1 i * hU i c) := Finset.sum_congr rfl fun i _ => by
                    have hd := Int.mul_ediv_cancel' (hz2 i); dsimp only [z1]; rw [← mul_assoc, hd]
                _ = (2 : ℤ) * ∑ i : Fin ell, z1 i * hU i c := (Finset.mul_sum ..).symm
            omega
          exact ih m' hm'_lt hm'_pos z1 hrel1
        · push Not at hall2
          by_cases h2m : 2 ∣ m
          · exact ⟨m, z, hm, Or.inr (hall2 h2m), hrel⟩
          · exact ⟨m, z, hm, Or.inl h2m, hrel⟩
    exact hrec D hD_pos z0 hclear
  rcases hprim with ⟨d', z', _, hnot2, hrel'⟩
  -- `d'` MUST be odd (if `2 ∣ d'`, mod 2 gives `∑ (z' i : ZMod 2) • (hU i : ZMod 2) = 0`, contradicting `hf2_li`!)!
  have hd'_odd : (d' : ZMod 2) = 1 := by
    by_contra hne1
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hd0 : (d' : ZMod 2) = 0 := by rcases hz2 (d' : ZMod 2) with h | h; exact h; exact (hne1 h).elim
    have h2d : 2 ∣ d' := (ZMod.natCast_eq_zero_iff d' 2).mp hd0
    have hlin0 : ∑ i : Fin ell, (z' i : ZMod 2) • (fun c : Fin a => (hU i c : ZMod 2)) = 0 := by
      funext c
      have hcast := congrArg (fun u : ℤ => (u : ZMod 2)) (hrel' c)
      simp only [Int.cast_mul, Int.cast_natCast, hd0, zero_mul, Int.cast_sum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcast ⊢
      exact hcast.symm
    have hz0 := Fintype.linearIndependent_iff.mp hf2_li (fun i => (z' i : ZMod 2)) hlin0
    rcases hnot2 with h | ⟨i0, hi0⟩
    · exact h h2d
    · exact hi0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (z' i0) 2).mp (hz0 i0))
  have hx_eq : (fun c : Fin a => (x c : ZMod 2)) =
      ∑ i : Fin ell, (z' i : ZMod 2) • (fun c : Fin a => (hU i c : ZMod 2)) := by
    funext c
    have hcast := congrArg (fun u : ℤ => (u : ZMod 2)) (hrel' c)
    simp only [Int.cast_mul, Int.cast_natCast, hd'_odd, one_mul, Int.cast_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hcast ⊢
    exact hcast
  rw [hx_eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Fundamental `𝔽₂` Layer-Count Bound:**
In any `r`-dimensional rational subspace `span_ℚ(hU_0..hU_{m-1})` (`m ≤ r ≤ a`), the total number of
distinct odd-weight supports of elements in `O(vS) ∩ span_ℚ(hU_0..hU_{m-1})` is at most `2^(m - 1)`!
More generally, ANY `Finset` of odd-weight supports whose indicator vectors in `(ZMod 2)^a` lie in
`span_{𝔽₂}(b_0 mod 2, ..., b_{m-1} mod 2)` has cardinality `≤ 2^(m - 1)`! -/
lemma card_odd_supps_in_f2Span_le {a m : ℕ} (hm1 : 1 ≤ m)
    (W : Submodule (ZMod 2) (Fin a → ZMod 2)) (hdim : Module.finrank (ZMod 2) W ≤ m)
    (Sset : Finset (Finset (Fin a)))
    (hodd : ∀ S ∈ Sset, Odd S.card)
    (hmem : ∀ S ∈ Sset, (fun c : Fin a => if c ∈ S then (1 : ZMod 2) else 0) ∈ W) :
    Sset.card ≤ 2 ^ (m - 1) := by
  classical
  -- Map `S ↦ indic S ∈ W`: injective! And every `indic S` has `∑ c, indic S c = 1` (odd!).
  -- Consider linear functional `par : W →ₗ[ZMod 2] ZMod 2 := fun w => ∑ c, w.1 c`.
  -- Every `indic S` lies in `par⁻¹({1})` (a coset of `ker par`).
  -- If `Sset = ∅`, `0 ≤ 2^(m-1)`. Otherwise `par` is nonzero (hence surjective), so `finrank (ker par) = finrank W - 1 ≤ m - 1`,
  -- so `|par⁻¹({1})| = |ker par| = 2^(finrank (ker par)) ≤ 2^(m - 1)`!
  by_cases hemp : Sset = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨S0, hS0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
  let indic (S : Finset (Fin a)) : Fin a → ZMod 2 := fun c => if c ∈ S then 1 else 0
  have hindic_par : ∀ S ∈ Sset, ∑ c : Fin a, indic S c = 1 := fun S hS => by
    have h1 : ∑ c : Fin a, indic S c = (S.card : ZMod 2) := by
      simp [indic]
    rw [h1]; obtain ⟨q, hq⟩ := hodd S hS; rw [hq]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  let par : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => ∑ c : Fin a, w.1 c
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  let w0 : W := ⟨indic S0, hmem S0 hS0⟩
  have hw0_par : par w0 = 1 := hindic_par S0 hS0
  have hrange : LinearMap.range par = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 y with rfl | rfl
    · exact ⟨0, map_zero par⟩
    · exact ⟨w0, hw0_par⟩
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker par) ≤ m - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker par
    have hr1 : Module.finrank (ZMod 2) (LinearMap.range par) = 1 := by rw [hrange]; simp
    omega
  -- Map `S ∈ Sset` injectively into `LinearMap.ker par` via `S ↦ ⟨indic S, hmem⟩ - w0`!
  have hinj_ker : Sset.card ≤ Fintype.card (LinearMap.ker par) := by
    have hmap : Sset.card ≤ (Finset.univ : Finset (LinearMap.ker par)).card :=
      Finset.card_le_card_of_injOn
        (fun S => if hS : S ∈ Sset then ⟨⟨indic S, hmem S hS⟩ - w0, by
          rw [LinearMap.mem_ker, map_sub, hw0_par]
          change (∑ c : Fin a, indic S c) - 1 = 0
          rw [hindic_par S hS, sub_self]⟩ else 0)
        (fun _ _ => Finset.mem_univ _)
        (fun S1 h1 S2 h2 heq => by
          have h1' : S1 ∈ Sset := Finset.mem_coe.mp h1
          have h2' : S2 ∈ Sset := Finset.mem_coe.mp h2
          simp only [h1', h2', ↓reduceDIte] at heq
          have hsub : (⟨indic S1, hmem S1 h1'⟩ : W) - w0 = ⟨indic S2, hmem S2 h2'⟩ - w0 := congrArg Subtype.val heq
          have hind : indic S1 = indic S2 := congrArg Subtype.val (sub_left_inj.mp hsub)
          ext c
          have hc := congrFun hind c; dsimp only [indic] at hc
          by_cases hc1 : c ∈ S1 <;> by_cases hc2 : c ∈ S2 <;> simp [hc1, hc2] at hc ⊢)
    simpa using hmap
  calc Sset.card ≤ Fintype.card (LinearMap.ker par) := hinj_ker
    _ = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker par) := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker par)]; simp
    _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hker_dim

set_option maxHeartbeats 600000 in
/-- **Master `F2` Riesz Bound Lemma:**
Under `F2Inv ell dNum dDen C f2` with `f2.exact = true`, if `dNum / dDen ≤ rieszDelta n`, then
`f2.curRiesz + maxRemRiesz ell r a profile f2.usedWt binomA fInt > rieszRhs` MUST hold! -/
theorem f2Inv_riesz_gt {n r a dNum dDen ell : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20)
    (hdNum_le : dNum ≤ 20000) (hdDen_pos : 0 < dDen) (hdDen_le : dDen ≤ 10000)
    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    (profile binomA : Array Nat) (fInt : Array Int64) (rieszRhs : Int64)
    (hprof_sz : profile.size = r)
    (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))
    (hbinom_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → binomA[u]! = FastGenum.subspaceOddWtCap a (a - r) u)
    (hfInt_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → (fInt[u]!).toInt = (fIntVal a dNum dDen u : ℤ))
    (hrhs_eq : rieszRhs.toInt = ((dNum * 2 ^ a : ℕ) : ℤ))
    {f2 : F2State} (hf2 : F2Inv ell dNum dDen C f2) (hex : f2.exact = true) :
    f2.curRiesz + maxRemRiesz ell r a profile f2.usedWt binomA fInt > rieszRhs := by
  classical
  have hell1 := hf2.hell1
  have hell_r := hf2.hell_r
  obtain ⟨hmax, hech_sz, hpiv_sz, hodd_sz, heven_sz, hused_sz,
    hech_hi, hech_nz, hpiv_eq, hdiag, hech_span, hli_f2,
    hodd_spec, heven_spec, hodd_inj, heven_inj, hodd_surj, hused_eq,
    hcur_nn, hcur_ub, hcur_bd⟩ := hf2.hexact hex
  -- Use `RelationCapsCore.universal_support_dedup_riesz_le` on `vS = fun c => v (C.S c)`!
  let vS : Fin a → ℕ := fun c => v (C.S c)
  let hU : Fin r → Fin a → ℤ := fun k c => C.sg c * (C.brows k).vec c.1
  have hvS_pos : ∀ c, 0 < vS c := fun c => hv_pos (C.S c)
  have hvS_inj : Function.Injective vS := hv_inj.comp C.S.injective
  have hδ0 : 0 ≤ rieszDelta n := le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hδ
  have hdedup := RelationCaps.universal_support_dedup_riesz_le hvS_pos hvS_inj hδ0
  dsimp only at hdedup
  obtain ⟨K, hK_sub, hK_pair, hK_riesz⟩ := hdedup
  -- Since `rieszDelta n < O - E` (`C.hriesz_vS`), `∑ x ∈ K, (δ + wt x) / 2^(wt x) > δ`!
  have hK_gt_δ : rieszDelta n < ∑ x ∈ K, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    by_contra hle; push Not at hle
    exact not_le_of_gt C.hriesz_vS (hK_riesz hle)
  -- Hence also `d0 < ∑ x ∈ K, (d0 + wt x) / 2^(wt x)` where `d0 = dNum / dDen ≤ δ`!
  let d0 : ℝ := (dNum : ℝ) / (dDen : ℝ)
  have hK_gt_d0 : d0 < ∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    by_contra hle; push Not at hle
    -- If `∑ (d0 + wt x) / 2^wt ≤ d0`, then `d0 * ∑ 1/2^wt ≤ d0` (in fact `< d0` if `K ≠ ∅`),
    -- so `∑ 1/2^wt ≤ 1`, hence replacing `d0` by `δ ≥ d0` preserves `≤ δ`!
    have hsum_inv_le1 : (∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) ≤ 1 := by
      by_cases hKemp : K = ∅
      · rw [hKemp]; simp
      · have hd0_pos : 0 < d0 := by
          obtain ⟨x0, hx0⟩ := Finset.ne_empty_iff_nonempty.mp hKemp
          have hwt0 : 0 < (l1Weight x0 : ℝ) := by
            have hodd0 := (Finset.mem_filter.mp (hK_sub hx0)).2
            obtain ⟨q, hq⟩ := hodd0; exact_mod_cast (by omega : 0 < l1Weight x0)
          have hpos_term : 0 < (l1Weight x0 : ℝ) / (2 : ℝ) ^ l1Weight x0 := by positivity
          have hle_sum : (l1Weight x0 : ℝ) / (2 : ℝ) ^ l1Weight x0 ≤
              ∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
            calc (l1Weight x0 : ℝ) / (2 : ℝ) ^ l1Weight x0
                ≤ (d0 + (l1Weight x0 : ℝ)) / (2 : ℝ) ^ l1Weight x0 := by
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  have hd0_nn : 0 ≤ d0 := div_nonneg (Nat.cast_nonneg dNum) (Nat.cast_nonneg dDen)
                  linarith
              _ ≤ ∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
                  Finset.single_le_sum (f := fun x => (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)
                    (fun x _ => div_nonneg (by
                      have hd0_nn : 0 ≤ d0 := div_nonneg (Nat.cast_nonneg dNum) (Nat.cast_nonneg dDen)
                      have hwx_nn : (0 : ℝ) ≤ l1Weight x := Nat.cast_nonneg _
                      linarith) (by positivity)) hx0
          linarith
        have h1 : d0 * ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x ≤ d0 := by
          calc d0 * ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x
              = ∑ x ∈ K, d0 / (2 : ℝ) ^ l1Weight x := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            _ ≤ ∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := Finset.sum_le_sum fun x _ =>
                div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ l1Weight x := Nat.cast_nonneg _; linarith) (by positivity)
            _ ≤ d0 := hle
        nlinarith
    have hsplit : ∀ δ' : ℝ, (∑ x ∈ K, (δ' + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) - δ' =
        δ' * ((∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) - 1) + ∑ x ∈ K, (l1Weight x : ℝ) / (2 : ℝ) ^ l1Weight x := by
      intro δ'
      have : ∑ x ∈ K, (δ' + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          δ' * (∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) + ∑ x ∈ K, (l1Weight x : ℝ) / (2 : ℝ) ^ l1Weight x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hle_δ : (∑ x ∈ K, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) - rieszDelta n ≤
        (∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) - d0 := by
      rw [hsplit (rieszDelta n), hsplit d0]
      nlinarith
    linarith
  -- Convert `hK_gt_d0` to exact integer `fIntVal` sum over `Ksupps := K.image supp`!
  -- Each support `s ∈ Ksupps` has at most 2 vectors in `K` (`x` and `-x`, by `hK_pair`!)
  let Ksupps : Finset (Finset (Fin a)) := K.image supp
  have hK_le_supps : ((dNum * 2 ^ a : ℕ) : ℝ) < ((∑ s ∈ Ksupps, fIntVal a dNum dDen s.card : ℕ) : ℝ) := by
    have hdDenR : (0 : ℝ) < (dDen : ℝ) := by exact_mod_cast hdDen_pos
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have hmul : (dNum : ℝ) * (2 : ℝ) ^ a < ∑ x ∈ K, ((dNum : ℝ) + (l1Weight x : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - l1Weight x) := by
      have h1 := mul_lt_mul_of_pos_right hK_gt_d0 (mul_pos hdDenR h2a_pos)
      have hl : d0 * ((dDen : ℝ) * (2 : ℝ) ^ a) = (dNum : ℝ) * (2 : ℝ) ^ a := by
        dsimp only [d0]; field_simp [ne_of_gt hdDenR]
      rw [hl, Finset.sum_mul] at h1
      refine lt_of_lt_of_eq h1 (Finset.sum_congr rfl fun x hx => ?_)
      have hle_a : l1Weight x ≤ a := by
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx)).1).1)]
        simpa using Finset.card_le_univ (supp x)
      have hpow : (2 : ℝ) ^ a = (2 : ℝ) ^ l1Weight x * (2 : ℝ) ^ (a - l1Weight x) := by
        rw [← pow_add, Nat.add_sub_cancel' hle_a]
      dsimp only [d0]; rw [hpow]; field_simp [ne_of_gt hdDenR, show (2 : ℝ) ^ l1Weight x ≠ 0 by positivity]
    -- Group `K` by `supp x ∈ Ksupps`; each fiber has cardinality `≤ 2`!
    have hgroup : (∑ x ∈ K, ((dNum : ℝ) + (l1Weight x : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - l1Weight x)) ≤
        ∑ s ∈ Ksupps, (fIntVal a dNum dDen s.card : ℝ) := by
      have hpart := Finset.sum_fiberwise_of_maps_to (s := K) (t := Ksupps) (g := supp)
        (fun x hx => Finset.mem_image_of_mem supp hx)
        (fun x => ((dNum : ℝ) + (l1Weight x : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - l1Weight x))
      rw [← hpart]
      refine Finset.sum_le_sum fun s hs => ?_
      have hfib_wt : ∀ x ∈ K.filter (fun x => supp x = s), l1Weight x = s.card := fun x hx => by
        have h1 := Finset.mem_filter.mp hx
        rw [← h1.2, supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub h1.1)).1).1)]
      have hfib_card : (K.filter (fun x => supp x = s)).card ≤ 2 := by
        by_cases hemp : (K.filter (fun x => supp x = s)) = ∅
        · rw [hemp]; simp
        obtain ⟨x0, hx0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
        have hsub2 : K.filter (fun x => supp x = s) ⊆ {x0, -x0} := fun y hy => by
          have hyK := (Finset.mem_filter.mp hy).1; have hx0K := (Finset.mem_filter.mp hx0).1
          have hsupp_eq : supp y = supp x0 := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx0).2.symm
          have hsv : suppVec y = suppVec x0 := by
            funext c
            have h1 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hyK)).1).1 c
            have h2 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx0K)).1).1 c
            have hmem_iff : c ∈ supp y ↔ c ∈ supp x0 := by rw [hsupp_eq]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_iff
            simp only [suppVec]
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2] at hmem_iff ⊢
          rcases hK_pair x0 hx0K y hyK hsv.symm with rfl | rfl <;> simp
        calc (K.filter (fun x => supp x = s)).card ≤ ({x0, -x0} : Finset _).card := Finset.card_le_card hsub2
          _ ≤ 2 := Finset.card_le_two
      have hconst : ∑ x ∈ K.filter (fun x => supp x = s), ((dNum : ℝ) + (l1Weight x : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - l1Weight x) =
          ((K.filter (fun x => supp x = s)).card : ℝ) * (((dNum : ℝ) + (s.card : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - s.card)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun x hx => by rw [hfib_wt x hx]
      rw [hconst]; unfold fIntVal; push_cast
      have h2le : ((K.filter (fun x => supp x = s)).card : ℝ) ≤ 2 := by exact_mod_cast hfib_card
      have hnn : 0 ≤ ((dNum : ℝ) + (s.card : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - s.card) := by positivity
      nlinarith
    have hlt := lt_of_lt_of_le hmul hgroup
    push_cast at hlt ⊢; exact hlt
  have hK_gt_nat : dNum * 2 ^ a < ∑ s ∈ Ksupps, fIntVal a dNum dDen s.card := by exact_mod_cast hK_le_supps
  -- Partition `Ksupps` into `S_in` (in `U0 = {maskToFinset a odd[k] | k < 2^(ell-1)}`) and `S_out = Ksupps \ U0`!
  let U0 : Finset (Finset (Fin a)) := (Finset.range (2 ^ (ell - 1))).image fun k => maskToFinset a f2.odd[k]!
  let S_in : Finset (Finset (Fin a)) := Ksupps ∩ U0
  let S_out : Finset (Finset (Fin a)) := Ksupps \ U0
  have hpart_sum : ∑ s ∈ Ksupps, fIntVal a dNum dDen s.card =
      (∑ s ∈ S_in, fIntVal a dNum dDen s.card) + ∑ s ∈ S_out, fIntVal a dNum dDen s.card := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun s h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
    congr 1; ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  -- Part 1: `∑_{s ∈ S_in} fIntVal ≤ f2.curRiesz`!
  have hSin_le : ((∑ s ∈ S_in, fIntVal a dNum dDen s.card : ℕ) : ℤ) ≤ f2.curRiesz.toInt := by
    apply hcur_bd S_in
    intro s hs
    have hsK := (Finset.mem_inter.mp hs).1
    have hsU := (Finset.mem_inter.mp hs).2
    obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hsK
    obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hsU
    exact ⟨x, hK_sub hxK, rfl, k, Finset.mem_range.mp hk, hkeq⟩
  -- Part 2: `∑_{s ∈ S_out} fIntVal ≤ maxRemRiesz`!
  -- Assign each `s ∈ S_out` to the SMALLEST `m` (`ell ≤ m < r`) such that its representative `x ∈ K` lies in `span_ℚ(hU_0..hU_m)`!
  have hSout_rep : ∀ s ∈ S_out, ∃ x ∈ K, supp x = s := fun s hs =>
    Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1
  let repS (s : Finset (Fin a)) : Fin a → ℤ := if hs : s ∈ S_out then (hSout_rep s hs).choose else 0
  have hrepS_spec : ∀ s (hs : s ∈ S_out), repS s ∈ K ∧ supp (repS s) = s := fun s hs => by
    simp only [repS, hs, ↓reduceDIte]; exact (hSout_rep s hs).choose_spec
  -- Every `s ∈ S_out` has `repS s ∉ span_ℚ(hU_0..hU_{ell-1})`!
  have hrepS_not_pre : ∀ s ∈ S_out,
      vecQ (repS s) ∉ Submodule.span ℚ (Set.range fun j : Fin ell => vecQ (hU ⟨j.1, by omega⟩)) := by
    intro s hs hmem
    obtain ⟨hxK, hx_supp⟩ := hrepS_spec s hs
    have hxO := hK_sub hxK
    have hx_tern := (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
    -- By `supp_mem_f2Span_of_mem_ratSpan`, `maskToF2` of `s` lies in `V_ell`!
    have hli_hU : LinearIndependent (ZMod 2) (fun j : Fin ell => fun c : Fin a => (hU ⟨j.1, by omega⟩ c : ZMod 2)) := by
      convert hli_f2 using 1; funext j
      exact (maskToF2_bitRow_supp (C.hvalid ⟨j.1, by omega⟩).1 C.sg C.hsg).symm
    have hf2_mem := supp_mem_f2Span_of_mem_ratSpan hli_hU hx_tern hmem
    -- Build UInt32 mask `ms` for `s` and apply `hodd_surj` -> `s ∈ U0`, contradicting `s ∈ S_out`!
    let ms : UInt32 := (Finset.univ.filter (· ∈ s)).fold (· ||| ·) 0 fun c => (1 : UInt32) <<< UInt32.ofNat c.1
    -- Even simpler: use `mkBitRow a (fun c => if c ∈ s then 1 else 0)`!
    let brs := mkBitRow a (fun c : Fin a => if c ∈ s then 1 else 0)
    have hbrs := mkBitRow_spec ha20 (fun c : Fin a => if c ∈ s then 1 else 0) (fun c => by split_ifs <;> simp)
    have hbrs_hi : ∀ c ≥ a, bitAt32 brs.supp c = false := fun c hc => by
      dsimp only [BitRow.supp]; rw [bitAt32_or, (hbrs.1.hiZero c hc).1, (hbrs.1.hiZero c hc).2]; rfl
    have hbrs_set : maskToFinset a brs.supp = s := by
      rw [maskToFinset_bitRow_supp hbrs.1]; ext c
      unfold supp BitRow.vecFin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbrs.2 c]
      by_cases hcs : c ∈ s <;> simp [hcs]
    have hbrs_f2 : maskToF2 a brs.supp = fun c : Fin a => (repS s c : ZMod 2) := by
      funext c; simp only [maskToF2]
      have hiff : bitAt32 brs.supp c.1 = true ↔ c ∈ s := by
        have := Finset.ext_iff.mp hbrs_set c
        simpa [maskToFinset] using this
      rw [← hx_supp] at hiff
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      rcases hx_tern c with h' | h' | h'
      · have ht : bitAt32 brs.supp c.1 = true := hiff.mpr (by omega)
        have hm1 : (-1 : ZMod 2) = 1 := by decide
        simp [ht, h', hm1]
      · have hf : bitAt32 brs.supp c.1 = false := Bool.eq_false_iff.mpr (fun h => by have := hiff.mp h; omega)
        simp [hf, h']
      · have ht : bitAt32 brs.supp c.1 = true := hiff.mpr (by omega)
        simp [ht, h']
    have hbrs_odd : (popcount32 brs.supp).toNat % 2 = 1 := by
      rw [← maskToFinset_card ha20 hbrs_hi, hbrs_set, ← hx_supp,
        supp_card_eq_l1Weight (mem_ternaryBox.mpr hx_tern)]
      exact Nat.odd_iff.mp (Finset.mem_filter.mp hxO).2
    have hbrs_span : maskToF2 a brs.supp ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) := by
      rw [hbrs_f2]
      have heq_rng : (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) =
          Set.range fun j : Fin ell => fun c : Fin a => (hU ⟨j.1, by omega⟩ c : ZMod 2) := by
        congr 1; funext j; exact maskToF2_bitRow_supp (C.hvalid ⟨j.1, by omega⟩).1 C.sg C.hsg
      rw [heq_rng]; exact hf2_mem
    obtain ⟨k, hk, hkeq⟩ := hodd_surj brs.supp hbrs_hi hbrs_odd hbrs_span
    have hsU : s ∈ U0 := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [hkeq, hbrs_set]⟩
    exact (Finset.mem_sdiff.mp hs).2 hsU
  -- For each `s ∈ S_out`, let `layer s` be the unique `m ∈ [ell, r)` with `repS s ∈ span(0..m) \ span(0..m-1)`!
  have hlayer_ex : ∀ s ∈ S_out, ∃ m : ℕ, ∃ hm : ell ≤ m ∧ m < r,
      vecQ (repS s) ∈ Submodule.span ℚ (Set.range fun j : Fin (m + 1) => vecQ (hU ⟨j.1, by have := hm.2; omega⟩)) ∧
      vecQ (repS s) ∉ Submodule.span ℚ (Set.range fun j : Fin m => vecQ (hU ⟨j.1, by have := hm.2; omega⟩)) := by
    intro s hs
    have hfull : vecQ (repS s) ∈ Submodule.span ℚ (Set.range fun j : Fin r => vecQ (hU j)) :=
      C.hgreedy_unsign.2.2.1 (repS s) (hK_sub (hrepS_spec s hs).1)
    have hex : ∃ m : ℕ, ∃ hm : m ≤ r,
        vecQ (repS s) ∈ Submodule.span ℚ (Set.range fun j : Fin m => vecQ (hU ⟨j.1, by omega⟩)) :=
      ⟨r, le_rfl, hfull⟩
    let m1 := Nat.find hex
    obtain ⟨hm1_le, hm1_mem⟩ := Nat.find_spec hex
    have hm1_gt : ell < m1 := by
      by_contra hle; push Not at hle
      apply hrepS_not_pre s hs
      refine Submodule.span_mono ?_ hm1_mem
      rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1, by omega⟩, rfl⟩
    have hm1_min : vecQ (repS s) ∉ Submodule.span ℚ (Set.range fun j : Fin (m1 - 1) => vecQ (hU ⟨j.1, by omega⟩)) := by
      intro hm'; exact Nat.find_min hex (by omega : m1 - 1 < m1) ⟨by omega, hm'⟩
    refine ⟨m1 - 1, ⟨by omega, by omega⟩, ?_, hm1_min⟩
    have hEq : m1 - 1 + 1 = m1 := by omega
    convert hm1_mem using 1
    congr 1; ext z; simp only [Set.mem_range]; constructor <;> (rintro ⟨j, rfl⟩; exact ⟨⟨j.1, by omega⟩, rfl⟩)
  let layer (s : Finset (Fin a)) : ℕ := if hs : s ∈ S_out then (hlayer_ex s hs).choose else r
  let cM (m u : ℕ) : ℕ := (S_out.filter fun s => layer s = m ∧ s.card = u).card
  -- Verify ALL 3 hypotheses of `maxRemRiesz_sound` for `cM`!
  -- (a) Support condition: by greediness at `layer s = m`, `s.card ≥ profile[m]!`!
  have hcM_supp : ∀ m u, ell ≤ m → m < r → cM m u > 0 → profile[m]! ≤ u ∧ u ≤ a ∧ u % 2 = 1 := by
    intro m u hm1 hmr hpos
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    have hsOut := (Finset.mem_filter.mp hs).1
    have ⟨hlay, hcard⟩ := (Finset.mem_filter.mp hs).2
    have hspec := (hlayer_ex s hsOut).choose_spec
    have hm_eq : (hlayer_ex s hsOut).choose = m := by simpa [layer, hsOut] using hlay
    rw [hm_eq] at hspec
    obtain ⟨hxK, hx_supp⟩ := hrepS_spec s hsOut
    have hgr := C.hgreedy_unsign.2.2.2 ⟨m, hmr⟩ (repS s) (hK_sub hxK) hspec.2.2
    have hwt_m : l1Weight (hU ⟨m, hmr⟩) = profile[m]! := by
      rw [hprof_eq m hmr, ← (C.hvalid ⟨m, hmr⟩).2, (C.hvalid ⟨m, hmr⟩).1.wt_eq_sum_natAbs]
      unfold l1Weight hU; refine Finset.sum_congr rfl fun c _ => ?_
      rcases C.hsg c with hs' | hs' <;> simp [hs']
    have hwt_x : l1Weight (repS s) = u := by
      conv_rhs => rw [← hcard, ← hx_supp]
      exact (supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1)).symm
    have hodd_x := (Finset.mem_filter.mp (hK_sub hxK)).2
    have hle_a : u ≤ a := by rw [← hcard]; simpa using Finset.card_le_univ s
    rw [hwt_m, hwt_x] at hgr
    exact ⟨by omega, hle_a, Nat.odd_iff.mp (hwt_x ▸ hodd_x)⟩
  -- (b) Availability condition via `card_supps_le_fg_hyperplaneOddWtCap` on `(S_out ∪ U0)_u`!
  have hsat_r := exists_saturated_basis_with_index (le_of_lt hra) C.hgreedy_unsign.2.1 (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (C.hgreedy_unsign.1 k)).1).2)
  obtain ⟨bSat, _, _, _, _, _, _, hbSat, _, _⟩ := hsat_r
  have hcM_avail : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 →
      (∑ m ∈ Finset.Ico ell r, cM m u) ≤ binomA[u]! - min binomA[u]! f2.usedWt[u]! := by
    intro u hua hu3 huodd
    rw [hbinom_eq u hua hu3 huodd]
    have hsum_cM : ∑ m ∈ Finset.Ico ell r, cM m u = (S_out.filter fun s => s.card = u).card := by
      have hbi : S_out.filter (fun s => s.card = u) =
          (Finset.Ico ell r).biUnion fun m => S_out.filter fun s => layer s = m ∧ s.card = u := by
        ext s; simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
        constructor
        · rintro ⟨hs, hc⟩
          have hsp := (hlayer_ex s hs).choose_spec
          exact ⟨layer s, ⟨by simpa [layer, hs] using hsp.1.1, by simpa [layer, hs] using hsp.1.2⟩, hs, rfl, hc⟩
        · rintro ⟨_, _, hs, _, hc⟩; exact ⟨hs, hc⟩
      rw [hbi, Finset.card_biUnion]
      intro m1 _ m2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hsum_cM]
    -- Disjoint union `(S_out.filter (card=u)) ∪ (U0.filter (card=u))` has card `≤ hyperplaneOddWtCap a (a - r) u`!
    let Su := (S_out.filter fun s => s.card = u) ∪ (U0.filter fun s => s.card = u)
    have hdisj : Disjoint (S_out.filter fun s => s.card = u) (U0.filter fun s => s.card = u) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hU0_u_card : (U0.filter fun s => s.card = u).card = f2.usedWt[u]! := by
      rw [hused_eq u hua]
      symm
      refine Finset.card_bij (fun k _ => maskToFinset a f2.odd[k]!) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk.1, rfl⟩, ?_⟩
        rw [maskToFinset_card ha20 (hodd_spec k hk.1).1, hk.2]
      · intro k1 h1 k2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
        exact hodd_inj k1 k2 h1.1 h2.1 (maskToFinset_inj (hodd_spec k1 h1.1).1 (hodd_spec k2 h2.1).1 heq)
      · intro s hs
        simp only [Finset.mem_filter] at hs
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs.1
        have hk_lt := Finset.mem_range.mp hk
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, by rw [← maskToFinset_card ha20 (hodd_spec k hk_lt).1, hs.2]⟩, rfl⟩
    have hSu_le : Su.card ≤ FastGenum.subspaceOddWtCap a (a - r) u := by
      apply card_supps_le_fg_subspaceOddWtCap ha20 hr1 hra (Nat.odd_iff.mpr huodd) hua C.hgreedy_unsign.2.1
        (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (C.hgreedy_unsign.1 k)).1).2) Su
        (fun s hs => by rcases Finset.mem_union.mp hs with h | h <;> exact (Finset.mem_filter.mp h).2)
      refine ⟨bSat, hbSat, fun s hs w hw => ?_⟩
      -- Helper: any `z` in `span_ℚ hU` satisfies `∑ c, w c * (z c : ZMod 2) = 0`!
      have horth_z : ∀ z : Fin a → ℤ, vecQ z ∈ Submodule.span ℚ (Set.range fun k => vecQ (hU k)) →
          ∑ i : Fin a, w i * (z i : ZMod 2) = 0 := by
        intro z hz
        obtain ⟨c, hc⟩ := hbSat z hz
        have hzi : ∀ i : Fin a, (z i : ZMod 2) = ∑ k : Fin r, (c k : ZMod 2) * (bSat k i : ZMod 2) := fun i => by
          have := congrFun hc i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          rw [this]; push_cast; rfl
        calc ∑ i : Fin a, w i * (z i : ZMod 2)
            = ∑ i : Fin a, ∑ k : Fin r, (c k : ZMod 2) * (w i * (bSat k i : ZMod 2)) :=
              Finset.sum_congr rfl fun i _ => by rw [hzi i, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin r, (c k : ZMod 2) * (∑ i : Fin a, w i * (bSat k i : ZMod 2)) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
          _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hw k, mul_zero]
      rcases Finset.mem_union.mp hs with hsO | hsU
      · have hsOut := (Finset.mem_filter.mp hsO).1
        obtain ⟨hxK, hx_supp⟩ := hrepS_spec s hsOut
        have hx_tern := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1
        have hsum1 : ∑ i ∈ s, w i = ∑ i : Fin a, w i * (repS s i : ZMod 2) := by
          conv_lhs => rw [← hx_supp]
          unfold supp; rw [Finset.sum_filter]
          have hm1 : (-1 : ZMod 2) = 1 := by decide
          refine Finset.sum_congr rfl fun i _ => by rcases hx_tern i with h' | h' | h' <;> simp [h', hm1]
        rw [hsum1]; exact horth_z (repS s) (C.hgreedy_unsign.2.2.1 (repS s) (hK_sub hxK))
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hsU).1
        have hk_lt := Finset.mem_range.mp hk
        have hmem_span := (hodd_spec k hk_lt).2.2
        have hsum1 : ∑ i ∈ maskToFinset a f2.odd[k]!, w i = ∑ i : Fin a, w i * maskToF2 a f2.odd[k]! i := by
          unfold maskToFinset maskToF2; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => by cases bitAt32 f2.odd[k]! i.1 <;> simp
        rw [hsum1]
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
        rcases hmem_span with ⟨c, hc⟩
        have hpt : ∀ i : Fin a, maskToF2 a f2.odd[k]! i =
            c.sum fun j a => a * (hU ⟨j.1, by omega⟩ i : ZMod 2) := fun i => by
          have := congrFun hc i
          simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          rw [← this]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [maskToF2_bitRow_supp (C.hvalid ⟨j.1, by omega⟩).1 C.sg C.hsg]
        simp_rw [hpt, Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hfact : ∑ i : Fin a, w i * (c j * (hU ⟨j.1, by omega⟩ i : ZMod 2)) =
            c j * ∑ i : Fin a, w i * (hU ⟨j.1, by omega⟩ i : ZMod 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hfact, horth_z (hU ⟨j.1, by omega⟩) (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩), mul_zero]
    rw [Finset.card_union_of_disjoint hdisj, hU0_u_card] at hSu_le
    omega
  -- (c) Cumulative layer bound: for every `t ∈ [ell, r]`, `|U0| + ∑_{m ∈ [ell, t)} ∑_u cM m u ≤ 2^(t - 1)`!
  have hcM_cum : ∀ t, ell ≤ t → t ≤ r →
      (∑ m ∈ Finset.Ico ell t, ∑ u ∈ Finset.range (a + 1), cM m u) ≤ ∑ m ∈ Finset.Ico ell t, 2 ^ (m - 1) := by
    intro t ht1 ht2
    -- Notice `∑_{m ∈ [ell, t)} 2^(m-1) = 2^(t-1) - 2^(ell-1)`!
    have hgeom : 2 ^ (ell - 1) + ∑ m ∈ Finset.Ico ell t, 2 ^ (m - 1) = 2 ^ (t - 1) := by
      induction t with
      | zero => omega
      | succ t' iht =>
        by_cases he : ell = t' + 1
        · subst he; simp
        · have hIco : Finset.Ico ell (t' + 1) = insert t' (Finset.Ico ell t') := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          have h1 := iht (by omega) (by omega)
          have hpow : 2 ^ (t' + 1 - 1) = 2 ^ (t' - 1) + 2 ^ (t' - 1) := by
            have : t' + 1 - 1 = (t' - 1) + 1 := by omega
            rw [this, pow_succ]; ring
          omega
    -- Collect `St := S_out.filter (fun s => ell ≤ layer s ∧ layer s < t)` and `T := St ∪ U0`!
    let St := S_out.filter fun s => ell ≤ layer s ∧ layer s < t
    have hsum_St : ∑ m ∈ Finset.Ico ell t, ∑ u ∈ Finset.range (a + 1), cM m u = St.card := by
      have hbi : St = (Finset.Ico ell t).biUnion fun m =>
          (Finset.range (a + 1)).biUnion fun u => S_out.filter fun s => layer s = m ∧ s.card = u := by
        ext s; simp only [St, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨hs, h1, h2⟩
          exact ⟨layer s, ⟨h1, h2⟩, s.card, by have := Finset.card_le_univ s; simp at this; omega, hs, rfl, rfl⟩
        · rintro ⟨m, ⟨h1, h2⟩, _, _, hs, hm, _⟩; exact ⟨hs, by omega, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.card_biUnion]
        intro u1 _ u2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      · intro m1 _ m2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, _, _, hm1, _⟩; rcases h2 with ⟨_, _, _, hm2, _⟩
        exact hne (hm1.symm.trans hm2)
    rw [hsum_St]
    -- Every `s ∈ St ∪ U0` lies in `span_{𝔽₂}(b_t mod 2)` where `b_t` is a saturated basis of `span_ℚ(hU_0..hU_{t-1})`!
    have hli_t : LinearIndependent ℚ (fun k : Fin t => vecQ (hU ⟨k.1, by omega⟩)) :=
      C.hgreedy_unsign.2.1.comp (fun k : Fin t => ⟨k.1, by omega⟩) (fun _ _ h => Fin.ext (Fin.mk.inj h))
    obtain ⟨bt, _, _, _, _, _, _, hbt_sat, _, _⟩ := exists_saturated_basis_with_index (by omega : t ≤ a) hli_t
      (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (C.hgreedy_unsign.1 ⟨k.1, by omega⟩)).1).2)
    let Wt : Submodule (ZMod 2) (Fin a → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range fun k : Fin t => fun c : Fin a => (bt k c : ZMod 2))
    have hWt_dim : Module.finrank (ZMod 2) Wt ≤ t :=
      le_trans (finrank_span_le_card (Set.range fun k : Fin t => fun c : Fin a => (bt k c : ZMod 2)))
        (by simpa using Finset.card_image_le (f := fun k : Fin t => fun c : Fin a => (bt k c : ZMod 2)) (s := Finset.univ))
    have hdisj_t : Disjoint St U0 := Finset.disjoint_left.mpr fun s h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 h2
    have hU0_card : U0.card = 2 ^ (ell - 1) := by
      dsimp only [U0]
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro k1 h1 k2 h2 heq
      exact hodd_inj k1 k2 (Finset.mem_range.mp h1) (Finset.mem_range.mp h2)
        (maskToFinset_inj (hodd_spec k1 (Finset.mem_range.mp h1)).1 (hodd_spec k2 (Finset.mem_range.mp h2)).1 heq)
    have hT_le : (St ∪ U0).card ≤ 2 ^ (t - 1) := by
      apply card_odd_supps_in_f2Span_le (by omega) Wt hWt_dim
      · intro s hs
        rcases Finset.mem_union.mp hs with hs1 | hs2
        · obtain ⟨hxK, hx_supp⟩ := hrepS_spec s (Finset.mem_filter.mp hs1).1
          rw [← hx_supp, supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1)]
          exact (Finset.mem_filter.mp (hK_sub hxK)).2
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs2
          rw [maskToFinset_card ha20 (hodd_spec k (Finset.mem_range.mp hk)).1]
          exact Nat.odd_iff.mpr (hodd_spec k (Finset.mem_range.mp hk)).2.1
      · intro s hs
        -- Helper: any `z` in `span_ℚ(hU_0..hU_{t-1})` has `(fun c => (z c : ZMod 2)) ∈ Wt`!
        have hz_in_Wt : ∀ z : Fin a → ℤ,
            vecQ z ∈ Submodule.span ℚ (Set.range fun k : Fin t => vecQ (hU ⟨k.1, by omega⟩)) →
            (fun c : Fin a => (z c : ZMod 2)) ∈ Wt := by
          intro z hz
          obtain ⟨c, hc⟩ := hbt_sat z hz
          have heq : (fun i : Fin a => (z i : ZMod 2)) = ∑ k : Fin t, (c k : ZMod 2) • (fun i : Fin a => (bt k i : ZMod 2)) := by
            funext i; have := congrFun hc i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
            rw [this]; push_cast; rfl
          rw [heq]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        rcases Finset.mem_union.mp hs with hs1 | hs2
        · have hsOut := (Finset.mem_filter.mp hs1).1
          have hlay_lt := (Finset.mem_filter.mp hs1).2.2
          have hsp := (hlayer_ex s hsOut).choose_spec
          have hm_lt : (hlayer_ex s hsOut).choose < t := by simpa [layer, hsOut] using hlay_lt
          obtain ⟨hxK, hx_supp⟩ := hrepS_spec s hsOut
          have hx_tern := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1
          have hind : (fun c : Fin a => if c ∈ s then (1 : ZMod 2) else 0) = fun c : Fin a => (repS s c : ZMod 2) := by
            funext c
            conv_lhs => rw [← hx_supp]
            unfold supp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hm1 : (-1 : ZMod 2) = 1 := by decide
            rcases hx_tern c with h' | h' | h' <;> simp [h', hm1]
          rw [hind]
          apply hz_in_Wt (repS s)
          refine Submodule.span_mono ?_ hsp.2.1
          rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1, by omega⟩, rfl⟩
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs2
          have hk_lt := Finset.mem_range.mp hk
          have hind : (fun c : Fin a => if c ∈ maskToFinset a f2.odd[k]! then (1 : ZMod 2) else 0) =
              maskToF2 a f2.odd[k]! := by
            funext c; simp [maskToFinset, maskToF2]
          rw [hind]
          have hmem_span := (hodd_spec k hk_lt).2.2
          refine Submodule.span_le.mpr ?_ hmem_span
          rintro _ ⟨j, rfl⟩
          dsimp only
          rw [maskToF2_bitRow_supp (C.hvalid ⟨j.1, by omega⟩).1 C.sg C.hsg]
          exact hz_in_Wt (hU ⟨j.1, by omega⟩) (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩)
    rw [Finset.card_union_of_disjoint hdisj_t, hU0_card] at hT_le
    omega
  -- Apply `maxRemRiesz_sound`!
  have hrem := maxRemRiesz_sound hr1 hr7 ha20 hell1 hdNum_le hdDen_le profile f2.usedWt binomA fInt hprof_sz
    (fun i hi => by rw [hprof_eq i hi]; have := C.hwt_ge3 ⟨i, hi⟩; exact ⟨this.1, this.2.1, Nat.odd_iff.mp this.2.2⟩)
    (fun i j hij hj => by rw [hprof_eq i (by omega), hprof_eq j hj]; exact C.hmono ⟨i, by omega⟩ ⟨j, hj⟩ hij)
    hfInt_eq cM hcM_supp hcM_avail hcM_cum
  -- Sum over `S_out` equals `∑_{m ∈ [ell, r)} ∑_u cM m u * fIntVal a dNum dDen u`!
  have hSout_sum : (∑ s ∈ S_out, fIntVal a dNum dDen s.card) =
      ∑ m ∈ Finset.Ico ell r, ∑ u ∈ Finset.range (a + 1), cM m u * fIntVal a dNum dDen u := by
    have hbi : S_out = (Finset.Ico ell r).biUnion fun m =>
        (Finset.range (a + 1)).biUnion fun u => S_out.filter fun s => layer s = m ∧ s.card = u := by
      ext s; simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hs
        have hsp := (hlayer_ex s hs).choose_spec
        exact ⟨layer s, ⟨by simpa [layer, hs] using hsp.1.1, by simpa [layer, hs] using hsp.1.2⟩,
          s.card, by have := Finset.card_le_univ s; simp at this; omega, hs, rfl, rfl⟩
      · rintro ⟨_, _, _, _, hs, _, _⟩; exact hs
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        have hconst : ∑ s ∈ S_out.filter (fun s => layer s = m ∧ s.card = u), fIntVal a dNum dDen s.card =
            ∑ _s ∈ S_out.filter (fun s => layer s = m ∧ s.card = u), fIntVal a dNum dDen u :=
          Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2.2]
        rw [hconst, Finset.sum_const, smul_eq_mul]
      · intro u1 _ u2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    · intro m1 _ m2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _, _, hm1, _⟩; rcases h2 with ⟨_, _, _, hm2, _⟩
      exact hne (hm1.symm.trans hm2)
  -- Combine `hSin_le` + `hrem` + `hK_gt_nat` with ZERO Int64 overflow!
  have hpow64 : (2 ^ (ell - 1) : ℤ) ≤ 64 := by
    have : 2 ^ (ell - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast (show 2 ^ (ell - 1) ≤ 64 by omega)
  have hadd_i64 : (f2.curRiesz + maxRemRiesz ell r a profile f2.usedWt binomA fInt).toInt =
      f2.curRiesz.toInt + (maxRemRiesz ell r a profile f2.usedWt binomA fInt).toInt :=
    int64_toInt_add (by nlinarith) (by nlinarith)
  change rieszRhs < f2.curRiesz + maxRemRiesz ell r a profile f2.usedWt binomA fInt
  rw [Int64.lt_iff_toInt_lt, hadd_i64, hrhs_eq]
  have hK_gt_Z : ((dNum * 2 ^ a : ℕ) : ℤ) < ((∑ s ∈ Ksupps, fIntVal a dNum dDen s.card : ℕ) : ℤ) := by
    exact_mod_cast hK_gt_nat
  rw [hpart_sum, Nat.cast_add, hSout_sum] at hK_gt_Z
  linarith [hSin_le, hrem.2.1]

/-- Initial level-1 `F2Inv` for `initProfile`. -/
theorem f2Inv_init {n r a dNum dDen : ℕ}
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (ha20 : a ≤ 20)
    (hdNum_le : dNum ≤ 20000) (hdDen_le : dDen ≤ 10000)
    (fInt : Array Int64)
    (hfInt_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → (fInt[u]!).toInt = (fIntVal a dNum dDen u : ℤ)) :
    let w0 := l1Weight (h ⟨0, hr1⟩)
    let s0Mask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat w0) - 1
    let f2 : F2State := {
      exact := true
      ech := (Array.replicate r (0 : UInt32)).set! 0 s0Mask
      piv := (Array.replicate r (0 : UInt32)).set! 0 ((1 : UInt32) <<< UInt32.ofNat (msbIdx32 s0Mask))
      odd := (Array.replicate 64 (0 : UInt32)).set! 0 s0Mask
      even := Array.replicate 64 (0 : UInt32)
      usedWt := (Array.replicate (a + 1) 0).set! w0 1
      curRiesz := fInt[w0]!
    }
    F2Inv 1 dNum dDen C f2 := by
  intro w0 s0Mask f2
  obtain ⟨hw3, hwa, hwodd⟩ := C.hwt_ge3 ⟨0, hr1⟩
  have hbr0 := (C.hrow0 hr1).2
  have hs0_eq : (C.brows ⟨0, hr1⟩).supp = s0Mask := by
    rw [hbr0]; simp [BitRow.supp, UInt32.or_zero, s0Mask, w0]
  have hs0_bit : ∀ c, bitAt32 s0Mask c = decide (c < w0) := fun c => bitAt32_mask_lt (by omega)
  have hs0_hi : ∀ c ≥ a, bitAt32 s0Mask c = false := fun c hc => by rw [hs0_bit c]; simp [show ¬(c < w0) by omega]
  have hs0_nz : s0Mask ≠ 0 := by
    intro h0; have := congrArg (fun z => bitAt32 z 0) h0
    rw [hs0_bit 0, bitAt32_zero] at this; simp [show 0 < w0 by omega] at this
  have hs0_pc : (popcount32 s0Mask).toNat = w0 := by
    rw [← hs0_eq]; dsimp only [BitRow.supp]; rw [← (C.hvalid ⟨0, hr1⟩).1.wtEq]; exact (C.hvalid ⟨0, hr1⟩).2
  have hech0 : f2.ech[0]! = s0Mask := by
    dsimp only [f2]; simp only [Array.set!_eq_setIfInBounds]
    have hlt : 0 < (Array.replicate r (0 : UInt32)).size := by simp; omega
    have hlt' : 0 < ((Array.replicate r (0 : UInt32)).setIfInBounds 0 s0Mask).size := by rw [Array.size_setIfInBounds]; exact hlt
    rw [getElem!_pos _ 0 hlt', Array.getElem_setIfInBounds (hj := hlt)]; simp
  have hpiv0 : f2.piv[0]! = (1 : UInt32) <<< UInt32.ofNat (msbIdx32 s0Mask) := by
    dsimp only [f2]; simp only [Array.set!_eq_setIfInBounds]
    have hlt : 0 < (Array.replicate r (0 : UInt32)).size := by simp; omega
    have hlt' : 0 < ((Array.replicate r (0 : UInt32)).setIfInBounds 0 ((1 : UInt32) <<< UInt32.ofNat (msbIdx32 s0Mask))).size := by
      rw [Array.size_setIfInBounds]; exact hlt
    rw [getElem!_pos _ 0 hlt', Array.getElem_setIfInBounds (hj := hlt)]; simp
  have hodd0 : f2.odd[0]! = s0Mask := by
    dsimp only [f2]; simp only [Array.set!_eq_setIfInBounds]
    have hlt : 0 < (Array.replicate 64 (0 : UInt32)).size := by simp
    have hlt' : 0 < ((Array.replicate 64 (0 : UInt32)).setIfInBounds 0 s0Mask).size := by simp
    rw [getElem!_pos _ 0 hlt', Array.getElem_setIfInBounds (hj := hlt)]; simp
  have heven0 : f2.even[0]! = 0 := by
    dsimp only [f2]
    rw [getElem!_pos _ 0 (by simp)]; simp
  have hcur_eq : f2.curRiesz.toInt = (fIntVal a dNum dDen w0 : ℤ) := hfInt_eq w0 hwa hw3 (Nat.odd_iff.mp hwodd)
  have hf_ub : fIntVal a dNum dDen w0 ≤ 60000000000 := by
    unfold fIntVal
    have hpow : 2 ^ (a - w0) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
    have h217 : 2 ^ 17 = 131072 := by decide
    have hlin : 2 * (dNum + w0 * dDen) ≤ 2 * (20000 + 20 * 10000) := by nlinarith
    calc 2 * (dNum + w0 * dDen) * 2 ^ (a - w0) ≤ 2 * (20000 + 20 * 10000) * 131072 := Nat.mul_le_mul hlin (h217 ▸ hpow)
      _ ≤ 60000000000 := by decide
  refine ⟨le_rfl, hr1, fun _ => ?_⟩
  refine ⟨by decide, by simp [f2], by simp [f2], by simp [f2], by simp [f2], by simp [f2],
    fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; rw [hech0]; exact hs0_hi,
    fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; rw [hech0]; exact hs0_nz,
    fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; rw [hech0, hpiv0],
    fun _ _ h1 h2 => by omega,
    by congr 1; ext z; simp only [Set.mem_range]; refine exists_congr fun i => ?_
       have hi : i = 0 := Fin.ext (by omega); subst hi; simp [hech0, hs0_eq],
    by rw [Fintype.linearIndependent_iff]; intro c hc i
       have hi : i = 0 := Fin.ext (by omega); subst hi
       have h0 := congrFun hc ⟨0, by omega⟩
       have hs0_0 : (C.brows ⟨(0 : Fin 1).1, by omega⟩).supp = s0Mask := hs0_eq
       simp only [Finset.sum_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, hs0_0, maskToF2,
         hs0_bit 0, show 0 < w0 by omega, decide_true, ↓reduceIte, mul_one, Pi.zero_apply] at h0
       exact h0,
    fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      rw [hodd0]; refine ⟨hs0_hi, by rw [hs0_pc]; exact Nat.odd_iff.mp hwodd, ?_⟩
      rw [← hs0_eq]; exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩,
    fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      have hpc0 : (popcount32 0).toNat = 0 := by decide
      rw [heven0]; refine ⟨fun c _ => bitAt32_zero c, by simp [hpc0], ?_⟩
      rw [maskToF2_zero]; exact Submodule.zero_mem _,
    fun k1 k2 h1 h2 _ => by simp at h1 h2; omega,
    fun k1 k2 h1 h2 _ => by simp at h1 h2; omega,
    fun m hm_hi hm_odd hm_sp => by
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm_sp
      rcases hm_sp with ⟨c, hc⟩
      have h0 : maskToF2 a m = c 0 • maskToF2 a s0Mask := by
        rw [← hc]; simp only [Finsupp.sum]
        rw [Finset.sum_eq_single (0 : Fin 1)]
        · simp [hs0_eq]
        · intro j _ hj; exact (hj (Fin.ext (by omega))).elim
        · intro h0'; rw [Finsupp.notMem_support_iff.mp h0', zero_smul]
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 (c 0) with hc0 | hc1
      · rw [hc0, zero_smul] at h0
        have hm0 : m = 0 := maskToF2_inj hm_hi (fun c _ => bitAt32_zero c) (h0.trans (maskToF2_zero a).symm)
        subst hm0
        have hpc0 : (popcount32 0).toNat = 0 := by decide
        omega
      · rw [hc1, one_smul] at h0
        exact ⟨0, by simp, hodd0.trans (maskToF2_inj hm_hi hs0_hi h0).symm⟩,
    fun u hu => by
      conv_lhs => dsimp only [f2]; simp only [Array.set!_eq_setIfInBounds]
      have hlt : u < (Array.replicate (a + 1) 0).size := by simp; omega
      have hlt' : u < ((Array.replicate (a + 1) 0).setIfInBounds w0 1).size := by rw [Array.size_setIfInBounds]; exact hlt
      rw [getElem!_pos _ u hlt', Array.getElem_setIfInBounds (hj := hlt)]
      have hr1' : Finset.range (2 ^ (1 - 1)) = {0} := by decide
      rw [hr1', Finset.filter_singleton, hodd0, hs0_pc]
      by_cases huw : w0 = u
      · subst huw; simp
      · simp [huw, Array.getElem_replicate],
    by rw [hcur_eq]; exact Int.natCast_nonneg _,
    by rw [hcur_eq]; simp; exact_mod_cast hf_ub,
    fun S hS => by
      rw [hcur_eq]
      have hsub : S ⊆ {maskToFinset a s0Mask} := fun s hs => by
        obtain ⟨_, _, _, k, hk, hkeq⟩ := hS s hs
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        rw [hodd0] at hkeq; simp [← hkeq]
      by_cases hemp : S = ∅
      · rw [hemp]; simp
      · have heq : S = {maskToFinset a s0Mask} :=
          Finset.Subset.antisymm hsub (by
            obtain ⟨s, hs⟩ := Finset.ne_empty_iff_nonempty.mp hemp
            have := Finset.mem_singleton.mp (hsub hs); subst this; exact Finset.singleton_subset_iff.mpr hs)
        rw [heq, Finset.sum_singleton, maskToFinset_card ha20 hs0_hi, hs0_pc]⟩

set_option maxHeartbeats 800000 in
/-- **Exact Transition Lemma for `f2PushAndCheck` (`f2PushAndCheck_necessary`):**
At depth `ell` (`1 ≤ ell < r`), pushing the true next row `C.brows ⟨ell, _⟩` CANNOT be pruned by
`f2PushAndCheck` (returns `some f2New`) AND `f2New` satisfies `F2Inv (ell + 1) dNum dDen C f2New`! -/
theorem f2PushAndCheck_necessary {n r a dNum dDen ell : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20) (hell : ell < r)
    (hdNum_le : dNum ≤ 20000) (hdDen_pos : 0 < dDen) (hdDen_le : dDen ≤ 10000)
    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    (profile binomA : Array Nat) (fInt : Array Int64) (rieszRhs : Int64)
    (hprof_sz : profile.size = r)
    (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))
    (hbinom_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → binomA[u]! = FastGenum.subspaceOddWtCap a (a - r) u)
    (hfInt_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → (fInt[u]!).toInt = (fIntVal a dNum dDen u : ℤ))
    (hrhs_eq : rieszRhs.toInt = ((dNum * 2 ^ a : ℕ) : ℤ))
    {f2 : F2State} (hf2 : F2Inv ell dNum dDen C f2) :
    ∃ f2New : F2State,
      f2PushAndCheck (C.brows ⟨ell, hell⟩).supp ell (l1Weight (h ⟨ell, hell⟩)) r a f2
        profile binomA fInt rieszRhs = some f2New ∧
      F2Inv (ell + 1) dNum dDen C f2New := by
  classical
  unfold f2PushAndCheck
  by_cases hskip : (!f2.exact || ell >= MAX_F2_RANK) = true
  · simp only [hskip, ↓reduceIte]
    exact ⟨{ f2 with exact := false }, rfl, ⟨by omega, by omega, fun h => by simp at h⟩⟩
  simp only [hskip, Bool.false_eq_true, ↓reduceIte]
  have hex : f2.exact = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hskip
    exact Bool.eq_true_of_not_eq_false hskip.1
  have hell_lt7 : ell < 7 := by
    have hnot : ¬(ell ≥ 7) := fun h => hskip (by simp [MAX_F2_RANK, h])
    omega
  set sc := (C.brows ⟨ell, hell⟩).supp
  set red := f2Reduce sc f2.ech f2.piv ell
  by_cases hred0 : red == 0
  · simp only [hred0, ↓reduceIte]
    exact ⟨{ f2 with exact := false }, rfl, ⟨by omega, by omega, fun h => by simp at h⟩⟩
  simp only [hred0, Bool.false_eq_true, ↓reduceIte]
  have hred_ne : red ≠ 0 := fun h => by simp [h] at hred0
  have hell1 := hf2.hell1
  obtain ⟨_, hech_sz, hpiv_sz, hodd_sz, heven_sz, hused_sz,
    hech_hi, hech_nz, hpiv_eq, hdiag, hech_span, hli_f2,
    hodd_spec, heven_spec, hodd_inj, heven_inj, hodd_surj, hused_eq,
    hcur_nn, hcur_ub, hcur_bd⟩ := hf2.hexact hex
  have hsc_hi : ∀ c ≥ a, bitAt32 sc c = false := fun c hc => by
    dsimp only [sc, BitRow.supp]; rw [bitAt32_or, ((C.hvalid ⟨ell, hell⟩).1.hiZero c hc).1, ((C.hvalid ⟨ell, hell⟩).1.hiZero c hc).2]; rfl
  have hsc_odd : (popcount32 sc).toNat % 2 = 1 := by
    dsimp only [sc, BitRow.supp]; rw [← (C.hvalid ⟨ell, hell⟩).1.wtEq, (C.hvalid ⟨ell, hell⟩).2]
    exact Nat.odd_iff.mp (C.hwt_ge3 ⟨ell, hell⟩).2.2
  -- From `f2Reduce_spec` and `red ≠ 0`: `maskToF2 a sc ∉ V_ell`!
  obtain ⟨hred_hi, hred_cl, ⟨rcoeff, hred_eq⟩⟩ := f2Reduce_spec ha20 f2.ech f2.piv sc hech_hi hech_nz hpiv_eq hdiag hsc_hi
  have hsc_notin : maskToF2 a sc ∉ Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) := by
    rw [← hech_span, ← f2Reduce_eq_zero_iff ha20 f2.ech f2.piv sc hech_hi hech_nz hpiv_eq hdiag hsc_hi]
    exact hred_ne
  -- Therefore `brows[0..ell]` are linearly independent over `𝔽₂`!
  have hli_f2' : LinearIndependent (ZMod 2) (fun i : Fin (ell + 1) => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    by_cases hlast : c (Fin.last ell) = 0
    · rw [hlast, zero_smul, add_zero] at hc
      have h0 := Fintype.linearIndependent_iff.mp hli_f2 (fun j => c j.castSucc) hc
      intro i; refine Fin.lastCases hlast (fun j => h0 j) i
    · have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have h1 : c (Fin.last ell) = 1 := by rcases hz2 (c (Fin.last ell)) with h0 | h1; exact (hlast h0).elim; exact h1
      exfalso; apply hsc_notin
      rw [h1, one_smul] at hc
      have heq : maskToF2 a sc = ∑ j : Fin ell, c j.castSucc • maskToF2 a (C.brows ⟨j.1, by omega⟩).supp := by
        have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
          funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x t) with h | h <;> rw [h] <;> decide
        have := congrArg (fun z => z + maskToF2 a sc) hc.symm
        simp only [zero_add] at this
        have hsc_last : (C.brows ⟨(Fin.last ell).1, by omega⟩).supp = sc := rfl
        rw [hsc_last, add_assoc, hchar2, add_zero] at this
        exact this
      rw [heq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Characterize the pure loop result `(delta, odd', even', used')` for `k ∈ [0, nEven)` (`nEven = 2^(ell-1)`)!
  set nEven := 2 ^ (ell - 1)
  have hnEven_shl : (1 <<< (ell - 1) : ℕ) = nEven := by rw [Nat.shiftLeft_eq, one_mul]
  have hnEven_le32 : nEven ≤ 32 := by
    have : 2 ^ (ell - 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set wEll := l1Weight (h ⟨ell, hell⟩)
  let stepK (st : Int64 × Array UInt32 × Array UInt32 × Array Nat) (k : ℕ) :
      Int64 × Array UInt32 × Array UInt32 × Array Nat :=
    let (delta, odd, even, used) := st
    let newOdd := sc ^^^ even[k]!
    let newEven := sc ^^^ odd[k]!
    let wt := (popcount32 newOdd).toNat
    let delta' := if wt >= wEll then delta + fInt[wt]! else delta
    (delta', odd.set! (nEven + k) newOdd, even.set! (nEven + k) newEven, used.set! wt (used[wt]! + 1))
  -- Prove invariant of `(List.range m).foldl stepK (0, f2.odd, f2.even, f2.usedWt)` for `m ≤ nEven`!
  have hfoldK : ∀ (m : ℕ) (hm : m ≤ nEven),
      let (delta, odd, even, used) := (List.range m).foldl stepK (0, f2.odd, f2.even, f2.usedWt)
      odd.size = f2.odd.size ∧ even.size = f2.even.size ∧ used.size = f2.usedWt.size ∧
      (∀ j < nEven, odd[j]! = f2.odd[j]! ∧ even[j]! = f2.even[j]!) ∧
      (∀ k < m, odd[nEven + k]! = sc ^^^ f2.even[k]! ∧ even[nEven + k]! = sc ^^^ f2.odd[k]!) ∧
      (∀ u ≤ a, used[u]! = f2.usedWt[u]! + ((Finset.range m).filter fun k => (popcount32 (sc ^^^ f2.even[k]!)).toNat = u).card) ∧
      delta.toInt = ((∑ k ∈ Finset.range m, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
          fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro _; refine ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ hk => by omega, fun u _ => by simp, by simp⟩
    | succ m ihm =>
      intro hm
      have hpre := ihm (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range m).foldl stepK (0, f2.odd, f2.even, f2.usedWt)
      rcases st with ⟨delta, odd, even, used⟩
      rcases hpre with ⟨ho_sz, he_sz, hu_sz, hpre_old, hpre_new, hpre_used, hpre_del⟩
      dsimp only [stepK]
      rw [(hpre_old m (by omega)).1, (hpre_old m (by omega)).2]
      set newOdd := sc ^^^ f2.even[m]!
      set newEven := sc ^^^ f2.odd[m]!
      set wt := (popcount32 newOdd).toNat
      have hnewOdd_hi : ∀ c ≥ a, bitAt32 newOdd c = false := fun c hc => by
        dsimp only [newOdd]; rw [bitAt32_xor, hsc_hi c hc, (heven_spec m (by omega)).1 c hc]; rfl
      have hwt_le_a : wt ≤ a := by
        dsimp only [wt]; rw [← maskToFinset_card ha20 hnewOdd_hi]; simpa using Finset.card_le_univ (maskToFinset a newOdd)
      have hwt_odd : wt % 2 = 1 := by
        dsimp only [wt, newOdd]
        rw [popcount32_xor_parity ha20 hsc_hi (heven_spec m (by omega)).1, Nat.add_mod, hsc_odd, (heven_spec m (by omega)).2.1]
      have hdel_le : delta.toInt ≤ (m : ℤ) * 60000000000 := by
        rw [hpre_del]
        have h1 : (∑ k ∈ Finset.range m, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
            fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0) ≤ m * 60000000000 := by
          calc _ ≤ ∑ _k ∈ Finset.range m, 60000000000 := Finset.sum_le_sum fun k hk => by
                split_ifs with hge
                · have hk_lt := Finset.mem_range.mp hk
                  have hhi' : ∀ c ≥ a, bitAt32 (sc ^^^ f2.even[k]!) c = false := fun c hc => by
                    rw [bitAt32_xor, hsc_hi c hc, (heven_spec k (by omega)).1 c hc]; rfl
                  have hle' : (popcount32 (sc ^^^ f2.even[k]!)).toNat ≤ a := by
                    rw [← maskToFinset_card ha20 hhi']; simpa using Finset.card_le_univ (maskToFinset a (sc ^^^ f2.even[k]!))
                  have hw3' : 3 ≤ (popcount32 (sc ^^^ f2.even[k]!)).toNat := by
                    have := (C.hwt_ge3 ⟨ell, hell⟩).1; omega
                  unfold fIntVal
                  have hpow : 2 ^ (a - (popcount32 (sc ^^^ f2.even[k]!)).toNat) ≤ 2 ^ 17 :=
                    Nat.pow_le_pow_right (by omega) (by omega)
                  have h217 : 2 ^ 17 = 131072 := by decide
                  have hlin : 2 * (dNum + (popcount32 (sc ^^^ f2.even[k]!)).toNat * dDen) ≤ 2 * (20000 + 20 * 10000) := by nlinarith
                  calc _ ≤ 2 * (20000 + 20 * 10000) * 131072 := Nat.mul_le_mul hlin (h217 ▸ hpow)
                    _ ≤ 60000000000 := by decide
                · exact Nat.zero_le _
            _ = m * 60000000000 := by simp
        exact_mod_cast h1
      simp only [Array.set!_eq_setIfInBounds]
      refine ⟨by simp [ho_sz], by simp [he_sz], by simp [hu_sz], ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hlt_o : j < odd.size := by omega
        have hlt_o' : j < (odd.setIfInBounds (nEven + m) newOdd).size := by simp [hlt_o]
        have hlt_e : j < even.size := by omega
        have hlt_e' : j < (even.setIfInBounds (nEven + m) newEven).size := by simp [hlt_e]
        rw [getElem!_pos (odd.setIfInBounds (nEven + m) newOdd) j hlt_o', Array.getElem_setIfInBounds (hj := hlt_o),
            getElem!_pos (even.setIfInBounds (nEven + m) newEven) j hlt_e', Array.getElem_setIfInBounds (hj := hlt_e)]
        simp only [show nEven + m ≠ j by omega, ↓reduceIte, ← getElem!_pos odd j hlt_o, ← getElem!_pos even j hlt_e]
        exact hpre_old j hj
      · intro k hk
        have hlt_o : nEven + k < odd.size := by omega
        have hlt_o' : nEven + k < (odd.setIfInBounds (nEven + m) newOdd).size := by simp [hlt_o]
        have hlt_e : nEven + k < even.size := by omega
        have hlt_e' : nEven + k < (even.setIfInBounds (nEven + m) newEven).size := by simp [hlt_e]
        rw [getElem!_pos (odd.setIfInBounds (nEven + m) newOdd) (nEven + k) hlt_o', Array.getElem_setIfInBounds (hj := hlt_o),
            getElem!_pos (even.setIfInBounds (nEven + m) newEven) (nEven + k) hlt_e', Array.getElem_setIfInBounds (hj := hlt_e)]
        by_cases hkm : k = m
        · subst hkm; simp [newOdd, newEven]
        · simp only [show nEven + m ≠ nEven + k by omega, ↓reduceIte,
            ← getElem!_pos odd (nEven + k) hlt_o, ← getElem!_pos even (nEven + k) hlt_e]
          exact hpre_new k (by omega)
      · intro u hu
        have hlt_u : u < used.size := by omega
        have hlt_u' : u < (used.setIfInBounds wt (used[wt]! + 1)).size := by simp [hlt_u]
        rw [getElem!_pos (used.setIfInBounds wt (used[wt]! + 1)) u hlt_u', Array.getElem_setIfInBounds (hj := hlt_u), Finset.range_add_one, Finset.filter_insert]
        by_cases hwu : wt = u
        · subst hwu
          have hwt_eq_m : (popcount32 (sc ^^^ f2.even[m]!)).toNat = wt := rfl
          have hnotm : m ∉ (Finset.range m).filter (fun k => (popcount32 (sc ^^^ f2.even[k]!)).toNat = wt) := by
            simp [Finset.mem_filter, Finset.mem_range]
          simp only [↓reduceIte, hpre_used wt hwt_le_a, hwt_eq_m, Finset.card_insert_of_notMem hnotm]
          omega
        · have hwt_eq_m : (popcount32 (sc ^^^ f2.even[m]!)).toNat = wt := rfl
          simp only [hwu, ↓reduceIte, hwt_eq_m, ← getElem!_pos used u hlt_u, hpre_used u hu]
      · rw [Finset.sum_range_succ, Nat.cast_add]
        have hwt_eq_m : (popcount32 (sc ^^^ f2.even[m]!)).toNat = wt := rfl
        by_cases hge : wt ≥ wEll
        · simp only [hge, hwt_eq_m, ↓reduceIte]
          have hw3' : 3 ≤ wt := by have := (C.hwt_ge3 ⟨ell, hell⟩).1; omega
          have hf_eq := hfInt_eq wt hwt_le_a hw3' hwt_odd
          have hf_ub : fIntVal a dNum dDen wt ≤ 60000000000 := by
            unfold fIntVal
            have hpow : 2 ^ (a - wt) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
            have h217 : 2 ^ 17 = 131072 := by decide
            have hlin : 2 * (dNum + wt * dDen) ≤ 2 * (20000 + 20 * 10000) := by nlinarith
            calc _ ≤ 2 * (20000 + 20 * 10000) * 131072 := Nat.mul_le_mul hlin (h217 ▸ hpow)
              _ ≤ 60000000000 := by decide
          rw [int64_toInt_add (by rw [hpre_del, hf_eq]; nlinarith) (by rw [hf_eq]; nlinarith), hpre_del, hf_eq]
        · simp only [hge, hwt_eq_m, ↓reduceIte, Nat.cast_zero, add_zero]; exact hpre_del
  -- Build candidate `f2New` from `(deltaF, oddF, evenF, usedF)` and prove `F2Inv (ell + 1) dNum dDen C f2New`!
  rcases hstF : (List.range nEven).foldl stepK (0, f2.odd, f2.even, f2.usedWt) with ⟨deltaF, oddF, evenF, usedF⟩
  have hfoldF := hfoldK nEven le_rfl
  rw [hstF] at hfoldF
  obtain ⟨ho_sz, he_sz, hu_sz, hF_old, hF_new, hF_used, hF_del⟩ := hfoldF
  let echF := f2.ech.set! ell red
  let pivF := f2.piv.set! ell ((1 : UInt32) <<< UInt32.ofNat (msbIdx32 red))
  let curF := f2.curRiesz + deltaF
  let f2New : F2State := { exact := true, ech := echF, piv := pivF, odd := oddF, even := evenF, usedWt := usedF, curRiesz := curF }
  -- Prove `F2Inv (ell + 1) dNum dDen C f2New`!
  have hf2New_inv : F2Inv (ell + 1) dNum dDen C f2New := by
    have hechF_get : ∀ i < ell + 1, echF[i]! = if i = ell then red else f2.ech[i]! := fun i hi => by
      dsimp only [echF]; simp only [Array.set!_eq_setIfInBounds]
      have hlt : i < f2.ech.size := by omega
      have hlt' : i < (f2.ech.setIfInBounds ell red).size := by simp [hlt]
      rw [getElem!_pos _ i hlt', Array.getElem_setIfInBounds (hj := hlt)]
      by_cases hie : i = ell
      · subst hie; simp
      · simp [hie, Ne.symm hie, ← getElem!_pos f2.ech i hlt]
    have hpivF_get : ∀ i < ell + 1, pivF[i]! =
        if i = ell then (1 : UInt32) <<< UInt32.ofNat (msbIdx32 red) else f2.piv[i]! := fun i hi => by
      dsimp only [pivF]; simp only [Array.set!_eq_setIfInBounds]
      have hlt : i < f2.piv.size := by omega
      have hlt' : i < (f2.piv.setIfInBounds ell ((1 : UInt32) <<< UInt32.ofNat (msbIdx32 red))).size := by
        rw [Array.size_setIfInBounds]; exact hlt
      rw [getElem!_pos _ i hlt', Array.getElem_setIfInBounds (hj := hlt)]
      by_cases hie : i = ell
      · subst hie; simp
      · simp [hie, Ne.symm hie, ← getElem!_pos f2.piv i hlt]
    have hpow_step : 2 ^ (ell + 1 - 1) = nEven + nEven := by
      have : ell + 1 - 1 = (ell - 1) + 1 := by omega
      rw [this, pow_succ]; dsimp only [nEven]; ring
    -- `V_{ell+1}` span equality!
    have hspan_eq' : Submodule.span (ZMod 2) (Set.range fun i : Fin (ell + 1) => maskToF2 a echF[i.1]!) =
        Submodule.span (ZMod 2) (Set.range fun i : Fin (ell + 1) => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) := by
      have hsub_pre : ∀ x ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a f2.ech[i.1]!),
          x ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin (ell + 1) => maskToF2 a echF[i.1]!) :=
        Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, by dsimp only; rw [hechF_get i.1 (by omega)]; simp [show i.1 ≠ ell by omega, hi]⟩
      have hsub_pre2 : ∀ x ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp),
          x ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin (ell + 1) => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) :=
        Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, hi⟩
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        dsimp only; rw [hechF_get i.1 i.2]
        by_cases hie : i.1 = ell
        · simp only [hie, ↓reduceIte]
          rw [hred_eq]
          refine Submodule.add_mem _ (Submodule.subset_span ⟨⟨ell, Nat.lt_succ_self ell⟩, rfl⟩) ?_
          refine Submodule.sum_mem _ fun j _ => ?_
          split_ifs
          · exact hsub_pre2 _ (hech_span ▸ Submodule.subset_span ⟨j, rfl⟩)
          · exact Submodule.zero_mem _
        · simp only [hie, ↓reduceIte]
          exact hsub_pre2 _ (hech_span ▸ Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hie : i.1 = ell
        · have hsc_eq : maskToF2 a (C.brows ⟨i.1, by omega⟩).supp =
              maskToF2 a red + ∑ j : Fin ell, if rcoeff j then maskToF2 a f2.ech[j.1]! else 0 := by
            have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
              funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x t) with h | h <;> rw [h] <;> decide
            have : maskToF2 a (C.brows ⟨i.1, by omega⟩).supp = maskToF2 a sc := by simp [sc, hie]
            rw [this, hred_eq, add_assoc, hchar2, add_zero]
          rw [hsc_eq]
          refine Submodule.add_mem _ (Submodule.subset_span ⟨⟨ell, Nat.lt_succ_self ell⟩, by simp [hechF_get ell (Nat.lt_succ_self ell)]⟩) ?_
          refine Submodule.sum_mem _ fun j _ => ?_
          split_ifs
          · exact hsub_pre _ (Submodule.subset_span ⟨j, rfl⟩)
          · exact Submodule.zero_mem _
        · exact hsub_pre _ (hech_span.symm ▸ Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩)
    -- `curF` nonneg, bounded, and upper-bounds any subset of odd supports in `V_{ell+1}`!
    have hdel_nn : 0 ≤ deltaF.toInt := by rw [hF_del]; exact Int.natCast_nonneg _
    have hdel_ub : deltaF.toInt ≤ (nEven : ℤ) * 60000000000 := by
      rw [hF_del]
      have h1 : (∑ k ∈ Finset.range nEven, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
          fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0) ≤ nEven * 60000000000 := by
        calc _ ≤ ∑ _k ∈ Finset.range nEven, 60000000000 := Finset.sum_le_sum fun k hk => by
              split_ifs with hge
              · have hhi' : ∀ c ≥ a, bitAt32 (sc ^^^ f2.even[k]!) c = false := fun c hc => by
                  rw [bitAt32_xor, hsc_hi c hc, (heven_spec k (Finset.mem_range.mp hk)).1 c hc]; rfl
                have hle' : (popcount32 (sc ^^^ f2.even[k]!)).toNat ≤ a := by
                  rw [← maskToFinset_card ha20 hhi']; simpa using Finset.card_le_univ (maskToFinset a (sc ^^^ f2.even[k]!))
                have hw3' : 3 ≤ (popcount32 (sc ^^^ f2.even[k]!)).toNat := by have := (C.hwt_ge3 ⟨ell, hell⟩).1; omega
                unfold fIntVal
                have hpow : 2 ^ (a - (popcount32 (sc ^^^ f2.even[k]!)).toNat) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
                have h217 : 2 ^ 17 = 131072 := by decide
                have hlin : 2 * (dNum + (popcount32 (sc ^^^ f2.even[k]!)).toNat * dDen) ≤ 2 * (20000 + 20 * 10000) := by nlinarith
                calc _ ≤ 2 * (20000 + 20 * 10000) * 131072 := Nat.mul_le_mul hlin (h217 ▸ hpow)
                  _ ≤ 60000000000 := by decide
              · exact Nat.zero_le _
          _ = nEven * 60000000000 := by simp
      exact_mod_cast h1
    have hcurF_int : curF.toInt = f2.curRiesz.toInt + deltaF.toInt := by
      have hn32 : (nEven : ℤ) ≤ 32 := by exact_mod_cast hnEven_le32
      have hcur_le32 : f2.curRiesz.toInt ≤ 32 * 60000000000 := by
        have h1 : f2.curRiesz.toInt ≤ (nEven : ℤ) * 60000000000 := by exact_mod_cast hcur_ub
        nlinarith
      exact int64_toInt_add (by nlinarith) (by nlinarith)
    refine ⟨by omega, by omega, fun _ => ?_⟩
    refine ⟨by dsimp [MAX_F2_RANK]; omega, by simp [f2New, echF, hech_sz], by simp [f2New, pivF, hpiv_sz],
      by simp [f2New, ho_sz, hodd_sz], by simp [f2New, he_sz, heven_sz], by simp [f2New, hu_sz, hused_sz],
      fun i hi => by rw [hechF_get i hi]; split_ifs with h; exact hred_hi; exact hech_hi i (by omega),
      fun i hi => by rw [hechF_get i hi]; split_ifs with h; exact hred_ne; exact hech_nz i (by omega),
      fun i hi => by rw [hechF_get i hi, hpivF_get i hi]; split_ifs with h; rfl; exact hpiv_eq i (by omega),
      fun i j hij hj => by
        rw [hechF_get i (by omega), hechF_get j hj]
        simp only [show i ≠ ell by omega, ↓reduceIte]
        by_cases hje : j = ell
        · simp only [hje, ↓reduceIte]; exact hred_cl i (by omega)
        · simp only [hje, ↓reduceIte]; exact hdiag i j hij (by omega),
      hspan_eq', hli_f2', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `oddF` spec
      intro k hk; rw [hpow_step] at hk
      by_cases hk1 : k < nEven
      · rw [(hF_old k hk1).1]
        have h1 := hodd_spec k hk1
        exact ⟨h1.1, h1.2.1, Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩) h1.2.2⟩
      · have hk2 : k - nEven < nEven := by omega
        have heq := (hF_new (k - nEven) hk2).1
        rw [show nEven + (k - nEven) = k by omega] at heq; rw [heq]
        have he := heven_spec (k - nEven) hk2
        refine ⟨fun c hc => by rw [bitAt32_xor, hsc_hi c hc, he.1 c hc]; rfl,
          by rw [popcount32_xor_parity ha20 hsc_hi he.1, Nat.add_mod, hsc_odd, he.2.1], ?_⟩
        rw [maskToF2_xor]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨ell, Nat.lt_succ_self ell⟩, rfl⟩)
          (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩) he.2.2)
    · -- `evenF` spec
      intro k hk; rw [hpow_step] at hk
      by_cases hk1 : k < nEven
      · rw [(hF_old k hk1).2]
        have h1 := heven_spec k hk1
        exact ⟨h1.1, h1.2.1, Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩) h1.2.2⟩
      · have hk2 : k - nEven < nEven := by omega
        have heq := (hF_new (k - nEven) hk2).2
        rw [show nEven + (k - nEven) = k by omega] at heq; rw [heq]
        have ho := hodd_spec (k - nEven) hk2
        refine ⟨fun c hc => by rw [bitAt32_xor, hsc_hi c hc, ho.1 c hc]; rfl,
          by rw [popcount32_xor_parity ha20 hsc_hi ho.1, Nat.add_mod, hsc_odd, ho.2.1], ?_⟩
        rw [maskToF2_xor]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨ell, Nat.lt_succ_self ell⟩, rfl⟩)
          (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩) ho.2.2)
    · -- `oddF` injectivity
      intro k1 k2 h1 h2 heq; rw [hpow_step] at h1 h2
      by_cases hk1 : k1 < nEven <;> by_cases hk2 : k2 < nEven
      · rw [(hF_old k1 hk1).1, (hF_old k2 hk2).1] at heq; exact hodd_inj k1 k2 hk1 hk2 heq
      · exfalso
        have he2 := (hF_new (k2 - nEven) (by omega)).1
        rw [show nEven + (k2 - nEven) = k2 by omega] at he2
        rw [(hF_old k1 hk1).1, he2] at heq
        have hf2e := congrArg (maskToF2 a) heq; rw [maskToF2_xor] at hf2e
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
          funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x t) with h | h <;> rw [h] <;> decide
        have hsc_m : maskToF2 a sc = maskToF2 a f2.odd[k1]! + maskToF2 a f2.even[k2 - nEven]! := by
          rw [hf2e, add_assoc, hchar2, add_zero]
        exact hsc_notin (hsc_m ▸ Submodule.add_mem _ (hodd_spec k1 hk1).2.2 (heven_spec (k2 - nEven) (by omega)).2.2)
      · exfalso
        have he1 := (hF_new (k1 - nEven) (by omega)).1
        rw [show nEven + (k1 - nEven) = k1 by omega] at he1
        rw [he1, (hF_old k2 hk2).1] at heq
        have hf2e := congrArg (maskToF2 a) heq; rw [maskToF2_xor] at hf2e
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
          funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x t) with h | h <;> rw [h] <;> decide
        have hsc_m : maskToF2 a sc = maskToF2 a f2.odd[k2]! + maskToF2 a f2.even[k1 - nEven]! := by
          rw [← hf2e, add_assoc, hchar2, add_zero]
        exact hsc_notin (hsc_m ▸ Submodule.add_mem _ (hodd_spec k2 hk2).2.2 (heven_spec (k1 - nEven) (by omega)).2.2)
      · have he1 := (hF_new (k1 - nEven) (by omega)).1; rw [show nEven + (k1 - nEven) = k1 by omega] at he1
        have he2 := (hF_new (k2 - nEven) (by omega)).1; rw [show nEven + (k2 - nEven) = k2 by omega] at he2
        rw [he1, he2] at heq
        have hf2e := congrArg (maskToF2 a) heq; rw [maskToF2_xor, maskToF2_xor] at hf2e
        have hev_eq : f2.even[k1 - nEven]! = f2.even[k2 - nEven]! :=
          maskToF2_inj (heven_spec (k1 - nEven) (by omega)).1 (heven_spec (k2 - nEven) (by omega)).1 (add_left_cancel hf2e)
        have := heven_inj (k1 - nEven) (k2 - nEven) (by omega) (by omega) hev_eq; omega
    · -- `evenF` injectivity
      intro k1 k2 h1 h2 heq; rw [hpow_step] at h1 h2
      by_cases hk1 : k1 < nEven <;> by_cases hk2 : k2 < nEven
      · rw [(hF_old k1 hk1).2, (hF_old k2 hk2).2] at heq; exact heven_inj k1 k2 hk1 hk2 heq
      · exfalso
        have he2 := (hF_new (k2 - nEven) (by omega)).2; rw [show nEven + (k2 - nEven) = k2 by omega] at he2
        rw [(hF_old k1 hk1).2, he2] at heq
        have hf2e := congrArg (maskToF2 a) heq; rw [maskToF2_xor] at hf2e
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
          funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x t) with h | h <;> rw [h] <;> decide
        have hsc_m : maskToF2 a sc = maskToF2 a f2.even[k1]! + maskToF2 a f2.odd[k2 - nEven]! := by
          rw [hf2e, add_assoc, hchar2, add_zero]
        exact hsc_notin (hsc_m ▸ Submodule.add_mem _ (heven_spec k1 hk1).2.2 (hodd_spec (k2 - nEven) (by omega)).2.2)
      · exfalso
        have he1 := (hF_new (k1 - nEven) (by omega)).2; rw [show nEven + (k1 - nEven) = k1 by omega] at he1
        rw [he1, (hF_old k2 hk2).2] at heq
        have hf2e := congrArg (maskToF2 a) heq; rw [maskToF2_xor] at hf2e
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
          funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x t) with h | h <;> rw [h] <;> decide
        have hsc_m : maskToF2 a sc = maskToF2 a f2.even[k2]! + maskToF2 a f2.odd[k1 - nEven]! := by
          rw [← hf2e, add_assoc, hchar2, add_zero]
        exact hsc_notin (hsc_m ▸ Submodule.add_mem _ (heven_spec k2 hk2).2.2 (hodd_spec (k1 - nEven) (by omega)).2.2)
      · have he1 := (hF_new (k1 - nEven) (by omega)).2; rw [show nEven + (k1 - nEven) = k1 by omega] at he1
        have he2 := (hF_new (k2 - nEven) (by omega)).2; rw [show nEven + (k2 - nEven) = k2 by omega] at he2
        rw [he1, he2] at heq
        have hf2e := congrArg (maskToF2 a) heq; rw [maskToF2_xor, maskToF2_xor] at hf2e
        have hodd_eq : f2.odd[k1 - nEven]! = f2.odd[k2 - nEven]! :=
          maskToF2_inj (hodd_spec (k1 - nEven) (by omega)).1 (hodd_spec (k2 - nEven) (by omega)).1 (add_left_cancel hf2e)
        have := hodd_inj (k1 - nEven) (k2 - nEven) (by omega) (by omega) hodd_eq; omega
    · -- `oddF` surjectivity onto odd vectors of `V_{ell+1}`!
      intro m hm_hi hm_odd hm_sp
      -- Count: `V_{ell+1}` has `2^ell = nEven + nEven` odd vectors; `oddF` injects `[0, 2^ell)` into them!
      -- Even more directly: decompose `maskToF2 a m = v_old + c_ell • maskToF2 a sc`!
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm_sp
      rcases hm_sp with ⟨c, hc⟩
      have hsplit : maskToF2 a m = (∑ j : Fin ell, c j.castSucc • maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) +
          c (Fin.last ell) • maskToF2 a sc := by
        rw [← hc]
        have hfull : (c.sum fun i val => val • maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) =
            ∑ i : Fin (ell + 1), c i • maskToF2 a (C.brows ⟨i.1, by omega⟩).supp :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            dsimp only; rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        rw [hfull, Fin.sum_univ_castSucc]; rfl
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 (c (Fin.last ell)) with hc0 | hc1
      · rw [hc0, zero_smul, add_zero] at hsplit
        have hm_old : maskToF2 a m ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) := by
          rw [hsplit]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        obtain ⟨k, hk, hkeq⟩ := hodd_surj m hm_hi hm_odd hm_old
        exact ⟨k, by rw [hpow_step]; omega, (hF_old k hk).1.trans hkeq⟩
      · let m' := m ^^^ sc
        have hm'_hi : ∀ c ≥ a, bitAt32 m' c = false := fun c hc => by rw [bitAt32_xor, hm_hi c hc, hsc_hi c hc]; rfl
        have hm'_ev : (popcount32 m').toNat % 2 = 0 := by
          rw [popcount32_xor_parity ha20 hm_hi hsc_hi, Nat.add_mod, hm_odd, hsc_odd]
        have hm'_old : maskToF2 a m' ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) := by
          have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
            funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x t) with h | h <;> rw [h] <;> decide
          rw [maskToF2_xor, hsplit, hc1, one_smul, add_assoc, hchar2, add_zero]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        let V := Submodule.span (ZMod 2) (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp)
        let EvSet : Finset (Fin a → ZMod 2) := Finset.univ.filter fun w => w ∈ V ∧ ∑ c : Fin a, w c = 0
        have hEv_card : EvSet.card ≤ nEven := by
          let par : V →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun w => ∑ c : Fin a, w.1 c
              map_add' := fun x y => by simp [Finset.sum_add_distrib]
              map_smul' := fun c x => by simp [Finset.mul_sum] }
          have hpar_surj : LinearMap.range par = ⊤ := by
            rw [eq_top_iff]; intro y _
            rcases hz2 y with rfl | rfl
            · exact ⟨0, map_zero par⟩
            · refine ⟨⟨maskToF2 a f2.odd[0]!, (hodd_spec 0 (by positivity)).2.2⟩, ?_⟩
              change ∑ c : Fin a, maskToF2 a f2.odd[0]! c = 1
              have h1 : ∑ c : Fin a, maskToF2 a f2.odd[0]! c = ((maskToFinset a f2.odd[0]!).card : ZMod 2) := by
                unfold maskToF2 maskToFinset; rw [Finset.sum_boole]
              rw [h1, maskToFinset_card ha20 (hodd_spec 0 (by positivity)).1]
              have ho := (hodd_spec 0 (by positivity)).2.1
              have h2 : (popcount32 f2.odd[0]!).toNat = 2 * ((popcount32 f2.odd[0]!).toNat / 2) + 1 := by omega
              rw [h2]; push_cast; have h2z : (2 : ZMod 2) = 0 := by decide
              rw [h2z, zero_mul, zero_add]
          have hdimV : Module.finrank (ZMod 2) V = ell := by simpa using finrank_span_eq_card hli_f2
          have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker par) = ell - 1 := by
            have hrk := LinearMap.finrank_range_add_finrank_ker par
            have hr1 : Module.finrank (ZMod 2) (LinearMap.range par) = 1 := by rw [hpar_surj]; simp
            omega
          have hbij : EvSet.card = Fintype.card (LinearMap.ker par) := by
            rw [Fintype.card_subtype]
            refine Finset.card_bij
              (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2.1⟩ : V))
              (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hw).2.2⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, LinearMap.mem_ker.mp (Finset.mem_filter.mp hx).2⟩, Subtype.ext rfl⟩)
          rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker par), hker_dim]; simp [nEven]
        let Img : Finset (Fin a → ZMod 2) := (Finset.range nEven).image fun k => maskToF2 a f2.even[k]!
        have hImg_sub : Img ⊆ EvSet := fun w hw => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
          have hk_lt := Finset.mem_range.mp hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heven_spec k hk_lt).2.2, ?_⟩
          have h1 : ∑ c : Fin a, maskToF2 a f2.even[k]! c = ((maskToFinset a f2.even[k]!).card : ZMod 2) := by
            unfold maskToF2 maskToFinset; rw [Finset.sum_boole]
          rw [h1, maskToFinset_card ha20 (heven_spec k hk_lt).1]
          exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero (heven_spec k hk_lt).2.1)
        have hImg_card : Img.card = nEven := by
          dsimp only [Img]; rw [Finset.card_image_of_injOn, Finset.card_range]
          intro k1 h1 k2 h2 heq
          exact heven_inj k1 k2 (Finset.mem_range.mp h1) (Finset.mem_range.mp h2)
            (maskToF2_inj (heven_spec k1 (Finset.mem_range.mp h1)).1 (heven_spec k2 (Finset.mem_range.mp h2)).1 heq)
        have hImg_eq : Img = EvSet := Finset.eq_of_subset_of_card_le hImg_sub (by omega)
        have hm'_in_Ev : maskToF2 a m' ∈ EvSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'_old, ?_⟩
          have h1 : ∑ c : Fin a, maskToF2 a m' c = ((maskToFinset a m').card : ZMod 2) := by
            unfold maskToF2 maskToFinset; rw [Finset.sum_boole]
          rw [h1, maskToFinset_card ha20 hm'_hi]
          exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hm'_ev)
        rw [← hImg_eq] at hm'_in_Ev
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hm'_in_Ev
        have hk_lt := Finset.mem_range.mp hk
        have hm'_eq : f2.even[k]! = m' := maskToF2_inj (heven_spec k hk_lt).1 hm'_hi hkeq
        refine ⟨nEven + k, by rw [hpow_step]; omega, ?_⟩
        rw [(hF_new k hk_lt).1, hm'_eq]
        apply maskToF2_inj (fun c hc => by rw [bitAt32_xor, hsc_hi c hc, hm'_hi c hc]; rfl) hm_hi
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
          funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x t) with h | h <;> rw [h] <;> decide
        rw [maskToF2_xor, maskToF2_xor, add_comm (maskToF2 a m), ← add_assoc, hchar2, zero_add]
    · -- `usedWt` count!
      intro u hu
      rw [hF_used u hu, hused_eq u hu, hpow_step]
      have hsplit : (Finset.range (nEven + nEven)).filter (fun k => (popcount32 oddF[k]!).toNat = u) =
          ((Finset.range nEven).filter fun k => (popcount32 f2.odd[k]!).toNat = u) ∪
          (((Finset.range nEven).filter fun k => (popcount32 (sc ^^^ f2.even[k]!)).toNat = u).image (· + nEven)) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hk, hpc⟩
          by_cases hk1 : k < nEven
          · left; exact ⟨hk1, by rwa [(hF_old k hk1).1] at hpc⟩
          · right; refine ⟨k - nEven, ⟨by omega, ?_⟩, by omega⟩
            have he := (hF_new (k - nEven) (by omega)).1
            rw [show nEven + (k - nEven) = k by omega] at he; rwa [he] at hpc
        · rintro (⟨hk, hpc⟩ | ⟨j, ⟨hj, hpc⟩, rfl⟩)
          · exact ⟨by omega, by rw [(hF_old k hk).1]; exact hpc⟩
          · exact ⟨by omega, by have he := (hF_new j hj).1; rw [Nat.add_comm] at he; rw [he]; exact hpc⟩
      have hdisj : Disjoint ((Finset.range nEven).filter fun k => (popcount32 f2.odd[k]!).toNat = u)
          (((Finset.range nEven).filter fun k => (popcount32 (sc ^^^ f2.even[k]!)).toNat = u).image (· + nEven)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at h1 h2
        rcases h2 with ⟨j, _, rfl⟩; omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    · -- `0 ≤ curF.toInt`
      rw [hcurF_int]; omega
    · -- `curF.toInt ≤ 2^ell * 60000000000`
      have h2e : (2 : ℤ) ^ (ell + 1 - 1) = (nEven : ℤ) + (nEven : ℤ) := by exact_mod_cast hpow_step
      have hcur_ub' : f2.curRiesz.toInt ≤ (nEven : ℤ) * 60000000000 := by simpa [nEven] using hcur_ub
      rw [hcurF_int, h2e]; nlinarith
    · -- `curF` upper-bounds every subset `S` of odd supports of `O(vS)` in `oddF[0..2^ell-1]`!
      intro S hS
      let S1 := S.filter fun s => ∃ k < nEven, maskToFinset a f2.odd[k]! = s
      let S2 := S \ S1
      have hS_split : ∑ s ∈ S, fIntVal a dNum dDen s.card =
          (∑ s ∈ S1, fIntVal a dNum dDen s.card) + ∑ s ∈ S2, fIntVal a dNum dDen s.card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ S)).symm
      have hS1_le : ((∑ s ∈ S1, fIntVal a dNum dDen s.card : ℕ) : ℤ) ≤ f2.curRiesz.toInt := by
        apply hcur_bd S1
        intro s hs
        obtain ⟨x, hxO, rfl, _⟩ := hS s (Finset.mem_filter.mp hs).1
        obtain ⟨k, hk, hkeq⟩ := (Finset.mem_filter.mp hs).2
        exact ⟨x, hxO, rfl, k, hk, hkeq⟩
      have hS2_le : ((∑ s ∈ S2, fIntVal a dNum dDen s.card : ℕ) : ℤ) ≤ deltaF.toInt := by
        rw [hF_del]; norm_cast
        -- Each `s ∈ S2` maps injectively to `k < nEven` with `maskToFinset a (sc ^^^ f2.even[k]!) = s` AND `s.card ≥ wEll` (by greediness at level `ell`!)!
        have hmap : ∀ s ∈ S2, ∃ k < nEven, maskToFinset a (sc ^^^ f2.even[k]!) = s ∧ wEll ≤ s.card := by
          intro s hs
          have hsS := (Finset.mem_sdiff.mp hs).1
          have hs_not1 := (Finset.mem_sdiff.mp hs).2
          obtain ⟨x, hxO, rfl, k, hk, hkeq⟩ := hS s hsS
          rw [hpow_step] at hk
          have hk_ge : nEven ≤ k := by
            by_contra hlt; apply hs_not1
            exact Finset.mem_filter.mpr ⟨hsS, k, by omega, by rwa [(hF_old k (by omega)).1] at hkeq⟩
          have he := (hF_new (k - nEven) (by omega)).1
          rw [show nEven + (k - nEven) = k by omega] at he; rw [he] at hkeq
          -- `x` CANNOT lie in `span_ℚ(hU_0..hU_{ell-1})`, else `supp x ∈ V_ell`, putting `s ∈ S1`!
          have hx_not_pre : vecQ x ∉ Submodule.span ℚ (Set.range fun j : Fin ell =>
              vecQ (fun c => C.sg c * (C.brows ⟨j.1, by omega⟩).vec c.1)) := by
            intro hmem
            have hli_hU : LinearIndependent (ZMod 2) (fun j : Fin ell => fun c : Fin a =>
                ((C.sg c * (C.brows ⟨j.1, by omega⟩).vec c.1 : ℤ) : ZMod 2)) := by
              convert hli_f2 using 1; funext j
              exact (maskToF2_bitRow_supp (C.hvalid ⟨j.1, by omega⟩).1 C.sg C.hsg).symm
            have hx_tern := (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
            have hf2_m := supp_mem_f2Span_of_mem_ratSpan hli_hU hx_tern hmem
            have heq_f2 : maskToF2 a (sc ^^^ f2.even[k - nEven]!) = fun c : Fin a => (x c : ZMod 2) := by
              funext c; simp only [maskToF2]
              have hiff : bitAt32 (sc ^^^ f2.even[k - nEven]!) c.1 = true ↔ c ∈ supp x := by
                have := Finset.ext_iff.mp hkeq c; simpa [maskToFinset] using this
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
              rcases hx_tern c with h' | h' | h'
              · have ht := hiff.mpr (by omega)
                have hm1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
                simp [ht, h', hm1]
              · have hf : bitAt32 (sc ^^^ f2.even[k - nEven]!) c.1 = false :=
                  Bool.eq_false_iff.mpr fun h => by have := hiff.mp h; omega
                simp [hf, h']
              · have ht := hiff.mpr (by omega); simp [ht, h']
            have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            have hchar2 : ∀ z : Fin a → ZMod 2, z + z = 0 := fun z => by
              funext t; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (z t) with h | h <;> rw [h] <;> decide
            have hsc_in : maskToF2 a sc ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) := by
              have h1 : maskToF2 a (sc ^^^ f2.even[k - nEven]!) ∈
                  Submodule.span (ZMod 2) (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) := by
                rw [heq_f2]
                have hrng : (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) =
                    Set.range fun j : Fin ell => fun c : Fin a => ((C.sg c * (C.brows ⟨j.1, by omega⟩).vec c.1 : ℤ) : ZMod 2) := by
                  congr 1; funext j; exact maskToF2_bitRow_supp (C.hvalid ⟨j.1, by omega⟩).1 C.sg C.hsg
                rw [hrng]; exact hf2_m
              have h2 := (heven_spec (k - nEven) (by omega)).2.2
              have h3 := Submodule.add_mem _ h1 h2
              rw [maskToF2_xor, add_assoc, hchar2, add_zero] at h3; exact h3
            exact hsc_notin hsc_in
          have hgr := C.hgreedy_unsign.2.2.2 ⟨ell, hell⟩ x hxO hx_not_pre
          have hwt_ell : l1Weight (fun c => C.sg c * (C.brows ⟨ell, hell⟩).vec c.1) = wEll := by
            dsimp only [wEll]; rw [← (C.hvalid ⟨ell, hell⟩).2, (C.hvalid ⟨ell, hell⟩).1.wt_eq_sum_natAbs]
            unfold l1Weight; refine Finset.sum_congr rfl fun c _ => by rcases C.hsg c with hs' | hs' <;> simp [hs']
          have hwt_x : l1Weight x = (supp x).card :=
            (supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)).symm
          have hgr' : wEll ≤ (supp x).card := by
            rw [← hwt_ell, ← hwt_x]; exact hgr
          exact ⟨k - nEven, by omega, hkeq, hgr'⟩
        -- Sum over `S2` is bounded by sum over `Finset.range nEven` via injective map `s ↦ (hmap s hs).choose`!
        let kOf : Finset (Fin a) → ℕ := fun s => if hs : s ∈ S2 then (hmap s hs).choose else 0
        have hkOf_sub : S2.image kOf ⊆ Finset.range nEven := fun k hk => by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
          simp only [kOf, hs, ↓reduceDIte]; exact Finset.mem_range.mpr (hmap s hs).choose_spec.1
        have hkOf_inj : Set.InjOn kOf S2 := fun s1 h1 s2 h2 heq => by
          have h1' : s1 ∈ S2 := Finset.mem_coe.mp h1
          have h2' : s2 ∈ S2 := Finset.mem_coe.mp h2
          simp only [kOf, h1', h2', ↓reduceDIte] at heq
          have e1 := (hmap s1 h1').choose_spec.2.1; have e2 := (hmap s2 h2').choose_spec.2.1
          rw [← e1, ← e2, heq]
        calc ∑ s ∈ S2, fIntVal a dNum dDen s.card
            = ∑ k ∈ S2.image kOf, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
                fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0 := by
              rw [Finset.sum_image hkOf_inj]
              refine Finset.sum_congr rfl fun s hs => ?_
              simp only [kOf, hs, ↓reduceDIte]
              obtain ⟨hk_lt, hkeq, hge⟩ := (hmap s hs).choose_spec
              have hhi' : ∀ c ≥ a, bitAt32 (sc ^^^ f2.even[(hmap s hs).choose]!) c = false := fun c hc => by
                rw [bitAt32_xor, hsc_hi c hc, (heven_spec _ hk_lt).1 c hc]; rfl
              have hpc : (popcount32 (sc ^^^ f2.even[(hmap s hs).choose]!)).toNat = s.card := by
                rw [← maskToFinset_card ha20 hhi', hkeq]
              rw [hpc]; simp [hge]
          _ ≤ ∑ k ∈ Finset.range nEven, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
                fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0 :=
              Finset.sum_le_sum_of_subset hkOf_sub
      rw [hcurF_int, hS_split, Nat.cast_add]; omega
  -- By `f2Inv_riesz_gt`, `curF + maxRemRiesz (ell + 1) ... > rieszRhs`, so `f2PushAndCheck` returns `some f2New`!
  have hgt := f2Inv_riesz_gt hv_pos hv_inj C hr1 hr7 hra ha20 hdNum_le hdDen_pos hdDen_le hδ
    profile binomA fInt rieszRhs hprof_sz hprof_eq hbinom_eq hfInt_eq hrhs_eq hf2New_inv rfl
  -- Connect the `Id.run do` in `f2PushAndCheck` to `stF`!
  have hdo_push : (Id.run do
      let nEven := 1 <<< (ell - 1)
      let mut delta : Int64 := 0
      let mut odd := f2.odd
      let mut even := f2.even
      let mut used := f2.usedWt
      for k in [0 : nEven] do
        let newOdd := sc ^^^ even[k]!
        let newEven := sc ^^^ odd[k]!
        odd := odd.set! (nEven + k) newOdd
        even := even.set! (nEven + k) newEven
        let wt := (popcount32 newOdd).toNat
        used := used.set! wt (used[wt]! + 1)
        if wt >= wEll then delta := delta + fInt[wt]!
      let ech := f2.ech.set! ell red
      let piv := f2.piv.set! ell ((1 : UInt32) <<< UInt32.ofNat (msbIdx32 red))
      let curRiesz := f2.curRiesz + delta
      let remCap := maxRemRiesz (ell + 1) r a profile used binomA fInt
      if curRiesz + remCap <= rieszRhs then return none
      else return some { exact := true, ech, piv, odd, even, usedWt := used, curRiesz }) =
      (if curF + maxRemRiesz (ell + 1) r a profile usedF binomA fInt <= rieszRhs then none else some f2New) := by
    have hloop : (Id.run (forIn [0 : nEven] ((0 : Int64), f2.odd, f2.even, f2.usedWt) fun k st =>
        pure (ForInStep.yield (stepK st k)))) = (deltaF, oddF, evenF, usedF) := by
      rw [forIn_range_foldl]; simpa using hstF
    have hloop_do : (Id.run do
        let mut delta : Int64 := 0
        let mut odd := f2.odd
        let mut even := f2.even
        let mut used := f2.usedWt
        for k in [0 : nEven] do
          let newOdd := sc ^^^ even[k]!
          let newEven := sc ^^^ odd[k]!
          odd := odd.set! (nEven + k) newOdd
          even := even.set! (nEven + k) newEven
          let wt := (popcount32 newOdd).toNat
          used := used.set! wt (used[wt]! + 1)
          if wt >= wEll then delta := delta + fInt[wt]!
        return (delta, odd, even, used)) = (deltaF, oddF, evenF, usedF) := by
      rw [← hloop]; dsimp only [Id.run, pure, bind]
      apply congrArg (fun f => (forIn (m := Id) [0 : nEven] ((0 : Int64), f2.odd, f2.even, f2.usedWt) f).run)
      funext k ⟨d', o', e', u'⟩; dsimp only [stepK]; split_ifs <;> rfl
    have hne_eq : (1 <<< (ell - 1) : ℕ) = nEven := hnEven_shl
    simp only [hne_eq]
    change (let res := (Id.run do
        let mut delta : Int64 := 0
        let mut odd := f2.odd
        let mut even := f2.even
        let mut used := f2.usedWt
        for k in [0 : nEven] do
          let newOdd := sc ^^^ even[k]!
          let newEven := sc ^^^ odd[k]!
          odd := odd.set! (nEven + k) newOdd
          even := even.set! (nEven + k) newEven
          let wt := (popcount32 newOdd).toNat
          used := used.set! wt (used[wt]! + 1)
          if wt >= wEll then delta := delta + fInt[wt]!
        return (delta, odd, even, used))
      let curRiesz := f2.curRiesz + res.1
      let remCap := maxRemRiesz (ell + 1) r a profile res.2.2.2 binomA fInt
      if curRiesz + remCap <= rieszRhs then (none : Option F2State)
      else some { exact := true, ech := echF, piv := pivF, odd := res.2.1, even := res.2.2.1,
                  usedWt := res.2.2.2, curRiesz }) = _
    dsimp only; rw [hloop_do]
  rw [hdo_push]
  have hnot_le : ¬(curF + maxRemRiesz (ell + 1) r a profile usedF binomA fInt ≤ rieszRhs) :=
    fun h => not_lt_of_ge (Int64.le_iff_toInt_le.mp h) (Int64.lt_iff_toInt_lt.mp hgt)
  simp only [hnot_le, ↓reduceIte]
  exact ⟨f2New, rfl, hf2New_inv⟩

/-- Generic bridge: whenever `f2PushAndCheck` accepts (`= some f2New`) on a valid-sized `F2State`
with `1 ≤ ell < r`, `f2CandRieszOk` with the same `sc, ell, w` MUST return `true`! -/
lemma f2CandRieszOk_of_push {sc : UInt32} {ell w r a : ℕ} {f2 f2New : F2State}
    {profile binomA : Array Nat} {fInt : Array Int64} {rieszRhs : Int64}
    (hell1 : 1 ≤ ell) (_hell_r : ell < r)
    (heven_sz : 64 ≤ f2.even.size)
    (hpush : f2PushAndCheck sc ell w r a f2 profile binomA fInt rieszRhs = some f2New) :
    f2CandRieszOk sc ell w r a f2 profile binomA fInt rieszRhs = true := by
  unfold f2CandRieszOk
  unfold f2PushAndCheck at hpush
  by_cases hskip : (!f2.exact || ell >= MAX_F2_RANK) = true
  · simp [hskip]
  simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hpush ⊢
  have hell_lt7 : ell < 7 := by
    have hnot : ¬(ell ≥ 7) := fun h => hskip (by simp [MAX_F2_RANK, h])
    omega
  by_cases hred0 : f2Reduce sc f2.ech f2.piv ell == 0
  · simp [hred0]
  simp only [hred0, Bool.false_eq_true, ↓reduceIte] at hpush ⊢
  set nEven := 1 <<< (ell - 1)
  have hnEven_eq : nEven = 2 ^ (ell - 1) := by dsimp only [nEven]; rw [Nat.shiftLeft_eq, one_mul]
  have hnEven_le32 : nEven ≤ 32 := by
    rw [hnEven_eq]; have : 2 ^ (ell - 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega); omega
  let step4 (st : Int64 × Array UInt32 × Array UInt32 × Array Nat) (k : ℕ) :
      Int64 × Array UInt32 × Array UInt32 × Array Nat :=
    let (delta, odd, even, used) := st
    let newOdd := sc ^^^ even[k]!
    let newEven := sc ^^^ odd[k]!
    let wt := (popcount32 newOdd).toNat
    let delta' := if wt >= w then delta + fInt[wt]! else delta
    (delta', odd.set! (nEven + k) newOdd, even.set! (nEven + k) newEven, used.set! wt (used[wt]! + 1))
  let step2 (st : Int64 × Array Nat) (k : ℕ) : Int64 × Array Nat :=
    let (delta, used) := st
    let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
    let delta' := if wt >= w then delta + fInt[wt]! else delta
    (delta', used.set! wt (used[wt]! + 1))
  have hsync : ∀ m ≤ nEven,
      let st4 := (List.range m).foldl step4 (0, f2.odd, f2.even, f2.usedWt)
      let st2 := (List.range m).foldl step2 (0, f2.usedWt)
      st4.2.2.1.size = f2.even.size ∧
      (∀ j < nEven, st4.2.2.1[j]! = f2.even[j]!) ∧
      st4.1 = st2.1 ∧ st4.2.2.2 = st2.2 := by
    intro m
    induction m with
    | zero => intro _; exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩
    | succ m ihm =>
      intro hm
      obtain ⟨hsz, hold, hdel, hused⟩ := ihm (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st4 := (List.range m).foldl step4 (0, f2.odd, f2.even, f2.usedWt)
      set st2 := (List.range m).foldl step2 (0, f2.usedWt)
      rcases st4 with ⟨d4, o4, e4, u4⟩
      rcases st2 with ⟨d2, u2⟩
      dsimp only at hsz hold hdel hused
      dsimp only [step4, step2]
      rw [hold m (by omega), hdel, hused]
      simp only [Array.set!_eq_setIfInBounds]
      refine ⟨by simp [hsz], ?_, trivial, trivial⟩
      intro j hj
      have hlt : j < e4.size := by omega
      have hlt' : j < (e4.setIfInBounds (nEven + m) (sc ^^^ o4[m]!)).size := by simp [hlt]
      rw [getElem!_pos _ j hlt', Array.getElem_setIfInBounds (hj := hlt)]
      simp only [show nEven + m ≠ j by omega, ↓reduceIte, ← getElem!_pos e4 j hlt]
      exact hold j hj
  obtain ⟨_, _, hdel_eq, hused_eq⟩ := hsync nEven le_rfl
  set st4F := (List.range nEven).foldl step4 (0, f2.odd, f2.even, f2.usedWt)
  set st2F := (List.range nEven).foldl step2 (0, f2.usedWt)
  have hpush_do : (Id.run do
      let mut delta : Int64 := 0
      let mut odd := f2.odd
      let mut even := f2.even
      let mut used := f2.usedWt
      for k in [0 : nEven] do
        let newOdd := sc ^^^ even[k]!
        let newEven := sc ^^^ odd[k]!
        odd := odd.set! (nEven + k) newOdd
        even := even.set! (nEven + k) newEven
        let wt := (popcount32 newOdd).toNat
        used := used.set! wt (used[wt]! + 1)
        if wt >= w then delta := delta + fInt[wt]!
      return (delta, odd, even, used)) = st4F := by
    have h1 : (Id.run (forIn [0 : nEven] ((0 : Int64), f2.odd, f2.even, f2.usedWt)
        fun k st => pure (ForInStep.yield (step4 st k)))) = st4F := by
      rw [forIn_range_foldl]; simp [st4F]
    rw [← h1]; dsimp only [Id.run, pure, bind]
    apply congrArg (fun f => (forIn (m := Id) [0 : nEven] ((0 : Int64), f2.odd, f2.even, f2.usedWt) f).run)
    funext k ⟨d', o', e', u'⟩; dsimp only [step4]; split_ifs <;> rfl
  have hgt_push : f2.curRiesz + st2F.1 + maxRemRiesz (ell + 1) r a profile st2F.2 binomA fInt > rieszRhs := by
    have hpush' : (let res := (Id.run do
        let mut delta : Int64 := 0
        let mut odd := f2.odd
        let mut even := f2.even
        let mut used := f2.usedWt
        for k in [0 : nEven] do
          let newOdd := sc ^^^ even[k]!
          let newEven := sc ^^^ odd[k]!
          odd := odd.set! (nEven + k) newOdd
          even := even.set! (nEven + k) newEven
          let wt := (popcount32 newOdd).toNat
          used := used.set! wt (used[wt]! + 1)
          if wt >= w then delta := delta + fInt[wt]!
        return (delta, odd, even, used))
      let curRiesz := f2.curRiesz + res.1
      let remCap := maxRemRiesz (ell + 1) r a profile res.2.2.2 binomA fInt
      if curRiesz + remCap <= rieszRhs then (none : Option F2State)
      else some { exact := true, ech := f2.ech.set! ell (f2Reduce sc f2.ech f2.piv ell),
                  piv := f2.piv.set! ell ((1 : UInt32) <<< UInt32.ofNat (msbIdx32 (f2Reduce sc f2.ech f2.piv ell))),
                  odd := res.2.1, even := res.2.2.1, usedWt := res.2.2.2, curRiesz }) = some f2New := hpush
    dsimp only at hpush'
    rw [hpush_do, hdel_eq, hused_eq] at hpush'
    by_contra hle
    have hle' : f2.curRiesz + st2F.1 + maxRemRiesz (ell + 1) r a profile st2F.2 binomA fInt ≤ rieszRhs :=
      Int64.le_iff_toInt_le.mpr (le_of_not_gt (mt Int64.lt_iff_toInt_lt.mpr hle))
    simp [hle'] at hpush'
  by_cases hleaf : ell + 1 ≥ r
  · simp only [hleaf, ↓reduceIte]
    have hmax0 : maxRemRiesz (ell + 1) r a profile st2F.2 binomA fInt = 0 := by
      unfold maxRemRiesz; simp [hleaf]
    have hadd0 : ∀ x : Int64, x + 0 = x := fun x => Int64.toInt_inj.mp (by simp)
    rw [hmax0, hadd0] at hgt_push
    -- Prove `goLeaf 0 0 = st2F.1`!
    let stepD (d : Int64) (k : ℕ) : Int64 :=
      let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
      if wt >= w then d + fInt[wt]! else d
    have hgoLeaf : ∀ (k : ℕ) (hk : k ≤ nEven) (d : Int64),
        f2CandRieszOk.goLeaf sc w f2 fInt nEven k d = ((List.range nEven).drop k).foldl stepD d := by
      intro k
      induction hrem : nEven - k generalizing k with
      | zero =>
        intro hk d
        have hkeq : k = nEven := by omega
        subst hkeq; rw [f2CandRieszOk.goLeaf]; simp [List.drop_eq_nil_of_le (by simp : (List.range nEven).length ≤ nEven)]
      | succ rem ih =>
        intro hk d
        have hklt : k < nEven := by omega
        rw [f2CandRieszOk.goLeaf]
        simp only [show ¬(k ≥ nEven) by omega, ↓reduceIte]
        rw [ih (k + 1) (by omega) (by omega)]
        have hdrop : (List.range nEven).drop k = k :: (List.range nEven).drop (k + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [hklt])]; simp
        rw [hdrop, List.foldl_cons]
    have hproj : ∀ m, ((List.range m).foldl step2 (0, f2.usedWt)).1 = (List.range m).foldl stepD 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ← ihm]
    have hgl0 : f2CandRieszOk.goLeaf sc w f2 fInt nEven 0 0 = st2F.1 := by
      rw [hgoLeaf 0 (Nat.zero_le _) 0, List.drop_zero, ← hproj nEven]
    rw [hgl0]; exact decide_eq_true hgt_push
  · simp only [hleaf, ↓reduceIte]
    have hcand_do : (Id.run do
        let mut delta : Int64 := 0
        let mut used := f2.usedWt
        for k in [0 : nEven] do
          let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
          used := used.set! wt (used[wt]! + 1)
          if wt >= w then delta := delta + fInt[wt]!
        return (delta, used)) = st2F := by
      have h1 : (Id.run (forIn [0 : nEven] ((0 : Int64), f2.usedWt)
          fun k st => pure (ForInStep.yield (step2 st k)))) = st2F := by
        rw [forIn_range_foldl]; simp [st2F]
      rw [← h1]; dsimp only [Id.run, pure, bind]
      apply congrArg (fun f => (forIn (m := Id) [0 : nEven] ((0 : Int64), f2.usedWt) f).run)
      funext k ⟨d', u'⟩; dsimp only [step2]; split_ifs <;> rfl
    change (let res := (Id.run do
        let mut delta : Int64 := 0
        let mut used := f2.usedWt
        for k in [0 : nEven] do
          let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
          used := used.set! wt (used[wt]! + 1)
          if wt >= w then delta := delta + fInt[wt]!
        return (delta, used))
      let remCap := maxRemRiesz (ell + 1) r a profile res.2 binomA fInt
      decide (f2.curRiesz + res.1 + remCap > rieszRhs)) = true
    dsimp only; rw [hcand_do]; exact decide_eq_true hgt_push

/-- **Necessity of `f2CandRieszOk` (`f2CandRieszOk_necessary`):**
For the true next row `C.brows ⟨ell, hell⟩` with `wMin = profile[ell]! = l1Weight (h ⟨ell, hell⟩)`,
`f2CandRieszOk` MUST return `true`! -/
theorem f2CandRieszOk_necessary {n r a dNum dDen ell : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20) (hell : ell < r)
    (hdNum_le : dNum ≤ 20000) (hdDen_pos : 0 < dDen) (hdDen_le : dDen ≤ 10000)
    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    (profile binomA : Array Nat) (fInt : Array Int64) (rieszRhs : Int64)
    (hprof_sz : profile.size = r)
    (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))
    (hbinom_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → binomA[u]! = FastGenum.subspaceOddWtCap a (a - r) u)
    (hfInt_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → (fInt[u]!).toInt = (fIntVal a dNum dDen u : ℤ))
    (hrhs_eq : rieszRhs.toInt = ((dNum * 2 ^ a : ℕ) : ℤ))
    {f2 : F2State} (hf2 : F2Inv ell dNum dDen C f2) :
    f2CandRieszOk (C.brows ⟨ell, hell⟩).supp ell (l1Weight (h ⟨ell, hell⟩)) r a f2
      profile binomA fInt rieszRhs = true := by
  by_cases hex : f2.exact = true
  · obtain ⟨f2New, hpush, _⟩ := f2PushAndCheck_necessary hv_pos hv_inj C hr1 hr7 hra ha20 hell
      hdNum_le hdDen_pos hdDen_le hδ profile binomA fInt rieszRhs hprof_sz hprof_eq hbinom_eq hfInt_eq hrhs_eq hf2
    exact f2CandRieszOk_of_push hf2.hell1 hell (hf2.hexact hex).2.2.2.2.1 hpush
  · unfold f2CandRieszOk; simp [Bool.eq_false_iff.mpr hex]

/-- Helper: `f2CandRieszOk.goLeaf` equals `List.foldl` over `drop k (List.range nEven)`. -/
private lemma f2CandRieszOk_goLeaf_eq (sc : UInt32) (wEll : ℕ) (f2 : F2State) (fInt : Array Int64) (nEven : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ nEven) (d : Int64),
      f2CandRieszOk.goLeaf sc wEll f2 fInt nEven k d =
        ((List.range nEven).drop k).foldl
          (fun acc j =>
            let wt := (popcount32 (sc ^^^ f2.even[j]!)).toNat
            if wt >= wEll then acc + fInt[wt]! else acc) d := by
  intro k
  induction hrem : nEven - k generalizing k with
  | zero =>
    intro hk d
    have hkeq : k = nEven := by omega
    subst k
    rw [f2CandRieszOk.goLeaf]; simp [List.drop_eq_nil_of_le (by simp : (List.range nEven).length ≤ nEven)]
  | succ rem ih =>
    intro hk d
    have hklt : k < nEven := by omega
    rw [f2CandRieszOk.goLeaf]
    have hnot : ¬(k ≥ nEven) := by omega
    simp only [hnot, ↓reduceIte]
    rw [ih (k + 1) (by omega) (by omega)]
    have hdrop : (List.range nEven).drop k = k :: (List.range nEven).drop (k + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp [hklt])]; simp
    rw [hdrop, List.foldl_cons]

set_option maxHeartbeats 2400000 in
/-- **Equal-Tail Necessity of `f2CandRieszOk` (`f2CandRieszOk_necessary_any_eq`):**
Used by `searchEqTail` (line 1205) when filtering ALL remaining rows `C.brows ⟨t, ht⟩` (`ell ≤ t < r`)
of an equal-weight tail (`∀ j ∈ [ell, r), l1Weight (h j) = w`): `f2CandRieszOk` MUST return `true`
for EVERY `t ∈ [ell, r)`! -/
theorem f2CandRieszOk_necessary_any_eq {n r a dNum dDen ell t : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20)
    (ht1 : ell ≤ t) (ht2 : t < r)
    (heq_tail : ∀ j, ell ≤ j → (hj : j < r) → l1Weight (h ⟨j, hj⟩) = l1Weight (h ⟨ell, by omega⟩))
    (hdNum_le : dNum ≤ 20000) (hdDen_pos : 0 < dDen) (hdDen_le : dDen ≤ 10000)
    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    (profile binomA : Array Nat) (fInt : Array Int64) (rieszRhs : Int64)
    (hprof_sz : profile.size = r)
    (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))
    (hbinom_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → binomA[u]! = FastGenum.subspaceOddWtCap a (a - r) u)
    (hfInt_eq : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → (fInt[u]!).toInt = (fIntVal a dNum dDen u : ℤ))
    (hrhs_eq : rieszRhs.toInt = ((dNum * 2 ^ a : ℕ) : ℤ))
    {f2 : F2State} (hf2 : F2Inv ell dNum dDen C f2) :
    f2CandRieszOk (C.brows ⟨t, ht2⟩).supp ell (l1Weight (h ⟨ell, by omega⟩)) r a f2
      profile binomA fInt rieszRhs = true := by
  classical
  have hell : ell < r := by omega
  by_cases hte : t = ell
  · subst hte
    exact f2CandRieszOk_necessary hv_pos hv_inj C hr1 hr7 hra ha20 hell
      hdNum_le hdDen_pos hdDen_le hδ profile binomA fInt rieszRhs hprof_sz hprof_eq hbinom_eq hfInt_eq hrhs_eq hf2
  by_cases hskip : (!f2.exact || ell >= MAX_F2_RANK) = true
  · unfold f2CandRieszOk; simp [hskip]
  have hex : f2.exact = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hskip
    exact Bool.eq_true_of_not_eq_false hskip.1
  have hell_lt7 : ell < 7 := by
    have hnot : ¬(ell ≥ 7) := fun h => hskip (by simp [MAX_F2_RANK, h])
    omega
  set sc := (C.brows ⟨t, ht2⟩).supp
  by_cases hred0 : f2Reduce sc f2.ech f2.piv ell == 0
  · unfold f2CandRieszOk; simp [hskip, hred0]
  have hred_ne : f2Reduce sc f2.ech f2.piv ell ≠ 0 := fun h => by simp [h] at hred0
  obtain ⟨_, hech_sz, hpiv_sz, hodd_sz, heven_sz, hused_sz,
    hech_hi, hech_nz, hpiv_eq, hdiag, hech_span, hli_f2,
    hodd_spec, heven_spec, hodd_inj, heven_inj, hodd_surj, hused_eq,
    hcur_nn, hcur_ub, hcur_bd⟩ := hf2.hexact hex
  have hell1 : 1 ≤ ell := hf2.hell1
  have hsc_hi : ∀ c ≥ a, bitAt32 sc c = false := fun c hc => by
    dsimp only [sc, BitRow.supp]; rw [bitAt32_or, ((C.hvalid ⟨t, ht2⟩).1.hiZero c hc).1, ((C.hvalid ⟨t, ht2⟩).1.hiZero c hc).2]; rfl
  have hsc_odd : (popcount32 sc).toNat % 2 = 1 := by
    dsimp only [sc, BitRow.supp]; rw [← (C.hvalid ⟨t, ht2⟩).1.wtEq, (C.hvalid ⟨t, ht2⟩).2]
    exact Nat.odd_iff.mp (C.hwt_ge3 ⟨t, ht2⟩).2.2
  have hsc_notin : maskToF2 a sc ∉ Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) := by
    rw [← hech_span, ← f2Reduce_eq_zero_iff ha20 f2.ech f2.piv sc hech_hi hech_nz hpiv_eq hdiag hsc_hi]
    exact hred_ne
  set wEll := l1Weight (h ⟨ell, hell⟩)
  set nEven := 2 ^ (ell - 1)
  have hnEven_shl : (1 <<< (ell - 1) : ℕ) = nEven := by rw [Nat.shiftLeft_eq, one_mul]
  have hnEven_le32 : nEven ≤ 32 := by
    have : 2 ^ (ell - 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega); omega
  -- Evaluate pure `(delta, used)` fold for `sc` over `k ∈ [0, nEven)`!
  let step2 (st : Int64 × Array Nat) (k : ℕ) : Int64 × Array Nat :=
    let (delta, used) := st
    let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
    let delta' := if wt >= wEll then delta + fInt[wt]! else delta
    (delta', used.set! wt (used[wt]! + 1))
  have hfold2 : ∀ m ≤ nEven,
      let (delta, used) := (List.range m).foldl step2 (0, f2.usedWt)
      used.size = f2.usedWt.size ∧
      (∀ u ≤ a, used[u]! = f2.usedWt[u]! + ((Finset.range m).filter fun k => (popcount32 (sc ^^^ f2.even[k]!)).toNat = u).card) ∧
      delta.toInt = ((∑ k ∈ Finset.range m, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
          fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨rfl, fun _ _ => by simp, by simp⟩
    | succ m ihm =>
      intro hm
      obtain ⟨hu_sz, hpre_used, hpre_del⟩ := ihm (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range m).foldl step2 (0, f2.usedWt)
      rcases st with ⟨delta, used⟩
      dsimp only at hu_sz hpre_used hpre_del
      dsimp only [step2]
      set newOdd := sc ^^^ f2.even[m]!
      set wt := (popcount32 newOdd).toNat
      have hnewOdd_hi : ∀ c ≥ a, bitAt32 newOdd c = false := fun c hc => by
        dsimp only [newOdd]; rw [bitAt32_xor, hsc_hi c hc, (heven_spec m (by omega)).1 c hc]; rfl
      have hwt_le_a : wt ≤ a := by
        dsimp only [wt]; rw [← maskToFinset_card ha20 hnewOdd_hi]; simpa using Finset.card_le_univ (maskToFinset a newOdd)
      have hwt_odd : wt % 2 = 1 := by
        dsimp only [wt, newOdd]
        rw [popcount32_xor_parity ha20 hsc_hi (heven_spec m (by omega)).1, Nat.add_mod, hsc_odd, (heven_spec m (by omega)).2.1]
      have hdel_le : delta.toInt ≤ (m : ℤ) * 60000000000 := by
        rw [hpre_del]
        have h1 : (∑ k ∈ Finset.range m, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
            fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0) ≤ m * 60000000000 := by
          calc _ ≤ ∑ _k ∈ Finset.range m, 60000000000 := Finset.sum_le_sum fun k hk => by
                split_ifs with hge
                · have hk_lt := Finset.mem_range.mp hk
                  have hhi' : ∀ c ≥ a, bitAt32 (sc ^^^ f2.even[k]!) c = false := fun c hc => by
                    rw [bitAt32_xor, hsc_hi c hc, (heven_spec k (by omega)).1 c hc]; rfl
                  have hle' : (popcount32 (sc ^^^ f2.even[k]!)).toNat ≤ a := by
                    rw [← maskToFinset_card ha20 hhi']; simpa using Finset.card_le_univ (maskToFinset a (sc ^^^ f2.even[k]!))
                  have hw3' : 3 ≤ (popcount32 (sc ^^^ f2.even[k]!)).toNat := by have := (C.hwt_ge3 ⟨ell, hell⟩).1; omega
                  unfold fIntVal
                  have hpow : 2 ^ (a - (popcount32 (sc ^^^ f2.even[k]!)).toNat) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
                  have h217 : 2 ^ 17 = 131072 := by decide
                  have hlin : 2 * (dNum + (popcount32 (sc ^^^ f2.even[k]!)).toNat * dDen) ≤ 2 * (20000 + 20 * 10000) := by nlinarith
                  calc _ ≤ 2 * (20000 + 20 * 10000) * 131072 := Nat.mul_le_mul hlin (h217 ▸ hpow)
                    _ ≤ 60000000000 := by decide
                · exact Nat.zero_le _
            _ = m * 60000000000 := by simp
        exact_mod_cast h1
      simp only [Array.set!_eq_setIfInBounds]
      refine ⟨by simp [hu_sz], ?_, ?_⟩
      · intro u hu
        have hlt_u : u < used.size := by omega
        have hlt_u' : u < (used.setIfInBounds wt (used[wt]! + 1)).size := by simp [hlt_u]
        rw [getElem!_pos (used.setIfInBounds wt (used[wt]! + 1)) u hlt_u', Array.getElem_setIfInBounds (hj := hlt_u), Finset.range_add_one, Finset.filter_insert]
        by_cases hwu : wt = u
        · subst hwu
          have hwt_eq_m : (popcount32 (sc ^^^ f2.even[m]!)).toNat = wt := rfl
          have hnotm : m ∉ (Finset.range m).filter (fun k => (popcount32 (sc ^^^ f2.even[k]!)).toNat = wt) := by
            simp [Finset.mem_filter, Finset.mem_range]
          simp only [↓reduceIte, hpre_used wt hwt_le_a, hwt_eq_m, Finset.card_insert_of_notMem hnotm]
          omega
        · have hwt_eq_m : (popcount32 (sc ^^^ f2.even[m]!)).toNat = wt := rfl
          simp only [hwu, ↓reduceIte, hwt_eq_m, ← getElem!_pos used u hlt_u, hpre_used u hu]
      · rw [Finset.sum_range_succ, Nat.cast_add]
        have hwt_eq_m : (popcount32 (sc ^^^ f2.even[m]!)).toNat = wt := rfl
        by_cases hge : wt ≥ wEll
        · simp only [hge, hwt_eq_m, ↓reduceIte]
          have hw3' : 3 ≤ wt := by have := (C.hwt_ge3 ⟨ell, hell⟩).1; omega
          have hf_eq := hfInt_eq wt hwt_le_a hw3' hwt_odd
          have hf_ub : fIntVal a dNum dDen wt ≤ 60000000000 := by
            unfold fIntVal
            have hpow : 2 ^ (a - wt) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
            have h217 : 2 ^ 17 = 131072 := by decide
            have hlin : 2 * (dNum + wt * dDen) ≤ 2 * (20000 + 20 * 10000) := by nlinarith
            calc _ ≤ 2 * (20000 + 20 * 10000) * 131072 := Nat.mul_le_mul hlin (h217 ▸ hpow)
              _ ≤ 60000000000 := by decide
          rw [int64_toInt_add (by rw [hpre_del, hf_eq]; nlinarith) (by rw [hf_eq]; nlinarith), hpre_del, hf_eq]
        · simp only [hge, hwt_eq_m, ↓reduceIte, Nat.cast_zero, add_zero]; exact hpre_del
  rcases hst2F : (List.range nEven).foldl step2 (0, f2.usedWt) with ⟨deltaF, usedF⟩
  have hfoldF := hfold2 nEven le_rfl
  rw [hst2F] at hfoldF
  obtain ⟨hu_sz, hF_used, hF_del⟩ := hfoldF
  -- Now prove `f2.curRiesz + deltaF + maxRemRiesz (ell + 1) r a profile usedF binomA fInt > rieszRhs`!
  let vS : Fin a → ℕ := fun c => v (C.S c)
  let hU : Fin r → Fin a → ℤ := fun k c => C.sg c * (C.brows k).vec c.1
  have hvS_pos : ∀ c, 0 < vS c := fun c => hv_pos (C.S c)
  have hvS_inj : Function.Injective vS := hv_inj.comp C.S.injective
  have hδ0 : 0 ≤ rieszDelta n := le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hδ
  obtain ⟨K, hK_sub, hK_pair, hK_riesz⟩ := RelationCaps.universal_support_dedup_riesz_le hvS_pos hvS_inj hδ0
  let Ksupps : Finset (Finset (Fin a)) := K.image supp
  have hK_gt_nat : dNum * 2 ^ a < ∑ s ∈ Ksupps, fIntVal a dNum dDen s.card := by
    have hK_gt_δ : rieszDelta n < ∑ x ∈ K, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      by_contra hle; push Not at hle; exact not_le_of_gt C.hriesz_vS (hK_riesz hle)
    let d0 : ℝ := (dNum : ℝ) / (dDen : ℝ)
    have hK_gt_d0 : d0 < ∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      by_contra hle; push Not at hle
      have hsum_inv_le1 : (∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) ≤ 1 := by
        by_cases hKemp : K = ∅
        · rw [hKemp]; simp
        · have hd0_pos : 0 < d0 := by
            obtain ⟨x0, hx0⟩ := Finset.ne_empty_iff_nonempty.mp hKemp
            have hwt0 : 0 < (l1Weight x0 : ℝ) := by
              obtain ⟨q, hq⟩ := (Finset.mem_filter.mp (hK_sub hx0)).2; exact_mod_cast (by omega : 0 < l1Weight x0)
            have hpos_term : 0 < (l1Weight x0 : ℝ) / (2 : ℝ) ^ l1Weight x0 := by positivity
            have hle_sum : (l1Weight x0 : ℝ) / (2 : ℝ) ^ l1Weight x0 ≤
                ∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
              calc _ ≤ (d0 + (l1Weight x0 : ℝ)) / (2 : ℝ) ^ l1Weight x0 :=
                    div_le_div_of_nonneg_right (by have : 0 ≤ d0 := div_nonneg (Nat.cast_nonneg dNum) (Nat.cast_nonneg dDen); linarith) (by positivity)
                _ ≤ _ := Finset.single_le_sum (f := fun x => (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)
                    (fun x _ => div_nonneg (by
                      have : 0 ≤ d0 := div_nonneg (Nat.cast_nonneg dNum) (Nat.cast_nonneg dDen)
                      have : (0 : ℝ) ≤ l1Weight x := Nat.cast_nonneg _; linarith) (by positivity)) hx0
            linarith
          have h1 : d0 * ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x ≤ d0 := by
            calc d0 * ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x
                = ∑ x ∈ K, d0 / (2 : ℝ) ^ l1Weight x := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
              _ ≤ ∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := Finset.sum_le_sum fun x _ =>
                  div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ l1Weight x := Nat.cast_nonneg _; linarith) (by positivity)
              _ ≤ d0 := hle
          nlinarith
      have hsplit : ∀ δ' : ℝ, (∑ x ∈ K, (δ' + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) - δ' =
          δ' * ((∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) - 1) + ∑ x ∈ K, (l1Weight x : ℝ) / (2 : ℝ) ^ l1Weight x := fun δ' => by
        have : ∑ x ∈ K, (δ' + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
            δ' * (∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) + ∑ x ∈ K, (l1Weight x : ℝ) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
        linarith
      have hle_δ : (∑ x ∈ K, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) - rieszDelta n ≤
          (∑ x ∈ K, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) - d0 := by
        rw [hsplit (rieszDelta n), hsplit d0]; nlinarith
      linarith
    have hK_le_supps : ((dNum * 2 ^ a : ℕ) : ℝ) < ((∑ s ∈ Ksupps, fIntVal a dNum dDen s.card : ℕ) : ℝ) := by
      have hdDenR : (0 : ℝ) < (dDen : ℝ) := by exact_mod_cast hdDen_pos
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
      have hmul : (dNum : ℝ) * (2 : ℝ) ^ a < ∑ x ∈ K, ((dNum : ℝ) + (l1Weight x : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - l1Weight x) := by
        have h1 := mul_lt_mul_of_pos_right hK_gt_d0 (mul_pos hdDenR h2a_pos)
        have hl : d0 * ((dDen : ℝ) * (2 : ℝ) ^ a) = (dNum : ℝ) * (2 : ℝ) ^ a := by dsimp only [d0]; field_simp [ne_of_gt hdDenR]
        rw [hl, Finset.sum_mul] at h1
        refine lt_of_lt_of_eq h1 (Finset.sum_congr rfl fun x hx => ?_)
        have hle_a : l1Weight x ≤ a := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx)).1).1)]
          simpa using Finset.card_le_univ (supp x)
        have hpow : (2 : ℝ) ^ a = (2 : ℝ) ^ l1Weight x * (2 : ℝ) ^ (a - l1Weight x) := by rw [← pow_add, Nat.add_sub_cancel' hle_a]
        dsimp only [d0]; rw [hpow]; field_simp [ne_of_gt hdDenR, show (2 : ℝ) ^ l1Weight x ≠ 0 by positivity]
      have hgroup : (∑ x ∈ K, ((dNum : ℝ) + (l1Weight x : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - l1Weight x)) ≤
          ∑ s ∈ Ksupps, (fIntVal a dNum dDen s.card : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := K) (t := Ksupps) (g := supp)
          (fun x hx => Finset.mem_image_of_mem supp hx)]
        refine Finset.sum_le_sum fun s _ => ?_
        have hfib_wt : ∀ x ∈ K.filter (fun x => supp x = s), l1Weight x = s.card := fun x hx => by
          have h1 := Finset.mem_filter.mp hx
          rw [← h1.2, supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub h1.1)).1).1)]
        have hfib_card : (K.filter (fun x => supp x = s)).card ≤ 2 := by
          by_cases hemp : (K.filter (fun x => supp x = s)) = ∅
          · rw [hemp]; simp
          obtain ⟨x0, hx0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
          have hsub2 : K.filter (fun x => supp x = s) ⊆ {x0, -x0} := fun y hy => by
            have hyK := (Finset.mem_filter.mp hy).1; have hx0K := (Finset.mem_filter.mp hx0).1
            have hsupp_eq : supp y = supp x0 := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx0).2.symm
            have hsv : suppVec y = suppVec x0 := by
              funext c
              have h1 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hyK)).1).1 c
              have h2 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx0K)).1).1 c
              have hmem_iff : c ∈ supp y ↔ c ∈ supp x0 := by rw [hsupp_eq]
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_iff
              simp only [suppVec]
              rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2] at hmem_iff ⊢
            rcases hK_pair x0 hx0K y hyK hsv.symm with rfl | rfl <;> simp
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
        have hconst : ∑ x ∈ K.filter (fun x => supp x = s), ((dNum : ℝ) + (l1Weight x : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - l1Weight x) =
            ((K.filter (fun x => supp x = s)).card : ℝ) * (((dNum : ℝ) + (s.card : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - s.card)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun x hx => by rw [hfib_wt x hx]
        rw [hconst]; unfold fIntVal; push_cast
        have h2le : ((K.filter (fun x => supp x = s)).card : ℝ) ≤ 2 := by exact_mod_cast hfib_card
        have hnn : 0 ≤ ((dNum : ℝ) + (s.card : ℝ) * (dDen : ℝ)) * (2 : ℝ) ^ (a - s.card) := by positivity
        nlinarith
      simpa [Nat.cast_sum] using lt_of_lt_of_le hmul hgroup
    exact_mod_cast hK_le_supps
  -- Partition `Ksupps` into `S_in = Ksupps ∩ U0`, `S_new = Ksupps ∩ Unew`, `S_rem = Ksupps \ (U0 ∪ Unew)`!
  let U0 : Finset (Finset (Fin a)) := (Finset.range nEven).image fun k => maskToFinset a f2.odd[k]!
  let Unew : Finset (Finset (Fin a)) := (Finset.range nEven).image fun k => maskToFinset a (sc ^^^ f2.even[k]!)
  have hUnew_hi : ∀ k < nEven, ∀ c ≥ a, bitAt32 (sc ^^^ f2.even[k]!) c = false := fun k hk c hc => by
    rw [bitAt32_xor, hsc_hi c hc, (heven_spec k hk).1 c hc]; rfl
  have hU_disj : Disjoint U0 Unew := by
    rw [Finset.disjoint_left]; intro s h1 h2
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp h2
    have hmeq : sc ^^^ f2.even[k2]! = f2.odd[k1]! :=
      maskToFinset_inj (hUnew_hi k2 (Finset.mem_range.mp hk2)) (hodd_spec k1 (Finset.mem_range.mp hk1)).1 heq
    apply hsc_notin
    have hf2eq := congrArg (maskToF2 a) hmeq
    rw [maskToF2_xor] at hf2eq
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hchar2 : ∀ x : Fin a → ZMod 2, x + x = 0 := fun x => by
      funext c; simp only [Pi.add_apply, Pi.zero_apply]; rcases hz2 (x c) with h | h <;> rw [h] <;> decide
    have hsc_eq : maskToF2 a sc = maskToF2 a f2.odd[k1]! + maskToF2 a f2.even[k2]! := by
      have := congrArg (fun z => z + maskToF2 a f2.even[k2]!) hf2eq
      rwa [add_assoc, hchar2, add_zero] at this
    rw [hsc_eq]
    exact Submodule.add_mem _ (hodd_spec k1 (Finset.mem_range.mp hk1)).2.2 (heven_spec k2 (Finset.mem_range.mp hk2)).2.2
  have hU0_card : U0.card = nEven := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k1 hk1 k2 hk2 heq
      exact hodd_inj k1 k2 (Finset.mem_range.mp hk1) (Finset.mem_range.mp hk2)
        (maskToFinset_inj (hodd_spec k1 (Finset.mem_range.mp hk1)).1 (hodd_spec k2 (Finset.mem_range.mp hk2)).1 heq)
  have hUnew_inj : ∀ k1 k2, k1 < nEven → k2 < nEven → sc ^^^ f2.even[k1]! = sc ^^^ f2.even[k2]! → k1 = k2 := by
    intro k1 k2 hk1 hk2 heq
    apply heven_inj k1 k2 hk1 hk2
    rw [uint32_eq_iff_bitAt32]; intro c _
    have h := congrArg (fun z => bitAt32 z c) heq
    rw [bitAt32_xor, bitAt32_xor] at h
    cases h1 : bitAt32 sc c <;> cases h2 : bitAt32 f2.even[k1]! c <;> cases h3 : bitAt32 f2.even[k2]! c <;>
      simp [h1, h2, h3] at h ⊢
  have hUnew_card : Unew.card = nEven := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k1 hk1 k2 hk2 heq
      exact hUnew_inj k1 k2 (Finset.mem_range.mp hk1) (Finset.mem_range.mp hk2)
        (maskToFinset_inj (hUnew_hi k1 (Finset.mem_range.mp hk1)) (hUnew_hi k2 (Finset.mem_range.mp hk2)) heq)
  let S_in : Finset (Finset (Fin a)) := Ksupps ∩ U0
  let S_new : Finset (Finset (Fin a)) := Ksupps ∩ Unew
  let S_rem : Finset (Finset (Fin a)) := Ksupps \ (U0 ∪ Unew)
  have hpart_sum : ∑ s ∈ Ksupps, fIntVal a dNum dDen s.card =
      (∑ s ∈ S_in, fIntVal a dNum dDen s.card) +
      (∑ s ∈ S_new, fIntVal a dNum dDen s.card) +
      (∑ s ∈ S_rem, fIntVal a dNum dDen s.card) := by
    have h1 : Ksupps = (S_in ∪ S_new) ∪ S_rem := by
      ext s; simp only [S_in, S_new, S_rem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hd1 : Disjoint S_in S_new :=
      Finset.disjoint_left.mpr fun s h1 h2 => Finset.disjoint_left.mp hU_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hd2 : Disjoint (S_in ∪ S_new) S_rem :=
      Finset.disjoint_left.mpr fun s h1 h2 => by
        simp only [S_in, S_new, S_rem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  -- Helper: any `s ∈ Ksupps \ U0` has `s.card ≥ wEll`!
  have hnotU0_ge : ∀ s ∈ Ksupps, s ∉ U0 → wEll ≤ s.card := by
    intro s hsK hsNot
    obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hsK
    have hxO := hK_sub hxK
    have hx_not_pre : vecQ x ∉ Submodule.span ℚ (Set.range fun j : Fin ell => vecQ (hU ⟨j.1, by omega⟩)) := by
      intro hmem
      have hx_tern := (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
      have hli_hU : LinearIndependent (ZMod 2) (fun j : Fin ell => fun c : Fin a => (hU ⟨j.1, by omega⟩ c : ZMod 2)) := by
        convert hli_f2 using 1; funext j
        exact (maskToF2_bitRow_supp (C.hvalid ⟨j.1, by omega⟩).1 C.sg C.hsg).symm
      have hf2_mem := supp_mem_f2Span_of_mem_ratSpan hli_hU hx_tern hmem
      let brs := mkBitRow a (fun c : Fin a => if c ∈ supp x then 1 else 0)
      have hbrs := mkBitRow_spec ha20 (fun c : Fin a => if c ∈ supp x then 1 else 0) (fun c => by split_ifs <;> simp)
      have hbrs_hi : ∀ c ≥ a, bitAt32 brs.supp c = false := fun c hc => by
        dsimp only [BitRow.supp]; rw [bitAt32_or, (hbrs.1.hiZero c hc).1, (hbrs.1.hiZero c hc).2]; rfl
      have hbrs_set : maskToFinset a brs.supp = supp x := by
        rw [maskToFinset_bitRow_supp hbrs.1]; ext c
        have hb2 := hbrs.2 c
        unfold supp at hb2 ⊢; unfold BitRow.vecFin
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb2 ⊢
        rw [hb2]
        by_cases hcs : x c ≠ 0 <;> simp [hcs]
      have hbrs_f2 : maskToF2 a brs.supp = fun c : Fin a => (x c : ZMod 2) := by
        funext c; simp only [maskToF2]
        have hiff : bitAt32 brs.supp c.1 = true ↔ c ∈ supp x := by
          simpa [maskToFinset] using Finset.ext_iff.mp hbrs_set c
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        rcases hx_tern c with h' | h' | h'
        · have ht : bitAt32 brs.supp c.1 = true := hiff.mpr (by omega)
          have hm1 : (-1 : ZMod 2) = 1 := by decide
          simp [ht, h', hm1]
        · have hf : bitAt32 brs.supp c.1 = false := Bool.eq_false_iff.mpr (fun h => by have := hiff.mp h; omega); simp [hf, h']
        · have ht : bitAt32 brs.supp c.1 = true := hiff.mpr (by omega); simp [ht, h']
      have hbrs_odd : (popcount32 brs.supp).toNat % 2 = 1 := by
        rw [← maskToFinset_card ha20 hbrs_hi, hbrs_set, supp_card_eq_l1Weight (mem_ternaryBox.mpr hx_tern)]
        exact Nat.odd_iff.mp (Finset.mem_filter.mp hxO).2
      have hbrs_span : maskToF2 a brs.supp ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) := by
        rw [hbrs_f2]
        have heq_rng : (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) =
            Set.range fun j : Fin ell => fun c : Fin a => (hU ⟨j.1, by omega⟩ c : ZMod 2) := by
          congr 1; funext j; exact maskToF2_bitRow_supp (C.hvalid ⟨j.1, by omega⟩).1 C.sg C.hsg
        rw [heq_rng]; exact hf2_mem
      obtain ⟨k, hk, hkeq⟩ := hodd_surj brs.supp hbrs_hi hbrs_odd hbrs_span
      exact hsNot (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [hkeq, hbrs_set]⟩)
    have hgr := C.hgreedy_unsign.2.2.2 ⟨ell, hell⟩ x hxO hx_not_pre
    have hwt_ell : l1Weight (hU ⟨ell, hell⟩) = wEll := by
      dsimp only [wEll]; rw [← (C.hvalid ⟨ell, hell⟩).2, (C.hvalid ⟨ell, hell⟩).1.wt_eq_sum_natAbs]
      unfold l1Weight hU; refine Finset.sum_congr rfl fun c _ => by rcases C.hsg c with hs' | hs' <;> simp [hs']
    rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)]
    rw [← hwt_ell]; exact hgr
  -- Bound 1: `∑ S_in ≤ f2.curRiesz`!
  have hSin_le : ((∑ s ∈ S_in, fIntVal a dNum dDen s.card : ℕ) : ℤ) ≤ f2.curRiesz.toInt := by
    apply hcur_bd S_in; intro s hs
    obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).1
    obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).2
    exact ⟨x, hK_sub hxK, rfl, k, Finset.mem_range.mp hk, hkeq⟩
  -- Bound 2: `∑ S_new ≤ deltaF`!
  have hSnew_le : ((∑ s ∈ S_new, fIntVal a dNum dDen s.card : ℕ) : ℤ) ≤ deltaF.toInt := by
    rw [hF_del]
    have hnat : ∑ s ∈ S_new, fIntVal a dNum dDen s.card ≤
        ∑ k ∈ Finset.range nEven, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
          fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0 := by
      let Knew : Finset ℕ := (Finset.range nEven).filter fun k => maskToFinset a (sc ^^^ f2.even[k]!) ∈ S_new
      have hbij : ∑ k ∈ Knew, fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat =
          ∑ s ∈ S_new, fIntVal a dNum dDen s.card := by
        refine Finset.sum_bij (fun k _ => maskToFinset a (sc ^^^ f2.even[k]!)) ?_ ?_ ?_ ?_
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro k1 h1 k2 h2 heq
          have hk1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
          have hk2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
          exact hUnew_inj k1 k2 hk1 hk2 (maskToFinset_inj (hUnew_hi k1 hk1) (hUnew_hi k2 hk2) heq)
        · intro s hs
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).2
          exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkeq.symm ▸ hs⟩, hkeq⟩
        · intro k hk
          rw [maskToFinset_card ha20 (hUnew_hi k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))]
      rw [← hbij]
      calc ∑ k ∈ Knew, fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat
          = ∑ k ∈ Knew, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
              fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            have hmemS := (Finset.mem_filter.mp hk).2
            have hsK := (Finset.mem_inter.mp hmemS).1
            have hsNotU0 : maskToFinset a (sc ^^^ f2.even[k]!) ∉ U0 :=
              fun h0 => Finset.disjoint_left.mp hU_disj h0 (Finset.mem_inter.mp hmemS).2
            have hge := hnotU0_ge _ hsK hsNotU0
            rw [maskToFinset_card ha20 (hUnew_hi k hk_lt)] at hge
            simp [hge]
        _ ≤ ∑ k ∈ Finset.range nEven, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
              fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact_mod_cast hnat
  -- Bound 3: `∑ S_rem ≤ maxRemRiesz`!
  -- First show `usedF[u]! = ((U0 ∪ Unew).filter (card = u)).card` and `(S_rem ∪ U0 ∪ Unew)` lies in `span_{𝔽₂}(H)`!
  have hU01_u_card : ∀ u ≤ a, ((U0 ∪ Unew).filter fun s => s.card = u).card = usedF[u]! := by
    intro u hua
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hU_disj), hF_used u hua, hused_eq u hua]
    congr 1
    · symm; refine Finset.card_bij (fun k _ => maskToFinset a f2.odd[k]!) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk.1, rfl⟩,
          by rw [maskToFinset_card ha20 (hodd_spec k hk.1).1, hk.2]⟩
      · intro k1 h1 k2 h2 heq; simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
        exact hodd_inj k1 k2 h1.1 h2.1 (maskToFinset_inj (hodd_spec k1 h1.1).1 (hodd_spec k2 h2.1).1 heq)
      · intro s hs; simp only [Finset.mem_filter] at hs
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs.1
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, by rw [← maskToFinset_card ha20 (hodd_spec k (Finset.mem_range.mp hk)).1, hs.2]⟩, rfl⟩
    · symm; refine Finset.card_bij (fun k _ => maskToFinset a (sc ^^^ f2.even[k]!)) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk.1, rfl⟩,
          by rw [maskToFinset_card ha20 (hUnew_hi k hk.1), hk.2]⟩
      · intro k1 h1 k2 h2 heq; simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
        exact hUnew_inj k1 k2 h1.1 h2.1 (maskToFinset_inj (hUnew_hi k1 h1.1) (hUnew_hi k2 h2.1) heq)
      · intro s hs; simp only [Finset.mem_filter] at hs
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs.1
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, by rw [← maskToFinset_card ha20 (hUnew_hi k (Finset.mem_range.mp hk)), hs.2]⟩, rfl⟩
  -- Total cardinality bound on `S_rem`: `S_rem.card + 2^ell ≤ 2^(r - 1)`!
  have hSrem_card : S_rem.card + 2 ^ ell ≤ 2 ^ (r - 1) := by
    have hsat_r := exists_saturated_basis_with_index (le_of_lt hra) C.hgreedy_unsign.2.1
      (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (C.hgreedy_unsign.1 k)).1).2)
    obtain ⟨bSat, _, _, _, _, _, _, hbSat, _, _⟩ := hsat_r
    let Wf2 : Submodule (ZMod 2) (Fin a → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range fun k : Fin r => fun c : Fin a => (bSat k c : ZMod 2))
    have hWf2_dim : Module.finrank (ZMod 2) Wf2 ≤ r :=
      le_trans (finrank_span_le_card (Set.range fun k : Fin r => fun c : Fin a => (bSat k c : ZMod 2)))
        (by simpa using Finset.card_image_le (f := fun k : Fin r => fun c : Fin a => (bSat k c : ZMod 2)) (s := Finset.univ))
    have hmem_Wf2_of_rat : ∀ z : Fin a → ℤ, vecQ z ∈ Submodule.span ℚ (Set.range fun k => vecQ (hU k)) →
        (fun c : Fin a => (z c : ZMod 2)) ∈ Wf2 := by
      intro z hz
      obtain ⟨c, hc⟩ := hbSat z hz
      have hpt : (fun i : Fin a => (z i : ZMod 2)) = ∑ k : Fin r, (c k : ZMod 2) • (fun i : Fin a => (bSat k i : ZMod 2)) := by
        funext i; have := congrFun hc i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [this]; push_cast; rfl
      rw [hpt]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hmem_Wf2_of_f2 : ∀ m : UInt32,
        maskToF2 a m ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin r => maskToF2 a (C.brows i).supp) →
        maskToF2 a m ∈ Wf2 := by
      intro m hm
      have hsub : Submodule.span (ZMod 2) (Set.range fun i : Fin r => maskToF2 a (C.brows i).supp) ≤ Wf2 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        dsimp only
        rw [maskToF2_bitRow_supp (C.hvalid i).1 C.sg C.hsg]
        exact hmem_Wf2_of_rat (hU i) (Submodule.subset_span ⟨i, rfl⟩)
      exact hsub hm
    let Tall := S_rem ∪ (U0 ∪ Unew)
    have hTall_le : Tall.card ≤ 2 ^ (r - 1) := by
      apply card_odd_supps_in_f2Span_le hr1 Wf2 hWf2_dim Tall
      · intro s hs
        rcases Finset.mem_union.mp hs with hsR | hsU
        · obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hsR).1
          rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1)]
          exact (Finset.mem_filter.mp (hK_sub hxK)).2
        · rcases Finset.mem_union.mp hsU with h0 | h1
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h0
            rw [maskToFinset_card ha20 (hodd_spec k (Finset.mem_range.mp hk)).1]
            exact Nat.odd_iff.mpr (hodd_spec k (Finset.mem_range.mp hk)).2.1
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
            rw [maskToFinset_card ha20 (hUnew_hi k (Finset.mem_range.mp hk))]
            exact Nat.odd_iff.mpr (by
              rw [popcount32_xor_parity ha20 hsc_hi (heven_spec k (Finset.mem_range.mp hk)).1, Nat.add_mod, hsc_odd,
                (heven_spec k (Finset.mem_range.mp hk)).2.1])
      · intro s hs
        rcases Finset.mem_union.mp hs with hsR | hsU
        · obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hsR).1
          have hx_tern := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1
          have hind : (fun c : Fin a => if c ∈ supp x then (1 : ZMod 2) else 0) = fun c => (x c : ZMod 2) := by
            funext c; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx_tern c with h' | h' | h' <;> simp [h']
          rw [hind]
          exact hmem_Wf2_of_rat x (C.hgreedy_unsign.2.2.1 x (hK_sub hxK))
        · have hsub_pre : Submodule.span (ZMod 2) (Set.range fun i : Fin ell => maskToF2 a (C.brows ⟨i.1, by omega⟩).supp) ≤
              Submodule.span (ZMod 2) (Set.range fun i : Fin r => maskToF2 a (C.brows i).supp) :=
            Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, hi⟩
          rcases Finset.mem_union.mp hsU with h0 | h1
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h0
            have hind : (fun c : Fin a => if c ∈ maskToFinset a f2.odd[k]! then (1 : ZMod 2) else 0) = maskToF2 a f2.odd[k]! := by
              funext c; simp [maskToFinset, maskToF2]
            rw [hind]; exact hmem_Wf2_of_f2 _ (hsub_pre (hodd_spec k (Finset.mem_range.mp hk)).2.2)
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
            have hind : (fun c : Fin a => if c ∈ maskToFinset a (sc ^^^ f2.even[k]!) then (1 : ZMod 2) else 0) =
                maskToF2 a (sc ^^^ f2.even[k]!) := by
              funext c; simp [maskToFinset, maskToF2]
            rw [hind]; apply hmem_Wf2_of_f2; rw [maskToF2_xor]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨t, ht2⟩, rfl⟩)
              (hsub_pre (heven_spec k (Finset.mem_range.mp hk)).2.2)
    have hdisj_all : Disjoint S_rem (U0 ∪ Unew) := Finset.sdiff_disjoint
    have hpow_ell : 2 ^ ell = nEven + nEven := by
      have : ell = (ell - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      dsimp only [nEven]; ring
    rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hU_disj, hU0_card, hUnew_card] at hTall_le
    omega
  -- Now finish both `ell + 1 ≥ r` (`goLeaf` branch) and `ell + 1 < r` (`maxRemRiesz` branch)!
  have hdel_nn : 0 ≤ deltaF.toInt := by rw [hF_del]; exact Int.natCast_nonneg _
  have hdel_ub : deltaF.toInt ≤ (nEven : ℤ) * 60000000000 := by
    rw [hF_del]
    have h1 : (∑ k ∈ Finset.range nEven, if (popcount32 (sc ^^^ f2.even[k]!)).toNat ≥ wEll then
        fIntVal a dNum dDen (popcount32 (sc ^^^ f2.even[k]!)).toNat else 0) ≤ nEven * 60000000000 := by
      calc _ ≤ ∑ _k ∈ Finset.range nEven, 60000000000 := Finset.sum_le_sum fun k hk => by
            split_ifs with hge
            · have hle' : (popcount32 (sc ^^^ f2.even[k]!)).toNat ≤ a := by
                rw [← maskToFinset_card ha20 (hUnew_hi k (Finset.mem_range.mp hk))]; simpa using Finset.card_le_univ (maskToFinset a (sc ^^^ f2.even[k]!))
              have hw3' : 3 ≤ (popcount32 (sc ^^^ f2.even[k]!)).toNat := by have := (C.hwt_ge3 ⟨ell, hell⟩).1; omega
              unfold fIntVal
              have hpow : 2 ^ (a - (popcount32 (sc ^^^ f2.even[k]!)).toNat) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
              have h217 : 2 ^ 17 = 131072 := by decide
              have hlin : 2 * (dNum + (popcount32 (sc ^^^ f2.even[k]!)).toNat * dDen) ≤ 2 * (20000 + 20 * 10000) := by nlinarith
              calc _ ≤ 2 * (20000 + 20 * 10000) * 131072 := Nat.mul_le_mul hlin (h217 ▸ hpow)
                _ ≤ 60000000000 := by decide
            · exact Nat.zero_le _
        _ = nEven * 60000000000 := by simp
    exact_mod_cast h1
  have hn32 : (nEven : ℤ) ≤ 32 := by exact_mod_cast hnEven_le32
  have hcur_le32 : f2.curRiesz.toInt ≤ 32 * 60000000000 := by
    have h1 : f2.curRiesz.toInt ≤ (nEven : ℤ) * 60000000000 := by exact_mod_cast hcur_ub
    nlinarith
  have hcur_add : (f2.curRiesz + deltaF).toInt = f2.curRiesz.toInt + deltaF.toInt :=
    int64_toInt_add (by nlinarith) (by nlinarith)
  unfold f2CandRieszOk
  simp only [hskip, hred0, Bool.false_eq_true, ↓reduceIte]
  by_cases hleaf : ell + 1 ≥ r
  · simp only [hleaf, ↓reduceIte]
    have hrem_eq0 : S_rem = ∅ := by
      have hpow_eq : 2 ^ (r - 1) = 2 ^ ell := by congr 1; omega
      exact Finset.card_eq_zero.mp (by omega)
    have hSrem_sum : ∑ s ∈ S_rem, fIntVal a dNum dDen s.card = 0 := by rw [hrem_eq0]; simp
    have hgt_cur : rieszRhs < f2.curRiesz + deltaF := by
      rw [Int64.lt_iff_toInt_lt, hrhs_eq, hcur_add]
      have hnat : ((dNum * 2 ^ a : ℕ) : ℤ) < ((∑ s ∈ Ksupps, fIntVal a dNum dDen s.card : ℕ) : ℤ) := by exact_mod_cast hK_gt_nat
      rw [hpart_sum, hSrem_sum, add_zero, Nat.cast_add] at hnat
      linarith [hSin_le, hSnew_le]
    let stepD (d : Int64) (k : ℕ) : Int64 :=
      let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
      if wt >= wEll then d + fInt[wt]! else d
    have hproj : ∀ m, ((List.range m).foldl step2 (0, f2.usedWt)).1 = (List.range m).foldl stepD 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ← ihm]
    have hgl0 : f2CandRieszOk.goLeaf sc wEll f2 fInt (1 <<< (ell - 1)) 0 0 = deltaF := by
      rw [hnEven_shl, f2CandRieszOk_goLeaf_eq sc wEll f2 fInt nEven 0 (Nat.zero_le _) 0, List.drop_zero, ← hproj nEven, hst2F]
    rw [hgl0]; exact decide_eq_true hgt_cur
  · simp only [hleaf, ↓reduceIte]
    -- Partition `S_rem.toList` into bins `[2^(m-1) - 2^ell, 2^m - 2^ell)` for `m ∈ [ell+1, r)`!
    let Lrem := S_rem.toList
    let Bm (m : ℕ) : Finset ℕ := (Finset.Ico (2 ^ (m - 1) - 2 ^ ell) (2 ^ m - 2 ^ ell)).filter (· < Lrem.length)
    let cM (m u : ℕ) : ℕ := ((Bm m).filter fun i => (Lrem[i]!).card = u).card
    have hLlen : Lrem.length = S_rem.card := Finset.length_toList S_rem
    have hSrem_le_max : ((∑ s ∈ S_rem, fIntVal a dNum dDen s.card : ℕ) : ℤ) ≤
        (maxRemRiesz (ell + 1) r a profile usedF binomA fInt).toInt ∧
        (maxRemRiesz (ell + 1) r a profile usedF binomA fInt).toInt ≤ 64 * 60000000000 := by
      -- Verify all 3 hypotheses of `maxRemRiesz_sound`!
      have hsat_r := exists_saturated_basis_with_index (le_of_lt hra) C.hgreedy_unsign.2.1
        (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (C.hgreedy_unsign.1 k)).1).2)
      obtain ⟨bSat, _, _, _, _, _, _, hbSat, _, _⟩ := hsat_r
      have hpart_Ico : (Finset.Ico (ell + 1) r).biUnion Bm = Finset.range Lrem.length := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, Bm]
        constructor
        · rintro ⟨_, _, _, hi⟩; exact hi
        · intro hi
          -- Find unique `m ∈ [ell + 1, r)` with `2^(m-1) ≤ i + 2^ell < 2^m`!
          have hhi : i + 2 ^ ell < 2 ^ (r - 1) := by omega
          have hlo : 2 ^ ell ≤ i + 2 ^ ell := by omega
          have hex : ∃ m, ell + 1 ≤ m ∧ m < r ∧ 2 ^ (m - 1) ≤ i + 2 ^ ell ∧ i + 2 ^ ell < 2 ^ m := by
            have hrec : ∀ k, ell + 1 ≤ k → k ≤ r → i + 2 ^ ell < 2 ^ (k - 1) →
                ∃ m, ell + 1 ≤ m ∧ m < k ∧ 2 ^ (m - 1) ≤ i + 2 ^ ell ∧ i + 2 ^ ell < 2 ^ m := by
              intro k; induction k with
              | zero => omega
              | succ k ihk =>
                intro hk1 hk2 hlt
                by_cases hlt' : i + 2 ^ ell < 2 ^ (k - 1)
                · by_cases hk_eq : k ≤ ell
                  · have hpow_le : 2 ^ (k - 1) ≤ 2 ^ ell := Nat.pow_le_pow_right (by omega) (by omega)
                    omega
                  · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ihk (by omega) (by omega) hlt'
                    exact ⟨m, hm1, by omega, hm3, hm4⟩
                · have hk_gt : ell < k := by
                    by_contra hle
                    have hle' : k ≤ ell := by omega
                    have : 2 ^ k ≤ 2 ^ ell := Nat.pow_le_pow_right (by omega) hle'
                    simp at hlt; omega
                  refine ⟨k, by omega, Nat.lt_succ_self k, by omega, ?_⟩
                  simpa using hlt
            exact hrec r (by omega) le_rfl hhi
          obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hex
          have hpow_le : 2 ^ ell ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow_le2 : 2 ^ ell ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          exact ⟨m, ⟨hm1, hm2⟩, ⟨by omega, by omega⟩, hi⟩
      have hBm_disj : ∀ m1 ∈ Finset.Ico (ell + 1) r, ∀ m2 ∈ Finset.Ico (ell + 1) r, m1 ≠ m2 → Disjoint (Bm m1) (Bm m2) := by
        intro m1 hm1 m2 hm2 hne
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Bm, Finset.mem_filter, Finset.mem_Ico] at hi1 hi2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : 2 ^ m1 ≤ 2 ^ (m2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have : 2 ^ m2 ≤ 2 ^ (m1 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hcM_sum_u : ∀ u, (∑ m ∈ Finset.Ico (ell + 1) r, cM m u) = (S_rem.filter fun s => s.card = u).card := by
        intro u
        have h1 : (∑ m ∈ Finset.Ico (ell + 1) r, cM m u) =
            ((Finset.range Lrem.length).filter fun i => (Lrem[i]!).card = u).card := by
          rw [← hpart_Ico, Finset.filter_biUnion, Finset.card_biUnion]
          intro m1 hm1 m2 hm2 hne; exact Finset.disjoint_filter_filter (hBm_disj m1 hm1 m2 hm2 hne)
        rw [h1]
        refine Finset.card_bij (fun i _ => Lrem[i]!) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          have hmemL : Lrem[i]! ∈ Lrem := by rw [getElem!_pos Lrem i hi.1]; exact List.getElem_mem hi.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hmemL, hi.2⟩
        · intro i1 h1 i2 h2 heq
          simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
          rw [getElem!_pos Lrem i1 h1.1, getElem!_pos Lrem i2 h2.1] at heq
          exact (List.Nodup.getElem_inj_iff (Finset.nodup_toList S_rem)).mp heq
        · intro s hs
          simp only [Finset.mem_filter] at hs
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hs.1)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by rw [getElem!_pos Lrem i hi, heq, hs.2]⟩,
            by rw [getElem!_pos Lrem i hi, heq]⟩
      have hms := maxRemRiesz_sound hr1 hr7 ha20 (by omega : 1 ≤ ell + 1)
        hdNum_le hdDen_le profile usedF binomA fInt hprof_sz
        (fun i hi => by rw [hprof_eq i hi]; have := C.hwt_ge3 ⟨i, hi⟩; exact ⟨this.1, this.2.1, Nat.odd_iff.mp this.2.2⟩)
        (fun i j hij hj => by rw [hprof_eq i (by omega), hprof_eq j hj]; exact C.hmono ⟨i, by omega⟩ ⟨j, hj⟩ hij)
        hfInt_eq cM
        (fun m u hm1 hm2 hpos => by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
          have hiBm := (Finset.mem_filter.mp hi).1
          have hi_lt : i < Lrem.length := (Finset.mem_filter.mp hiBm).2
          have hmemS : Lrem[i]! ∈ S_rem := Finset.mem_toList.mp (by rw [getElem!_pos Lrem i hi_lt]; exact List.getElem_mem hi_lt)
          have hcard : (Lrem[i]!).card = u := (Finset.mem_filter.mp hi).2
          have hsK := (Finset.mem_sdiff.mp hmemS).1
          have hsNotU0 : Lrem[i]! ∉ U0 := fun h0 => (Finset.mem_sdiff.mp hmemS).2 (Finset.mem_union_left _ h0)
          have hge := hnotU0_ge _ hsK hsNotU0
          obtain ⟨x, hxK, hx_eq⟩ := Finset.mem_image.mp hsK
          have hodd_x := (Finset.mem_filter.mp (hK_sub hxK)).2
          have hwt_x : l1Weight x = u := by
            rw [← hcard, ← hx_eq, supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1)]
          have hprof_m : profile[m]! = wEll := by rw [hprof_eq m hm2]; exact heq_tail m (by omega) hm2
          have hle_a : u ≤ a := by rw [← hcard]; simpa using Finset.card_le_univ (Lrem[i]!)
          exact ⟨by omega, hle_a, Nat.odd_iff.mp (hwt_x ▸ hodd_x)⟩)
        (fun u hua hu3 huodd => by
          rw [hcM_sum_u u, hbinom_eq u hua hu3 huodd, ← hU01_u_card u hua]
          let Su := (S_rem.filter fun s => s.card = u) ∪ ((U0 ∪ Unew).filter fun s => s.card = u)
          have hdisj_u : Disjoint (S_rem.filter fun s => s.card = u) ((U0 ∪ Unew).filter fun s => s.card = u) :=
            Finset.disjoint_filter_filter Finset.sdiff_disjoint
          have hSu_le : Su.card ≤ FastGenum.subspaceOddWtCap a (a - r) u := by
            apply card_supps_le_fg_subspaceOddWtCap ha20 hr1 hra (Nat.odd_iff.mpr huodd) hua C.hgreedy_unsign.2.1
              (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (C.hgreedy_unsign.1 k)).1).2) Su
              (fun s hs => by rcases Finset.mem_union.mp hs with h | h <;> exact (Finset.mem_filter.mp h).2)
            refine ⟨bSat, hbSat, fun s hs w hw => ?_⟩
            have horth_z : ∀ z : Fin a → ℤ, vecQ z ∈ Submodule.span ℚ (Set.range fun k => vecQ (hU k)) →
                ∑ i : Fin a, w i * (z i : ZMod 2) = 0 := by
              intro z hz; obtain ⟨c, hc⟩ := hbSat z hz
              have hzi : ∀ i : Fin a, (z i : ZMod 2) = ∑ k : Fin r, (c k : ZMod 2) * (bSat k i : ZMod 2) := fun i => by
                have := congrFun hc i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
                rw [this]; push_cast; rfl
              calc ∑ i : Fin a, w i * (z i : ZMod 2)
                  = ∑ i : Fin a, ∑ k : Fin r, (c k : ZMod 2) * (w i * (bSat k i : ZMod 2)) :=
                    Finset.sum_congr rfl fun i _ => by rw [hzi i, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
                _ = ∑ k : Fin r, (c k : ZMod 2) * (∑ i : Fin a, w i * (bSat k i : ZMod 2)) := by
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
                _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hw k, mul_zero]
            have horth_f2 : ∀ m : UInt32,
                maskToF2 a m ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin r => maskToF2 a (C.brows j).supp) →
                ∑ i ∈ maskToFinset a m, w i = 0 := by
              intro m hm
              have hsum1 : ∑ i ∈ maskToFinset a m, w i = ∑ i : Fin a, w i * maskToF2 a m i := by
                unfold maskToFinset maskToF2; rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun i _ => by cases bitAt32 m i.1 <;> simp
              rw [hsum1]; rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm; rcases hm with ⟨c, hc⟩
              have hpt : ∀ i : Fin a, maskToF2 a m i = c.sum fun j a => a * (hU j i : ZMod 2) := fun i => by
                have := congrFun hc i; simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
                rw [← this]; refine Finset.sum_congr rfl fun j _ => by rw [maskToF2_bitRow_supp (C.hvalid j).1 C.sg C.hsg]
              simp_rw [hpt, Finsupp.sum, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hfact : ∑ i : Fin a, w i * (c j * (hU j i : ZMod 2)) = c j * ∑ i : Fin a, w i * (hU j i : ZMod 2) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              rw [hfact, horth_z (hU j) (Submodule.subset_span ⟨j, rfl⟩), mul_zero]
            have hsub_pre : Submodule.span (ZMod 2) (Set.range fun j : Fin ell => maskToF2 a (C.brows ⟨j.1, by omega⟩).supp) ≤
                Submodule.span (ZMod 2) (Set.range fun j : Fin r => maskToF2 a (C.brows j).supp) :=
              Submodule.span_mono fun _ ⟨j, hj⟩ => ⟨⟨j.1, by omega⟩, hj⟩
            rcases Finset.mem_union.mp hs with hsR | hsU
            · obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hsR).1).1
              have hx_tern := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1
              have hsum1 : ∑ i ∈ supp x, w i = ∑ i : Fin a, w i * (x i : ZMod 2) := by
                unfold supp; rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun i _ => by rcases hx_tern i with h' | h' | h' <;> simp [h']
              rw [hsum1]; exact horth_z x (C.hgreedy_unsign.2.2.1 x (hK_sub hxK))
            · rcases Finset.mem_union.mp (Finset.mem_filter.mp hsU).1 with h0 | h1
              · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h0
                exact horth_f2 _ (hsub_pre (hodd_spec k (Finset.mem_range.mp hk)).2.2)
              · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
                apply horth_f2; rw [maskToF2_xor]
                exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨t, ht2⟩, rfl⟩)
                  (hsub_pre (heven_spec k (Finset.mem_range.mp hk)).2.2)
          rw [Finset.card_union_of_disjoint hdisj_u] at hSu_le; omega)
        (fun t' ht1' ht2' => by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : ell + 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hsum_bm : ∑ u ∈ Finset.range (a + 1), cM m u = (Bm m).card := by
            have hbi : Bm m = (Finset.range (a + 1)).biUnion fun u => (Bm m).filter fun i => (Lrem[i]!).card = u := by
              ext i; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              exact ⟨fun hi => ⟨(Lrem[i]!).card, by
                  have hc : (Lrem[i]!).card ≤ a := by simpa using Finset.card_le_univ (Lrem[i]!)
                  omega, hi, rfl⟩,
                     fun ⟨_, _, hi, _⟩ => hi⟩
            conv_rhs => rw [hbi]
            rw [Finset.card_biUnion]
            intro u1 _ u2 _ hne; exact Finset.disjoint_left.mpr fun i h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hsum_bm]
          calc (Bm m).card ≤ (Finset.Ico (2 ^ (m - 1) - 2 ^ ell) (2 ^ m - 2 ^ ell)).card := Finset.card_filter_le _ _
            _ = (2 ^ m - 2 ^ ell) - (2 ^ (m - 1) - 2 ^ ell) := Nat.card_Ico _ _
            _ = 2 ^ (m - 1) := by
                have h1 : 2 ^ ell ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
                have h2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
                  have : m = (m - 1) + 1 := by omega
                  conv_lhs => rw [this, pow_succ]
                  ring
                rw [h2, Nat.add_sub_assoc h1, Nat.add_sub_cancel])
      -- Show `∑ m, ∑ u, cM m u * fIntVal u = ∑ s ∈ S_rem, fIntVal s.card`!
      have hsum_eq : ∑ m ∈ Finset.Ico (ell + 1) r, ∑ u ∈ Finset.range (a + 1), cM m u * fIntVal a dNum dDen u =
          ∑ s ∈ S_rem, fIntVal a dNum dDen s.card := by
        rw [Finset.sum_comm]
        have h1 : ∑ u ∈ Finset.range (a + 1), ∑ m ∈ Finset.Ico (ell + 1) r, cM m u * fIntVal a dNum dDen u =
            ∑ u ∈ Finset.range (a + 1), (S_rem.filter fun s => s.card = u).card * fIntVal a dNum dDen u :=
          Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, hcM_sum_u u]
        rw [h1]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := S_rem) (t := Finset.range (a + 1)) (g := Finset.card)
          (fun s _ => Finset.mem_range.mpr (by have := Finset.card_le_univ s; simp at this; omega))
          (fun s => fIntVal a dNum dDen s.card)
        rw [← hfib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const, smul_eq_mul]
      rw [hsum_eq] at hms
      exact ⟨hms.2.1, hms.2.2⟩
    have hgt_tot : rieszRhs < f2.curRiesz + deltaF + maxRemRiesz (ell + 1) r a profile usedF binomA fInt := by
      rw [Int64.lt_iff_toInt_lt, hrhs_eq]
      have hadd2 : ((f2.curRiesz + deltaF) + maxRemRiesz (ell + 1) r a profile usedF binomA fInt).toInt =
          (f2.curRiesz + deltaF).toInt + (maxRemRiesz (ell + 1) r a profile usedF binomA fInt).toInt :=
        int64_toInt_add (by rw [hcur_add]; linarith [hSrem_le_max.1, Int.natCast_nonneg (∑ s ∈ S_rem, fIntVal a dNum dDen s.card)])
          (by rw [hcur_add]; nlinarith [hSrem_le_max.2])
      rw [hadd2, hcur_add]
      have hnat : ((dNum * 2 ^ a : ℕ) : ℤ) < ((∑ s ∈ Ksupps, fIntVal a dNum dDen s.card : ℕ) : ℤ) := by exact_mod_cast hK_gt_nat
      rw [hpart_sum, Nat.cast_add, Nat.cast_add] at hnat
      linarith [hSin_le, hSnew_le, hSrem_le_max.1]
    have hcand_do : (Id.run do
        let mut delta : Int64 := 0
        let mut used := f2.usedWt
        for k in [0 : 1 <<< (ell - 1)] do
          let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
          used := used.set! wt (used[wt]! + 1)
          if wt >= wEll then delta := delta + fInt[wt]!
        return (delta, used)) = (deltaF, usedF) := by
      have h1 : (Id.run (forIn [0 : nEven] ((0 : Int64), f2.usedWt)
          fun k st => pure (ForInStep.yield (step2 st k)))) = (deltaF, usedF) := by
        rw [forIn_range_foldl]; simpa using hst2F
      rw [hnEven_shl, ← h1]; dsimp only [Id.run, pure, bind]
      apply congrArg (fun f => (forIn (m := Id) [0 : nEven] ((0 : Int64), f2.usedWt) f).run)
      funext k ⟨d', u'⟩; dsimp only [step2]; split_ifs <;> rfl
    change (let res := (Id.run do
        let mut delta : Int64 := 0
        let mut used := f2.usedWt
        for k in [0 : 1 <<< (ell - 1)] do
          let wt := (popcount32 (sc ^^^ f2.even[k]!)).toNat
          used := used.set! wt (used[wt]! + 1)
          if wt >= wEll then delta := delta + fInt[wt]!
        return (delta, used))
      let remCap := maxRemRiesz (ell + 1) r a profile res.2 binomA fInt
      decide (f2.curRiesz + res.1 + remCap > rieszRhs)) = true
    dsimp only; rw [hcand_do]; exact decide_eq_true hgt_tot

/-! ## §5A. Riesz Nonnegativity (`1 + ∑_E 2^{-w} - ∑_O 2^{-w} ≥ 0`) -/

/-- Exact discrete-grid nonnegativity of the Riesz product constant term:
for ANY speed tuple `vS : Fin a → ℕ`,
`0 ≤ 1 + ∑_{x ∈ E(vS)} 2^{-wt x} - ∑_{x ∈ O(vS)} 2^{-wt x}`!
This proves monotonicity of the full signed Riesz inequality `(O - E) > δ` when replacing `δ` by
any rational lower bound `d0 = dNum / dDen ≤ δ`. -/
lemma one_add_even_sub_odd_nonneg {a : ℕ} (vS : Fin a → ℕ) :
    0 ≤ 1 +
      (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (1 : ℝ) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
        (1 : ℝ) / (2 : ℝ) ^ l1Weight x) := by
  classical
  let N : ℕ := (∑ i : Fin a, vS i) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let gridT : Fin N → ℝ := fun k => ((k : ℕ) : ℝ) / (N : ℝ)
  have hgrid_nn : 0 ≤ ∑ k : Fin N, ∏ j : Fin a, (1 - Real.cos (2 * Real.pi * (vS j : ℝ) * gridT k)) :=
    Finset.sum_nonneg fun k _ => Finset.prod_nonneg fun j _ => by
      linarith [Real.cos_le_one (2 * Real.pi * (vS j : ℝ) * gridT k)]
  have hone_sub_cos : ∀ θ : ℝ, ((1 - Real.cos θ : ℝ) : ℂ) =
      ∑ c ∈ ({-1, 0, 1} : Finset ℤ), ((-1 / 2 : ℂ) ^ c.natAbs) * Complex.exp ((c : ℂ) * ((θ : ℂ) * Complex.I)) := by
    intro θ
    have hcos : Complex.cos (θ : ℂ) =
        (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
      rw [Complex.cos, neg_mul]
    have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast; rw [hcos]
    simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]; ring
  have hprod_exp : ∀ k : Fin N,
      ((∏ j : Fin a, (1 - Real.cos (2 * Real.pi * (vS j : ℝ) * gridT k)) : ℝ) : ℂ) =
      ∑ h ∈ ternaryBox a, ((-1 / 2 : ℂ) ^ l1Weight h) *
        Complex.exp (((∑ j : Fin a, h j * (vS j : ℤ) : ℤ) : ℂ) *
          (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
    intro k
    rw [Complex.ofReal_prod]
    simp_rw [hone_sub_cos]
    rw [Finset.prod_univ_sum]
    change (∑ h ∈ ternaryBox a, _) = _
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Complex.exp_sum]
    congr 1; congr 1
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [gridT]; push_cast; ring
  have hsum_exp : ∀ m : ℤ, m.natAbs < N →
      (∑ k : Fin N, Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))) =
        if m = 0 then (N : ℂ) else 0 := by
    intro m hm
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
    have hterm : ∀ k : Fin N,
        Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) = ζ ^ (k : ℕ) := fun k => by
      dsimp only [ζ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
    by_cases hm0 : m = 0
    · subst hm0; have hζ1 : ζ = 1 := by simp [ζ]
      simp [hζ1]
    · simp only [hm0, ↓reduceIte]
      have hζ_ne : ζ ≠ 1 := by
        intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
        have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
        have hdiv : (m : ℂ) / (N : ℂ) = (q : ℂ) := by
          apply mul_left_cancel₀ h2pi_ne
          calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
            _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
        have hmulZ : m = q * (N : ℤ) := by exact_mod_cast (div_eq_iff hN_ne).mp hdiv
        have hdvd : N ∣ m.natAbs := ⟨q.natAbs, by rw [hmulZ, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
        exact not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hdvd) hm
      rw [geom_sum_eq hζ_ne]
      have hpow : ζ ^ N = 1 := by
        dsimp only [ζ]; rw [← Complex.exp_natCast_mul]
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
        have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hN_ne]
        rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hpow, sub_self, zero_div]
  have hevalC : ((∑ k : Fin N, ∏ j : Fin a, (1 - Real.cos (2 * Real.pi * (vS j : ℝ) * gridT k)) : ℝ) : ℂ) =
      (N : ℂ) * ∑ h ∈ ternaryRels vS, ((-1 / 2 : ℂ) ^ l1Weight h) := by
    rw [Complex.ofReal_sum]; simp_rw [hprod_exp]; rw [Finset.sum_comm]
    have hinner : ∀ h ∈ ternaryBox a,
        (∑ k : Fin N, ((-1 / 2 : ℂ) ^ l1Weight h) *
          Complex.exp (((∑ j : Fin a, h j * (vS j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))) =
        if ∑ j : Fin a, h j * (vS j : ℤ) = 0 then (N : ℂ) * ((-1 / 2 : ℂ) ^ l1Weight h) else 0 := by
      intro h hh
      rw [← Finset.mul_sum]
      have hm_lt : (∑ j : Fin a, h j * (vS j : ℤ)).natAbs < N := by
        have htri : ∀ (s : Finset (Fin a)) (f : Fin a → ℤ), (∑ j ∈ s, f j).natAbs ≤ ∑ j ∈ s, (f j).natAbs := by
          intro s f; induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
        have hle : (∑ j : Fin a, h j * (vS j : ℤ)).natAbs ≤ ∑ j : Fin a, vS j := by
          calc _ ≤ ∑ j : Fin a, (h j * (vS j : ℤ)).natAbs := htri _ _
            _ = ∑ j : Fin a, (h j).natAbs * vS j := Finset.sum_congr rfl fun j _ => by rw [Int.natAbs_mul, Int.natAbs_natCast]
            _ ≤ ∑ j : Fin a, vS j := Finset.sum_le_sum fun j _ => by rcases (mem_ternaryBox.mp hh) j with hi | hi | hi <;> simp [hi]
        omega
      rw [hsum_exp _ hm_lt]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]; rfl
  have hevalR : ∑ k : Fin N, ∏ j : Fin a, (1 - Real.cos (2 * Real.pi * (vS j : ℝ) * gridT k)) =
      (N : ℝ) * ∑ h ∈ ternaryRels vS, ((-1 / 2 : ℝ) ^ l1Weight h) := by
    have hre := congrArg Complex.re hevalC
    simp only [Complex.ofReal_re] at hre
    have hrhs : (N : ℂ) * ∑ h ∈ ternaryRels vS, ((-1 / 2 : ℂ) ^ l1Weight h) =
        (((N : ℝ) * ∑ h ∈ ternaryRels vS, ((-1 / 2 : ℝ) ^ l1Weight h) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hrhs, Complex.ofReal_re] at hre; exact hre
  have hsum_nn : 0 ≤ ∑ h ∈ ternaryRels vS, ((-1 / 2 : ℝ) ^ l1Weight h) := by
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [hevalR] at hgrid_nn; nlinarith
  have h0_mem : (0 : Fin a → ℤ) ∈ ternaryRels vS :=
    mem_ternaryRels.mpr ⟨fun _ => Or.inr (Or.inl rfl), by simp⟩
  rw [← Finset.add_sum_erase _ _ h0_mem, l1Weight_zero, pow_zero] at hsum_nn
  let Tnz := (ternaryRels vS).erase 0
  have hpart : ∑ h ∈ Tnz, ((-1 / 2 : ℝ) ^ l1Weight h) =
      (∑ h ∈ Tnz.filter (fun h => Even (l1Weight h)), ((-1 / 2 : ℝ) ^ l1Weight h)) +
      (∑ h ∈ Tnz.filter (fun h => ¬ Even (l1Weight h)), ((-1 / 2 : ℝ) ^ l1Weight h)) :=
    (Finset.sum_filter_add_sum_filter_not Tnz (fun h => Even (l1Weight h)) _).symm
  rw [hpart] at hsum_nn
  have hev_set : Tnz.filter (fun h => Even (l1Weight h)) = (ternaryRels vS).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)) := by
    ext h; simp [Tnz, and_left_comm, and_comm]
  have hodd_set : Tnz.filter (fun h => ¬ Even (l1Weight h)) = (ternaryRels vS).filter (fun h => Odd (l1Weight h)) := by
    ext h; simp only [Tnz, Finset.mem_filter, Finset.mem_erase, Nat.not_even_iff_odd]
    exact ⟨fun ⟨⟨_, hm⟩, ho⟩ => ⟨hm, ho⟩, fun ⟨hm, ho⟩ => ⟨⟨by rintro rfl; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho, hm⟩, ho⟩⟩
  rw [hev_set, hodd_set] at hsum_nn
  have hev_eq : ∑ h ∈ (ternaryRels vS).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)), ((-1 / 2 : ℝ) ^ l1Weight h) =
      ∑ h ∈ (ternaryRels vS).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)), (1 : ℝ) / (2 : ℝ) ^ l1Weight h :=
    Finset.sum_congr rfl fun h hh => by
      have hev := (Finset.mem_filter.mp hh).2.2
      rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (2 : ℝ)⁻¹ by ring, mul_pow, hev.neg_one_pow, one_mul, inv_pow, one_div]
  have hodd_eq : ∑ h ∈ (ternaryRels vS).filter (fun h => Odd (l1Weight h)), ((-1 / 2 : ℝ) ^ l1Weight h) =
      -(∑ h ∈ (ternaryRels vS).filter (fun h => Odd (l1Weight h)), (1 : ℝ) / (2 : ℝ) ^ l1Weight h) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun h hh => by
      have hod := (Finset.mem_filter.mp hh).2
      rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (2 : ℝ)⁻¹ by ring, mul_pow, hod.neg_one_pow, inv_pow, one_div]; ring
  rw [hev_eq, hodd_eq] at hsum_nn; linarith

/-! ## §5B. Specification of `verifyPivotInvInt64` -/

/-- Exact specification of `verifyPivotInvInt64`:
extracts parameter bounds, exact `Int64` range bounds (`|inv| ≤ 10^6`, `0 < dAbs ≤ 10^6`),
bijective partition `pivCols ⊔ nonPiv = Fin a`, and exact integer matrix-inverse identity
`inv * H_piv = dAbs * I_r` (and hence `H_piv * inv = dAbs * I_r` over `ℚ`)! -/
theorem verifyPivotInvInt64_spec {rows : Array BitRow} {pivCols nonPiv : Array Nat}
    {inv : Array Int64} {dAbs : Int64} {r a : ℕ}
    (hrows : ∀ k < r, ValidBitRow a rows[k]!)
    (hchk : verifyPivotInvInt64 rows pivCols nonPiv inv dAbs r a = true) :
    1 ≤ r ∧ r ≤ 7 ∧ r ≤ a ∧ a ≤ 20 ∧
    pivCols.size = r ∧ nonPiv.size = a - r ∧ inv.size = r * r ∧
    0 < dAbs.toInt ∧ dAbs.toInt ≤ 1000000 ∧
    (∀ idx < r * r, -1000000 ≤ (inv[idx]!).toInt ∧ (inv[idx]!).toInt ≤ 1000000) ∧
    (∀ j < r, pivCols[j]! < a) ∧
    (∀ j < a - r, nonPiv[j]! < a) ∧
    (pivCols.toList ++ nonPiv.toList).Nodup ∧
    (∀ c < a, (∃ j < r, pivCols[j]! = c) ∨ (∃ j < a - r, nonPiv[j]! = c)) ∧
    (∀ i < r, ∀ j < r,
      (∑ k : Fin r, (inv[i * r + k.1]!).toInt * rows[k.1]!.vec pivCols[j]!) =
        if i = j then dAbs.toInt else 0) := by
  unfold verifyPivotInvInt64 at hchk
  have h1 : ¬(r == 0 || r > 7 || a > 20 || r > a) = true := by
    intro h; simp [h] at hchk
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h1
  have hr1 : 1 ≤ r := by omega
  have hr7 : r ≤ 7 := by omega
  have ha20 : a ≤ 20 := by omega
  have hra : r ≤ a := by omega
  have hb1 : (r == 0 || r > 7 || a > 20 || r > a) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hchk
  have h2 : ¬(pivCols.size != r || nonPiv.size != a - r || inv.size != r * r) = true := by
    intro h; simp [h] at hchk
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at h2
  obtain ⟨⟨hpiv_sz, hnon_sz⟩, hinv_sz⟩ := h2
  have hb2 : (pivCols.size != r || nonPiv.size != a - r || inv.size != r * r) = false := by
    simp [hpiv_sz, hnon_sz, hinv_sz]
  simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hchk
  have h3 : ¬(dAbs <= 0 || dAbs > PIV_INV_LIM) = true := by
    intro h; simp [h] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h3
  have hd_pos : 0 < dAbs.toInt := by
    have : ¬(dAbs ≤ 0) := h3.1; rw [Int64.le_iff_toInt_le] at this
    change ¬(dAbs.toInt ≤ 0) at this; omega
  have hd_le : dAbs.toInt ≤ 1000000 := by
    have : ¬(PIV_INV_LIM < dAbs) := h3.2; rw [Int64.lt_iff_toInt_lt] at this
    have hlim : PIV_INV_LIM.toInt = 1000000 := by decide
    omega
  have hb3 : (dAbs <= 0 || dAbs > PIV_INV_LIM) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact h3
  simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hchk
  dsimp only [Id.run, pure, bind] at hchk
  -- Decompose the 4 `for` loops cleanly using `forIn_list_early_inv_dispatch`, `forIn_range_early_dispatch`, `forIn_range2_early_dispatch`!
  -- Loop 1 (`pivCols` seen-check)
  let stepSeen (c : ℕ) (seen : Array Bool) : ForInStep (Option Bool × Array Bool) :=
    if (decide (c ≥ a) || seen[c]!) = true then ForInStep.done (some false, seen)
    else ForInStep.yield (none, seen.set! c true)
  let InvSeen (base : List ℕ) (pref : List ℕ) (seen : Array Bool) : Prop :=
    seen.size = a ∧ (base ++ pref).Nodup ∧ (∀ x ∈ base ++ pref, x < a) ∧
    (∀ c < a, seen[c]! = decide (c ∈ base ++ pref))
  have hstepSeen : ∀ base pref c seen, InvSeen base pref seen →
      (∃ seen', stepSeen c seen = ForInStep.yield (none, seen') ∧ InvSeen base (pref ++ [c]) seen') ∨
      (∃ seen', stepSeen c seen = ForInStep.done (some false, seen')) := by
    intro base pref c seen ⟨hsz, hnd, hlt, hseen⟩
    dsimp only [stepSeen]
    by_cases hbad : (decide (c ≥ a) || seen[c]!) = true
    · exact Or.inr ⟨seen, by simp [hbad]⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
      have hca : c < a := by omega
      have hsc_f : seen[c]! = false := Bool.eq_false_iff.mpr hbad.2
      have hnotmem : c ∉ base ++ pref := by rw [hseen c hca] at hsc_f; simpa using hsc_f
      refine Or.inl ⟨seen.set! c true, by simp [show ¬(c ≥ a) by omega, hsc_f], ?_⟩
      refine ⟨by simp [hsz], ?_, ?_, ?_⟩
      · rw [← List.append_assoc, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton c, fun x hx y hy => by
          rw [List.mem_singleton.mp hy]; intro hEq; subst hEq; exact hnotmem hx⟩
      · intro x hx; rw [← List.append_assoc, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · exact hlt x hx1
        · rw [List.mem_singleton.mp hx2]; exact hca
      · intro idx hidx
        simp only [Array.set!_eq_setIfInBounds]
        have hlt_s : idx < seen.size := by omega
        have hlt_s' : idx < (seen.setIfInBounds c true).size := by simp [hlt_s]
        rw [getElem!_pos _ idx hlt_s', Array.getElem_setIfInBounds (hj := hlt_s)]
        rw [← List.append_assoc]
        by_cases hci : c = idx
        · subst hci; simp
        · simp only [hci, ↓reduceIte, ← getElem!_pos seen idx hlt_s, hseen idx hidx, List.mem_append, List.mem_singleton,
            Ne.symm hci, or_false]
  have hL1 := forIn_list_early_inv_dispatch pivCols.toList (Array.replicate a false) stepSeen (InvSeen [])
    ⟨by simp, List.nodup_nil, fun _ h => by simp at h, fun c hc => by simp [getElem!_pos (Array.replicate a false) c (by simp; omega)]⟩
    (hstepSeen [])
  dsimp only at hL1
  rw [Array.forIn_toList] at hL1
  set res1 := forIn (m := Id) pivCols (none, Array.replicate a false) fun c st => stepSeen c st.2
  -- Extract `res1.1 = none` from `hchk`!
  have hres1_none : res1.1 = none ∧ InvSeen [] pivCols.toList res1.2 := by
    rcases hL1 with hok | hfail
    · exact hok
    · exfalso; rw [hfail] at hchk; cases hchk
  obtain ⟨hres1_eq, hInv1⟩ := hres1_none
  rw [hres1_eq] at hchk; dsimp only at hchk
  have hL2 := forIn_list_early_inv_dispatch nonPiv.toList res1.2 stepSeen (InvSeen pivCols.toList)
    (by simpa [InvSeen] using hInv1) (hstepSeen pivCols.toList)
  dsimp only at hL2
  rw [Array.forIn_toList] at hL2
  set res2 := forIn (m := Id) nonPiv (none, res1.2) fun c st => stepSeen c st.2
  have hres2_none : res2.1 = none ∧ InvSeen pivCols.toList nonPiv.toList res2.2 := by
    rcases hL2 with hok | hfail
    · exact hok
    · exfalso; rw [hfail] at hchk; cases hchk
  obtain ⟨hres2_eq, _, hnd_all, hlt_all, _⟩ := hres2_none
  rw [hres2_eq] at hchk; dsimp only at hchk
  -- Loop 3 (`inv` bounds)
  let step3 (idx : ℕ) : ForInStep (Option Bool × Unit) :=
    let v := inv[idx]!
    if (decide (v < -PIV_INV_LIM) || decide (v > PIV_INV_LIM)) = true then ForInStep.done (some false, ())
    else ForInStep.yield (none, ())
  have hL3 := forIn_range_early_dispatch 0 (r * r) step3
    (fun idx => -1000000 ≤ (inv[idx]!).toInt ∧ (inv[idx]!).toInt ≤ 1000000)
    (fun idx _ _ => by
      dsimp only [step3]
      by_cases hbad : (decide (inv[idx]! < -PIV_INV_LIM) || decide (inv[idx]! > PIV_INV_LIM)) = true
      · exact Or.inr (by simp [hbad])
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
        have hlo : -1000000 ≤ (inv[idx]!).toInt := by
          have h' := hbad.1; rw [Int64.lt_iff_toInt_lt] at h'
          have hlim : (-PIV_INV_LIM).toInt = -1000000 := by decide
          omega
        have hhi : (inv[idx]!).toInt ≤ 1000000 := by
          have h' : ¬(PIV_INV_LIM < inv[idx]!) := hbad.2; rw [Int64.lt_iff_toInt_lt] at h'
          have hlim : PIV_INV_LIM.toInt = 1000000 := by decide
          omega
        exact Or.inl ⟨by simp [show ¬(inv[idx]! < -PIV_INV_LIM) from hbad.1, show ¬(inv[idx]! > PIV_INV_LIM) from hbad.2], hlo, hhi⟩)
  dsimp only at hL3
  set res3 := (forIn (m := Id) [0 : r * r] (none, ()) fun idx _ => step3 idx).1
  have hres3_none : res3 = none ∧ ∀ idx < r * r, -1000000 ≤ (inv[idx]!).toInt ∧ (inv[idx]!).toInt ≤ 1000000 := by
    rcases hL3 with ⟨hn, hall⟩ | hfail
    · exact ⟨hn, fun idx hidx => hall idx (Nat.zero_le _) hidx⟩
    · exfalso; rw [hfail] at hchk; cases hchk
  obtain ⟨hres3_eq, hinv_bd⟩ := hres3_none
  rw [hres3_eq] at hchk; dsimp only at hchk
  have hpiv_lt : ∀ j < r, pivCols[j]! < a := fun j hj => by
    have hmem : pivCols[j]! ∈ pivCols.toList ++ nonPiv.toList := by
      rw [List.mem_append]; left; rw [getElem!_pos pivCols j (by omega)]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
    exact hlt_all _ hmem
  -- Helper: inner dot product `s` in `Int64` equals exact `ℤ` sum (zero overflow since `|inv| ≤ 10^6`, `|entry| ≤ 1`, `r ≤ 7`)!
  have hdot_eq : ∀ i < r, ∀ j < r,
      (Id.run do
        let mut s : Int64 := 0
        for k in [0 : r] do
          s := s + inv[i * r + k]! * rows[k]!.entry pivCols[j]!
        return s).toInt = ∑ k : Fin r, (inv[i * r + k.1]!).toInt * rows[k.1]!.vec pivCols[j]! := by
    intro i hi j hj
    let stepK (s : Int64) (k : ℕ) : Int64 := s + inv[i * r + k]! * rows[k]!.entry pivCols[j]!
    have hfold : ∀ m ≤ r,
        ((List.range m).foldl stepK (0 : Int64)).toInt =
          ∑ k ∈ Finset.range m, (inv[i * r + k]!).toInt * rows[k]!.vec pivCols[j]! := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hpre := ihm (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        dsimp only [stepK]
        have him_lt : i * r + m < r * r := by nlinarith
        have hbd_m := hinv_bd (i * r + m) him_lt
        have hent_m : (rows[m]!.entry pivCols[j]!).toInt = rows[m]!.vec pivCols[j]! :=
          FastGenumCore.BitRow.entry_toInt rows[m]! (by have := hpiv_lt j hj; omega)
        have htern_m := (hrows m (by omega)).vec_ternary pivCols[j]!
        have hprod_toInt : (inv[i * r + m]! * rows[m]!.entry pivCols[j]!).toInt =
            (inv[i * r + m]!).toInt * rows[m]!.vec pivCols[j]! := by
          rw [int64_toInt_mul (by rw [hent_m]; rcases htern_m with h | h | h <;> rw [h] <;> omega)
            (by rw [hent_m]; rcases htern_m with h | h | h <;> rw [h] <;> omega), hent_m]
        have hpre_bd : -((m : ℤ) * 1000000) ≤ ((List.range m).foldl stepK 0).toInt ∧
            ((List.range m).foldl stepK 0).toInt ≤ (m : ℤ) * 1000000 := by
          rw [hpre]
          have h1 : ∀ k ∈ Finset.range m, -1000000 ≤ (inv[i * r + k]!).toInt * rows[k]!.vec pivCols[j]! ∧
              (inv[i * r + k]!).toInt * rows[k]!.vec pivCols[j]! ≤ 1000000 := by
            intro k hk; have hkm := Finset.mem_range.mp hk
            have hb := hinv_bd (i * r + k) (by nlinarith)
            rcases (hrows k (by omega)).vec_ternary pivCols[j]! with h | h | h <;> rw [h] <;> omega
          constructor
          · calc -((m : ℤ) * 1000000) = ∑ _k ∈ Finset.range m, (-1000000 : ℤ) := by simp
              _ ≤ _ := Finset.sum_le_sum fun k hk => (h1 k hk).1
          · calc _ ≤ ∑ _k ∈ Finset.range m, (1000000 : ℤ) := Finset.sum_le_sum fun k hk => (h1 k hk).2
              _ = (m : ℤ) * 1000000 := by simp
        have hprod_bd : -1000000 ≤ (inv[i * r + m]! * rows[m]!.entry pivCols[j]!).toInt ∧
            (inv[i * r + m]! * rows[m]!.entry pivCols[j]!).toInt ≤ 1000000 := by
          rw [hprod_toInt]; rcases htern_m with h | h | h <;> rw [h] <;> omega
        have hm_le7 : (m : ℤ) ≤ 7 := by omega
        rw [int64_toInt_add (by nlinarith) (by nlinarith), hpre, hprod_toInt]
    have hdo_eq : (Id.run do
        let mut s : Int64 := 0
        for k in [0 : r] do
          s := s + inv[i * r + k]! * rows[k]!.entry pivCols[j]!
        return s) = (List.range r).foldl stepK 0 := by
      have h1 : (Id.run (forIn [0 : r] (0 : Int64) fun k s => pure (ForInStep.yield (stepK s k)))) =
          (List.range r).foldl stepK 0 := by rw [forIn_range_foldl]; simp
      rw [← h1]; rfl
    rw [hdo_eq, hfold r le_rfl, ← Fin.sum_univ_eq_sum_range]
  -- Loop 4 (`inv * H_piv = dAbs * I_r`)
  let step4 (i j : ℕ) : ForInStep (Option Bool × Unit) :=
    let s : Int64 := forIn (m := Id) [0 : r] (0 : Int64) fun k s =>
      ForInStep.yield (s + inv[i * r + k]! * rows[k]!.entry pivCols[j]!)
    let target : Int64 := if i == j then dAbs else 0
    if (s != target) = true then ForInStep.done (some false, ())
    else ForInStep.yield (none, ())
  have hL4 := forIn_range2_early_dispatch r r step4
    (fun i j => (∑ k : Fin r, (inv[i * r + k.1]!).toInt * rows[k.1]!.vec pivCols[j]!) = if i = j then dAbs.toInt else 0)
    (fun i hi j hj => by
      dsimp only [step4]
      set s : Int64 := forIn (m := Id) [0 : r] (0 : Int64) fun k s =>
        ForInStep.yield (s + inv[i * r + k]! * rows[k]!.entry pivCols[j]!)
      set target : Int64 := if i == j then dAbs else 0
      by_cases hne : (s != target) = true
      · exact Or.inr (by simp [hne])
      · have heq : s = target := by simpa [bne_iff_ne] using hne
        refine Or.inl ⟨by simp [hne], ?_⟩
        have hs_eq : s.toInt = ∑ k : Fin r, (inv[i * r + k.1]!).toInt * rows[k.1]!.vec pivCols[j]! := hdot_eq i hi j hj
        rw [← hs_eq, heq]; dsimp only [target]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij])
  dsimp only at hL4
  have hmat_id : ∀ i < r, ∀ j < r,
      (∑ k : Fin r, (inv[i * r + k.1]!).toInt * rows[k.1]!.vec pivCols[j]!) = if i = j then dAbs.toInt else 0 := by
    rcases hL4 with ⟨_, hall⟩ | hfail
    · exact hall
    · exfalso
      dsimp only [step4] at hfail
      rw [hfail] at hchk
      cases hchk
  -- Surjectivity of `pivCols ++ nonPiv` onto `[0, a)` by cardinality pigeonhole!
  have hnon_lt : ∀ j < a - r, nonPiv[j]! < a := fun j hj => by
    have hmem : nonPiv[j]! ∈ pivCols.toList ++ nonPiv.toList := by
      rw [List.mem_append]; right; rw [getElem!_pos nonPiv j (by omega)]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
    exact hlt_all _ hmem
  have hsurj : ∀ c < a, (∃ j < r, pivCols[j]! = c) ∨ (∃ j < a - r, nonPiv[j]! = c) := by
    let S : Finset ℕ := (pivCols.toList ++ nonPiv.toList).toFinset
    have hS_sub : S ⊆ Finset.range a := fun x hx =>
      Finset.mem_range.mpr (hlt_all x (List.mem_toFinset.mp hx))
    have hS_card : S.card = a := by
      rw [List.toFinset_card_of_nodup hnd_all, List.length_append, Array.length_toList, Array.length_toList,
        hpiv_sz, hnon_sz]; omega
    have hS_eq : S = Finset.range a := Finset.eq_of_subset_of_card_le hS_sub (by simp [hS_card])
    intro c hc
    have hmemS : c ∈ S := by rw [hS_eq]; exact Finset.mem_range.mpr hc
    have hmem : c ∈ pivCols.toList ++ nonPiv.toList := List.mem_toFinset.mp hmemS
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h1
      have hj' : j < r := by rw [Array.length_toList] at hj; omega
      exact Or.inl ⟨j, hj', by rw [getElem!_pos pivCols j (by omega), ← Array.getElem_toList]; exact heq⟩
    · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h2
      have hj' : j < a - r := by rw [Array.length_toList] at hj; omega
      exact Or.inr ⟨j, hj', by rw [getElem!_pos nonPiv j (by omega), ← Array.getElem_toList]; exact heq⟩
  exact ⟨hr1, hr7, hra, ha20, hpiv_sz, hnon_sz, hinv_sz, hd_pos, hd_le, hinv_bd, hpiv_lt, hnon_lt, hnd_all, hsurj, hmat_id⟩

/-! ## §5C. Complete Soundness of `checkTernarySpanFast` (`enum1`/`enum2`/`enum3`/`enumGen`) -/

/-- Canonical nonzero ternary vectors in `{-1, 0, 1}^r`: first nonzero coordinate is `+1`. -/
def canonTernBox (r : ℕ) : Finset (Fin r → ℤ) :=
  (ternaryBox r).filter fun ξ => ∃ i0 : Fin r, (∀ j : Fin r, j < i0 → ξ j = 0) ∧ ξ i0 = 1

/-- Canonical extensions of partial assignment `(xiP, xiN)` on `[0, pos)` inside `canonTernBox r`. -/
def canonExt (r pos : ℕ) (xiP xiN : UInt32) : Finset (Fin r → ℤ) :=
  (canonTernBox r).filter fun ξ =>
    ∀ i : Fin r, i.1 < pos →
      bitAt32 xiP i.1 = decide (ξ i = 1) ∧ bitAt32 xiN i.1 = decide (ξ i = -1)

lemma canonExt_zero (r : ℕ) : canonExt r 0 0 0 = canonTernBox r := by
  ext ξ; simp [canonExt]

lemma canonExt_end_false {r : ℕ} {xiP xiN : UInt32}
    (h0 : ∀ i : Fin r, bitAt32 xiP i.1 = false ∧ bitAt32 xiN i.1 = false) :
    canonExt r r xiP xiN = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ξ hξ
  obtain ⟨hcan, hpre⟩ := Finset.mem_filter.mp hξ
  obtain ⟨_, i0, _, hi0⟩ := Finset.mem_filter.mp hcan
  have hp := (hpre i0 i0.2).1
  rw [(h0 i0).1, hi0] at hp; simp at hp

lemma canonExt_end_true {r : ℕ} (_hr7 : r ≤ 7) {xiP xiN : UInt32}
    (hdisj : (xiP &&& xiN) = 0)
    (hfnz : ∃ i0 : Fin r, (∀ j : Fin r, j < i0 → bitAt32 xiP j.1 = false ∧ bitAt32 xiN j.1 = false) ∧
      bitAt32 xiP i0.1 = true) :
    canonExt r r xiP xiN = {fun i : Fin r => if bitAt32 xiP i.1 then 1 else if bitAt32 xiN i.1 then -1 else 0} := by
  let ξ0 : Fin r → ℤ := fun i => if bitAt32 xiP i.1 then 1 else if bitAt32 xiN i.1 then -1 else 0
  have hnot_both : ∀ i : Fin r, ¬(bitAt32 xiP i.1 = true ∧ bitAt32 xiN i.1 = true) := by
    intro i ⟨hp, hn⟩
    have := congrArg (fun z => bitAt32 z i.1) hdisj
    rw [bitAt32_and, bitAt32_zero, hp, hn] at this; simp at this
  ext ξ; simp only [canonExt, canonTernBox, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hbox, _⟩, hpre⟩
    funext i
    have ⟨hp, hn⟩ := hpre i i.2
    rcases (mem_ternaryBox.mp hbox) i with h | h | h
    · have hpf : bitAt32 xiP i.1 = false := by rw [hp, h]; decide
      have hnt : bitAt32 xiN i.1 = true := by rw [hn, h]; decide
      simp [h, hpf, hnt]
    · have hpf : bitAt32 xiP i.1 = false := by rw [hp, h]; decide
      have hnf : bitAt32 xiN i.1 = false := by rw [hn, h]; decide
      simp [h, hpf, hnf]
    · have hpt : bitAt32 xiP i.1 = true := by rw [hp, h]; decide
      simp [h, hpt]
  · rintro rfl
    refine ⟨⟨mem_ternaryBox.mpr fun i => by split_ifs <;> simp, ?_⟩, ?_⟩
    · obtain ⟨i0, hlt, hi0⟩ := hfnz
      refine ⟨i0, fun j hj => by dsimp only [ξ0]; rw [(hlt j hj).1, (hlt j hj).2]; rfl, ?_⟩
      dsimp only [ξ0]; simp [hi0]
    · intro i _
      cases hp : bitAt32 xiP i.1
      · cases hn : bitAt32 xiN i.1
        · simp [hp, hn]
        · simp [hp, hn]
      · have hnf : bitAt32 xiN i.1 = false :=
          Bool.eq_false_iff.mpr fun hn => hnot_both i ⟨hp, hn⟩
        simp [hp, hnf]

lemma canonExt_step {r pos : ℕ} (hr7 : r ≤ 7) (hpos : pos < r) {firstNz : Bool} {xiP xiN : UInt32}
    (hhi : ∀ c ≥ pos, bitAt32 xiP c = false ∧ bitAt32 xiN c = false)
    (hfnz_iff : firstNz = false → ∀ i : Fin r, i.1 < pos → bitAt32 xiP i.1 = false ∧ bitAt32 xiN i.1 = false) :
    let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
    let E0 := canonExt r (pos + 1) xiP xiN
    let E1 := canonExt r (pos + 1) (xiP ||| bit) xiN
    let Em := canonExt r (pos + 1) xiP (xiN ||| bit)
    Disjoint E0 E1 ∧ Disjoint (E0 ∪ E1) Em ∧
    (firstNz = false → Em = ∅) ∧
    canonExt r pos xiP xiN = if firstNz = true then (E0 ∪ E1) ∪ Em else E0 ∪ E1 := by
  intro bit E0 E1 Em
  have hbit : ∀ c, bitAt32 bit c = decide (c = pos) := fun c => bitAt32_one_shl (by omega)
  have h0_val : ∀ ξ ∈ E0, ξ ⟨pos, hpos⟩ = 0 := by
    intro ξ hξ; obtain ⟨hcan, hpre⟩ := Finset.mem_filter.mp hξ
    have ⟨hp, hn⟩ := hpre ⟨pos, hpos⟩ (Nat.lt_succ_self pos)
    rw [(hhi pos le_rfl).1] at hp; rw [(hhi pos le_rfl).2] at hn
    rcases (mem_ternaryBox.mp (Finset.mem_filter.mp hcan).1) ⟨pos, hpos⟩ with h | h | h
    · rw [h] at hn; simp at hn
    · exact h
    · rw [h] at hp; simp at hp
  have h1_val : ∀ ξ ∈ E1, ξ ⟨pos, hpos⟩ = 1 := by
    intro ξ hξ; obtain ⟨_, hpre⟩ := Finset.mem_filter.mp hξ
    have hp := (hpre ⟨pos, hpos⟩ (Nat.lt_succ_self pos)).1
    rw [bitAt32_or, hbit pos] at hp; simp at hp; exact hp
  have hm_val : ∀ ξ ∈ Em, ξ ⟨pos, hpos⟩ = -1 := by
    intro ξ hξ; obtain ⟨_, hpre⟩ := Finset.mem_filter.mp hξ
    have hn := (hpre ⟨pos, hpos⟩ (Nat.lt_succ_self pos)).2
    rw [bitAt32_or, hbit pos] at hn; simp at hn; exact hn
  have hd01 : Disjoint E0 E1 := Finset.disjoint_left.mpr fun ξ h0 h1 => by
    have := h0_val ξ h0; have := h1_val ξ h1; omega
  have hd01m : Disjoint (E0 ∪ E1) Em := Finset.disjoint_left.mpr fun ξ h01 hm => by
    have := hm_val ξ hm
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := h0_val ξ h0; omega
    · have := h1_val ξ h1; omega
  have hem_emp : firstNz = false → Em = ∅ := by
    intro hf; rw [Finset.eq_empty_iff_forall_notMem]; intro ξ hξ
    have hpre := (Finset.mem_filter.mp hξ).2
    have hcan := (Finset.mem_filter.mp hξ).1
    obtain ⟨_, i0, hlt0, hi0⟩ := Finset.mem_filter.mp hcan
    have hm1 := hm_val ξ hξ
    have hlt_zero : ∀ j : Fin r, j.1 < pos → ξ j = 0 := by
      intro j hj
      have ⟨hp, hn⟩ := hpre j (by omega)
      rw [(hfnz_iff hf j hj).1] at hp; rw [bitAt32_or, (hfnz_iff hf j hj).2, hbit j.1] at hn
      simp [show j.1 ≠ pos by omega] at hp hn
      rcases (mem_ternaryBox.mp (Finset.mem_filter.mp hcan).1) j with h | h | h
      · exact (hn h).elim
      · exact h
      · exact (hp h).elim
    by_cases hlt' : i0.1 < pos
    · have := hlt_zero i0 hlt'; omega
    · by_cases heq : i0.1 = pos
      · have hfin : i0 = ⟨pos, hpos⟩ := Fin.ext heq; rw [hfin] at hi0; omega
      · have := hlt0 ⟨pos, hpos⟩ (Fin.mk_lt_mk.mpr (by omega)); omega
  refine ⟨hd01, hd01m, hem_emp, ?_⟩
  have hfull : canonExt r pos xiP xiN = (E0 ∪ E1) ∪ Em := by
    ext ξ; simp only [Finset.mem_union, E0, E1, Em, canonExt, Finset.mem_filter]
    constructor
    · rintro ⟨hcan, hpre⟩
      rcases (mem_ternaryBox.mp (Finset.mem_filter.mp hcan).1) ⟨pos, hpos⟩ with h | h | h
      · right; refine ⟨hcan, fun i hi => ?_⟩
        by_cases hip : i.1 < pos
        · rw [bitAt32_or, hbit i.1]; simp only [show i.1 ≠ pos by omega, decide_false, Bool.or_false]; exact hpre i hip
        · have heq : i = ⟨pos, hpos⟩ := Fin.ext (show i.1 = pos by omega)
          subst heq
          rw [(hhi pos le_rfl).1, bitAt32_or, hbit pos, h]; simp
      · left; left; refine ⟨hcan, fun i hi => ?_⟩
        by_cases hip : i.1 < pos
        · exact hpre i hip
        · have heq : i = ⟨pos, hpos⟩ := Fin.ext (show i.1 = pos by omega)
          subst heq
          rw [(hhi pos le_rfl).1, (hhi pos le_rfl).2, h]; simp
      · left; right; refine ⟨hcan, fun i hi => ?_⟩
        by_cases hip : i.1 < pos
        · rw [bitAt32_or, hbit i.1]; simp only [show i.1 ≠ pos by omega, decide_false, Bool.or_false]; exact hpre i hip
        · have heq : i = ⟨pos, hpos⟩ := Fin.ext (show i.1 = pos by omega)
          subst heq
          rw [bitAt32_or, hbit pos, (hhi pos le_rfl).2, h]; simp
    · intro hmem
      rcases hmem with (⟨hcan, hpre⟩ | ⟨hcan, hpre⟩) | ⟨hcan, hpre⟩
      · exact ⟨hcan, fun i hi => hpre i (by omega)⟩
      · refine ⟨hcan, fun i hi => ?_⟩
        have ⟨hp, hn⟩ := hpre i (by omega)
        rw [bitAt32_or, hbit i.1] at hp; simp only [show i.1 ≠ pos by omega, decide_false, Bool.or_false] at hp
        exact ⟨hp, hn⟩
      · refine ⟨hcan, fun i hi => ?_⟩
        have ⟨hp, hn⟩ := hpre i (by omega)
        rw [bitAt32_or, hbit i.1] at hn; simp only [show i.1 ≠ pos by omega, decide_false, Bool.or_false] at hn
        exact ⟨hp, hn⟩
  rw [hfull]
  cases firstNz
  · simp [hem_emp rfl]
  · simp

lemma canonExt_card_le {r pos : ℕ} (_hr7 : r ≤ 7) (hpos : pos ≤ r) (xiP xiN : UInt32) :
    (canonExt r pos xiP xiN).card ≤ 3 ^ (r - pos) := by
  -- Map `ξ ↦ fun i : Fin (r - pos) => ξ ⟨pos + i.1, _⟩` is injective on `canonExt r pos xiP xiN`!
  let tail (ξ : Fin r → ℤ) : Fin (r - pos) → ℤ := fun i => ξ ⟨pos + i.1, by omega⟩
  have hsub : (canonExt r pos xiP xiN).image tail ⊆ ternaryBox (r - pos) := by
    intro y hy; obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hy
    exact mem_ternaryBox.mpr fun i => (mem_ternaryBox.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hξ).1).1) ⟨pos + i.1, by omega⟩
  have hinj : Set.InjOn tail (canonExt r pos xiP xiN) := by
    intro ξ1 h1 ξ2 h2 heq
    funext i
    by_cases hip : i.1 < pos
    · have ⟨hp1, hn1⟩ := (Finset.mem_filter.mp h1).2 i hip
      have ⟨hp2, hn2⟩ := (Finset.mem_filter.mp h2).2 i hip
      have hbox1 := (mem_ternaryBox.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1) i
      have hbox2 := (mem_ternaryBox.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1) i
      rcases hbox1 with ha | ha | ha <;> rcases hbox2 with hb | hb | hb <;>
        cases bitAt32 xiP i.1 <;> cases bitAt32 xiN i.1 <;> simp_all
    · have hi' := congrFun heq ⟨i.1 - pos, by omega⟩
      dsimp only [tail] at hi'
      have hidx : (⟨pos + (i.1 - pos), by omega⟩ : Fin r) = i := Fin.ext (show pos + (i.1 - pos) = i.1 by omega)
      rwa [hidx] at hi'
  calc (canonExt r pos xiP xiN).card
      = ((canonExt r pos xiP xiN).image tail).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (ternaryBox (r - pos)).card := Finset.card_le_card hsub
    _ = 3 ^ (r - pos) := by simp [ternaryBox, Fintype.card_piFinset]

/-- Shared specification predicate for a canonical ternary coordinate vector `ξ : Fin r → ℤ`. -/
def adjValZ {r : ℕ} (nNonPiv : ℕ) (adjH : Array Int64) (ξ : Fin r → ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin r, ξ i * (adjH[i.1 * nNonPiv + j]!).toInt

def isFullTernZ {r : ℕ} (nNonPiv : ℕ) (adjH : Array Int64) (dAbs : Int64) (ξ : Fin r → ℤ) : Prop :=
  ∀ j < nNonPiv,
    adjValZ nNonPiv adjH ξ j = 0 ∨ adjValZ nNonPiv adjH ξ j = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ j = -dAbs.toInt

def fullWtZ {r : ℕ} (nNonPiv : ℕ) (adjH : Array Int64) (ξ : Fin r → ℤ) : ℕ :=
  (∑ i : Fin r, (ξ i).natAbs) + ((Finset.range nNonPiv).filter fun j => adjValZ nNonPiv adjH ξ j ≠ 0).card

noncomputable def signedRieszZ {r : ℕ} (nNonPiv : ℕ) (adjH : Array Int64) (dAbs : Int64)
    (rieszTerm : ℕ → Int64) (ξ : Fin r → ℤ) : ℤ :=
  letI := Classical.propDecidable
  if isFullTernZ nNonPiv adjH dAbs ξ then
    if fullWtZ nNonPiv adjH ξ % 2 = 1 then (rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt
    else -((rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt)
  else 0

/-- Helper: bitmask encoding of `ξ : Fin r → ℤ` matches `xiP, xiN`. -/
private def xiMatches {r : ℕ} (xiP xiN : UInt32) (ξ : Fin r → ℤ) : Prop :=
  (xiP &&& xiN) = 0 ∧ (∀ c ≥ r, bitAt32 xiP c = false ∧ bitAt32 xiN c = false) ∧
  ∀ i : Fin r, bitAt32 xiP i.1 = decide (ξ i = 1) ∧ bitAt32 xiN i.1 = decide (ξ i = -1)

/-- Prefix-invariant for all 4 enumerators (`enum1`, `enum2`, `enum3`, `enumGen`). -/
private def EnumPreInv (r pos : ℕ) (firstNz : Bool) (wtXi : ℕ) (xiP xiN : UInt32) : Prop :=
  pos ≤ r ∧ (xiP &&& xiN) = 0 ∧
  (∀ c ≥ pos, bitAt32 xiP c = false ∧ bitAt32 xiN c = false) ∧
  wtXi = (Finset.univ.filter fun i : Fin r => i.1 < pos ∧ (bitAt32 xiP i.1 = true ∨ bitAt32 xiN i.1 = true)).card ∧
  (firstNz = false → ∀ i : Fin r, i.1 < pos → bitAt32 xiP i.1 = false ∧ bitAt32 xiN i.1 = false) ∧
  (firstNz = true → ∃ i0 : Fin r, i0.1 < pos ∧
    (∀ j : Fin r, j < i0 → bitAt32 xiP j.1 = false ∧ bitAt32 xiN j.1 = false) ∧
    bitAt32 xiP i0.1 = true)

private lemma enumPreInv_step_zero {r pos wtXi : ℕ} {firstNz : Bool} {xiP xiN : UInt32}
    (hpos : pos < r) (hinv : EnumPreInv r pos firstNz wtXi xiP xiN) :
    EnumPreInv r (pos + 1) firstNz wtXi xiP xiN := by
  obtain ⟨_, hdisj, hhi, hwt, hf, ht⟩ := hinv
  refine ⟨by omega, hdisj, fun c hc => hhi c (by omega), ?_, ?_, ?_⟩
  · rw [hwt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hor⟩; exact ⟨by omega, hor⟩
    · rintro ⟨hlt, hor⟩
      have hne : i.1 ≠ pos := fun h => by
        rw [h, (hhi pos le_rfl).1, (hhi pos le_rfl).2] at hor; simp at hor
      exact ⟨by omega, hor⟩
  · intro hff i hi
    by_cases hip : i.1 < pos
    · exact hf hff i hip
    · have he : i.1 = pos := by omega
      rw [he]; exact hhi pos le_rfl
  · intro htt; obtain ⟨i0, hi0, hlt, hp⟩ := ht htt; exact ⟨i0, by omega, hlt, hp⟩

private lemma enumPreInv_step_pos {r pos wtXi : ℕ} {firstNz : Bool} {xiP xiN : UInt32}
    (hr7 : r ≤ 7) (hpos : pos < r) (hinv : EnumPreInv r pos firstNz wtXi xiP xiN) :
    let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
    EnumPreInv r (pos + 1) true (wtXi + 1) (xiP ||| bit) xiN := by
  intro bit
  obtain ⟨_, hdisj, hhi, hwt, hf, ht⟩ := hinv
  have hbit : ∀ c, bitAt32 bit c = decide (c = pos) := fun c => bitAt32_one_shl (by omega)
  refine ⟨by omega, ?_, ?_, ?_, fun hc => by simp at hc, ?_⟩
  · rw [uint32_eq_zero_iff_bitAt32]; intro c _
    rw [bitAt32_and, bitAt32_or, hbit c]
    by_cases hcp : c = pos
    · subst c; rw [(hhi pos le_rfl).2]; simp
    · simp only [hcp, decide_false, Bool.or_false]
      have := congrArg (fun z => bitAt32 z c) hdisj
      rwa [bitAt32_and, bitAt32_zero] at this
  · intro c hc; rw [bitAt32_or, (hhi c (by omega)).1, hbit c]
    exact ⟨by simp [show c ≠ pos by omega], (hhi c (by omega)).2⟩
  · rw [hwt]
    have hins : (Finset.univ.filter fun i : Fin r => i.1 < pos + 1 ∧ (bitAt32 (xiP ||| bit) i.1 = true ∨ bitAt32 xiN i.1 = true)) =
        insert ⟨pos, hpos⟩ (Finset.univ.filter fun i : Fin r => i.1 < pos ∧ (bitAt32 xiP i.1 = true ∨ bitAt32 xiN i.1 = true)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, bitAt32_or, hbit,
        Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, (hp | heq) | hn⟩
        · by_cases hip : i.1 < pos
          · right; exact ⟨hip, Or.inl hp⟩
          · left; omega
        · left; exact heq
        · by_cases hip : i.1 < pos
          · right; exact ⟨hip, Or.inr hn⟩
          · have he : i.1 = pos := by omega
            rw [he, (hhi pos le_rfl).2] at hn; simp at hn
      · rintro (heq | ⟨hip, hor⟩)
        · exact ⟨by omega, Or.inl (Or.inr heq)⟩
        · rcases hor with hp | hn
          · exact ⟨by omega, Or.inl (Or.inl hp)⟩
          · exact ⟨by omega, Or.inr hn⟩
    rw [hins, Finset.card_insert_of_notMem (by simp)]
  · intro _
    cases firstNz
    · refine ⟨⟨pos, hpos⟩, Nat.lt_succ_self pos, ?_, by rw [bitAt32_or, hbit pos]; simp⟩
      intro j hj
      have hj_lt : j.1 < pos := hj
      rw [bitAt32_or, (hf rfl j hj_lt).1, (hf rfl j hj_lt).2, hbit j.1]
      exact ⟨by simp [show j.1 ≠ pos by omega], rfl⟩
    · obtain ⟨i0, hi0, hlt, hp⟩ := ht rfl
      refine ⟨i0, by omega, ?_, by rw [bitAt32_or, hp]; rfl⟩
      intro j hj
      have hj_lt : j.1 < pos := lt_trans hj hi0
      rw [bitAt32_or, (hlt j hj).1, (hlt j hj).2, hbit j.1]
      exact ⟨by simp [show j.1 ≠ pos by omega], rfl⟩

private lemma enumPreInv_step_neg {r pos wtXi : ℕ} {xiP xiN : UInt32}
    (hr7 : r ≤ 7) (hpos : pos < r) (hinv : EnumPreInv r pos true wtXi xiP xiN) :
    let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
    EnumPreInv r (pos + 1) true (wtXi + 1) xiP (xiN ||| bit) := by
  intro bit
  obtain ⟨_, hdisj, hhi, hwt, _, ht⟩ := hinv
  have hbit : ∀ c, bitAt32 bit c = decide (c = pos) := fun c => bitAt32_one_shl (by omega)
  refine ⟨by omega, ?_, ?_, ?_, fun hc => by simp at hc, ?_⟩
  · rw [uint32_eq_zero_iff_bitAt32]; intro c _
    rw [bitAt32_and, bitAt32_or, hbit c]
    by_cases hcp : c = pos
    · subst c; rw [(hhi pos le_rfl).1]; simp
    · simp only [hcp, decide_false, Bool.or_false]
      have := congrArg (fun z => bitAt32 z c) hdisj
      rwa [bitAt32_and, bitAt32_zero] at this
  · intro c hc; rw [bitAt32_or, (hhi c (by omega)).2, hbit c]
    exact ⟨(hhi c (by omega)).1, by simp [show c ≠ pos by omega]⟩
  · rw [hwt]
    have hins : (Finset.univ.filter fun i : Fin r => i.1 < pos + 1 ∧ (bitAt32 xiP i.1 = true ∨ bitAt32 (xiN ||| bit) i.1 = true)) =
        insert ⟨pos, hpos⟩ (Finset.univ.filter fun i : Fin r => i.1 < pos ∧ (bitAt32 xiP i.1 = true ∨ bitAt32 xiN i.1 = true)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, bitAt32_or, hbit,
        Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hp | (hn | heq)⟩
        · by_cases hip : i.1 < pos
          · right; exact ⟨hip, Or.inl hp⟩
          · have he : i.1 = pos := by omega
            rw [he, (hhi pos le_rfl).1] at hp; simp at hp
        · by_cases hip : i.1 < pos
          · right; exact ⟨hip, Or.inr hn⟩
          · left; omega
        · left; exact heq
      · rintro (heq | ⟨hip, hor⟩)
        · exact ⟨by omega, Or.inr (Or.inr heq)⟩
        · rcases hor with hp | hn
          · exact ⟨by omega, Or.inl hp⟩
          · exact ⟨by omega, Or.inr (Or.inl hn)⟩
    rw [hins, Finset.card_insert_of_notMem (by simp)]
  · intro _
    obtain ⟨i0, hi0, hlt, hp⟩ := ht rfl
    refine ⟨i0, by omega, ?_, hp⟩
    intro j hj
    have hj_lt : j.1 < pos := lt_trans hj hi0
    rw [bitAt32_or, (hlt j hj).1, (hlt j hj).2, hbit j.1]
    exact ⟨rfl, by simp [show j.1 ≠ pos by omega]⟩

/-- Prefix dot-sum `∑_{i < pos} ξ(i) * adjH[i * nNonPiv + j]` for a partial mask `(xiP, xiN)`. -/
private def maskAdjSum (r pos nNonPiv : ℕ) (adjH : Array Int64) (xiP xiN : UInt32) (j : ℕ) : ℤ :=
  ∑ i : Fin r, if i.1 < pos then
    (if bitAt32 xiP i.1 then (1 : ℤ) else if bitAt32 xiN i.1 then -1 else 0) * (adjH[i.1 * nNonPiv + j]!).toInt
  else 0

private lemma maskAdjSum_le {r pos nNonPiv : ℕ} {adjH : Array Int64} {xiP xiN : UInt32} {j : ℕ}
    (hpos : pos ≤ r) (hj : j < nNonPiv)
    (hadj_bd : ∀ idx < r * nNonPiv, -7000000 ≤ (adjH[idx]!).toInt ∧ (adjH[idx]!).toInt ≤ 7000000) :
    -((pos : ℤ) * 7000000) ≤ maskAdjSum r pos nNonPiv adjH xiP xiN j ∧
    maskAdjSum r pos nNonPiv adjH xiP xiN j ≤ (pos : ℤ) * 7000000 := by
  unfold maskAdjSum
  have hterm : ∀ i : Fin r,
      (if i.1 < pos then (-7000000 : ℤ) else 0) ≤
        (if i.1 < pos then (if bitAt32 xiP i.1 then (1 : ℤ) else if bitAt32 xiN i.1 then -1 else 0) * (adjH[i.1 * nNonPiv + j]!).toInt else 0) ∧
      (if i.1 < pos then (if bitAt32 xiP i.1 then (1 : ℤ) else if bitAt32 xiN i.1 then -1 else 0) * (adjH[i.1 * nNonPiv + j]!).toInt else 0) ≤
        (if i.1 < pos then (7000000 : ℤ) else 0) := by
    intro i
    split_ifs with hlt hp hn
    · have hb := hadj_bd (i.1 * nNonPiv + j) (by nlinarith [i.2])
      exact ⟨by omega, by omega⟩
    · have hb := hadj_bd (i.1 * nNonPiv + j) (by nlinarith [i.2])
      exact ⟨by omega, by omega⟩
    · simp
    · simp
  have hcard : (Finset.univ.filter fun i : Fin r => i.1 < pos).card = pos := by
    have := finset_filter_interval_card r 0 pos (Nat.zero_le _) hpos
    simpa using this
  constructor
  · calc -((pos : ℤ) * 7000000) = ∑ i : Fin r, if i.1 < pos then (-7000000 : ℤ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hterm i).1
  · calc _ ≤ ∑ i : Fin r, if i.1 < pos then (7000000 : ℤ) else 0 := Finset.sum_le_sum fun i _ => (hterm i).2
      _ = (pos : ℤ) * 7000000 := by rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]

private lemma maskAdjSum_step {r pos nNonPiv : ℕ} {adjH : Array Int64} {xiP xiN : UInt32} {j : ℕ}
    (hr7 : r ≤ 7) (hpos : pos < r)
    (hhi : ∀ c ≥ pos, bitAt32 xiP c = false ∧ bitAt32 xiN c = false) :
    let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
    maskAdjSum r (pos + 1) nNonPiv adjH xiP xiN j = maskAdjSum r pos nNonPiv adjH xiP xiN j ∧
    maskAdjSum r (pos + 1) nNonPiv adjH (xiP ||| bit) xiN j =
      maskAdjSum r pos nNonPiv adjH xiP xiN j + (adjH[pos * nNonPiv + j]!).toInt ∧
    maskAdjSum r (pos + 1) nNonPiv adjH xiP (xiN ||| bit) j =
      maskAdjSum r pos nNonPiv adjH xiP xiN j - (adjH[pos * nNonPiv + j]!).toInt := by
  intro bit
  have hbit : ∀ c, bitAt32 bit c = decide (c = pos) := fun c => bitAt32_one_shl (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold maskAdjSum; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hip : i.1 < pos
    · simp [hip, show i.1 < pos + 1 by omega]
    · by_cases hie : i.1 = pos
      · simp [hie, (hhi pos le_rfl).1, (hhi pos le_rfl).2]
      · simp [hip, show ¬(i.1 < pos + 1) by omega]
  · unfold maskAdjSum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨pos, hpos⟩),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨pos, hpos⟩)]
    have hrest : ∑ i ∈ (Finset.univ : Finset (Fin r)).erase ⟨pos, hpos⟩,
        (if i.1 < pos + 1 then (if bitAt32 (xiP ||| bit) i.1 then (1 : ℤ) else if bitAt32 xiN i.1 then -1 else 0) * (adjH[i.1 * nNonPiv + j]!).toInt else 0) =
        ∑ i ∈ (Finset.univ : Finset (Fin r)).erase ⟨pos, hpos⟩,
        (if i.1 < pos then (if bitAt32 xiP i.1 then (1 : ℤ) else if bitAt32 xiN i.1 then -1 else 0) * (adjH[i.1 * nNonPiv + j]!).toInt else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.1 ≠ pos := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [bitAt32_or, hbit i.1]; simp only [hne, decide_false, Bool.or_false]
      by_cases hip : i.1 < pos
      · simp [hip, show i.1 < pos + 1 by omega]
      · simp [hip, show ¬(i.1 < pos + 1) by omega]
    rw [hrest, bitAt32_or, hbit pos]; simp; ring
  · unfold maskAdjSum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨pos, hpos⟩),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨pos, hpos⟩)]
    have hrest : ∑ i ∈ (Finset.univ : Finset (Fin r)).erase ⟨pos, hpos⟩,
        (if i.1 < pos + 1 then (if bitAt32 xiP i.1 then (1 : ℤ) else if bitAt32 (xiN ||| bit) i.1 then -1 else 0) * (adjH[i.1 * nNonPiv + j]!).toInt else 0) =
        ∑ i ∈ (Finset.univ : Finset (Fin r)).erase ⟨pos, hpos⟩,
        (if i.1 < pos then (if bitAt32 xiP i.1 then (1 : ℤ) else if bitAt32 xiN i.1 then -1 else 0) * (adjH[i.1 * nNonPiv + j]!).toInt else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.1 ≠ pos := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [bitAt32_or, hbit i.1]; simp only [hne, decide_false, Bool.or_false]
      by_cases hip : i.1 < pos
      · simp [hip, show i.1 < pos + 1 by omega]
      · simp [hip, show ¬(i.1 < pos + 1) by omega]
    rw [hrest, (hhi pos le_rfl).1, bitAt32_or, hbit pos]; simp; ring

/-- Exact leaf-evaluation helper shared across `enum1`, `enum2`, `enum3`, and `enumGen`! -/
private lemma enum_leaf_rLhs {r nNonPiv : ℕ} {adjH : Array Int64} {dAbs rLhs : Int64}
    {rieszTerm : ℕ → Int64} {checkGreedy : UInt32 → UInt32 → ℕ → Bool} {checkRiesz : Bool}
    {wtXi : ℕ} {xiP xiN : UInt32} (_hr7 : r ≤ 7)
    (hinv : EnumPreInv r r true wtXi xiP xiN)
    (hrLhs_bd : -(2500 : ℤ) * 60000000000 ≤ rLhs.toInt ∧ rLhs.toInt ≤ (2500 : ℤ) * 60000000000)
    (hcanon_ok : ∀ ξ ∈ canonTernBox r, isFullTernZ nNonPiv adjH dAbs ξ →
      3 ≤ fullWtZ nNonPiv adjH ξ ∧
      (∀ xp xn, xiMatches xp xn ξ → fullWtZ nNonPiv adjH ξ % 2 = 1 → checkGreedy xp xn (fullWtZ nNonPiv adjH ξ) = true) ∧
      -(60000000000 : ℤ) ≤ (rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt ∧
      (rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt ≤ 60000000000) :
    let ξ0 : Fin r → ℤ := fun i => if bitAt32 xiP i.1 then 1 else if bitAt32 xiN i.1 then -1 else 0
    ξ0 ∈ canonTernBox r ∧
    (∑ i : Fin r, (ξ0 i).natAbs) = wtXi ∧
    (∀ j, adjValZ nNonPiv adjH ξ0 j = maskAdjSum r r nNonPiv adjH xiP xiN j) ∧
    (isFullTernZ nNonPiv adjH dAbs ξ0 →
      let wt := fullWtZ nNonPiv adjH ξ0
      ¬(wt ≤ 2) ∧
      (wt % 2 = 1 → checkGreedy xiP xiN wt = true) ∧
      (if wt % 2 = 1 then (if checkRiesz then rLhs + rieszTerm wt else rLhs)
       else (if checkRiesz then rLhs - rieszTerm wt else rLhs)).toInt =
        rLhs.toInt + if checkRiesz then signedRieszZ nNonPiv adjH dAbs rieszTerm ξ0 else 0) := by
  intro ξ0
  obtain ⟨_, hdisj, hhi, hwt, _, ht⟩ := hinv
  obtain ⟨i0, _, hlt0, hi0⟩ := ht rfl
  have hnot_both : ∀ i : Fin r, ¬(bitAt32 xiP i.1 = true ∧ bitAt32 xiN i.1 = true) := by
    intro i ⟨hp, hn⟩; have := congrArg (fun z => bitAt32 z i.1) hdisj
    rw [bitAt32_and, bitAt32_zero, hp, hn] at this; simp at this
  have hmem : ξ0 ∈ canonTernBox r := by
    refine Finset.mem_filter.mpr ⟨mem_ternaryBox.mpr fun i => by dsimp only [ξ0]; split_ifs <;> simp, ?_⟩
    exact ⟨i0, fun j hj => by dsimp only [ξ0]; rw [(hlt0 j hj).1, (hlt0 j hj).2]; rfl, by dsimp only [ξ0]; simp [hi0]⟩
  have hmatch : xiMatches xiP xiN ξ0 := by
    refine ⟨hdisj, hhi, fun i => ?_⟩
    cases hp : bitAt32 xiP i.1
    · cases hn : bitAt32 xiN i.1 <;> simp [ξ0, hp, hn]
    · have hnf : bitAt32 xiN i.1 = false := Bool.eq_false_iff.mpr fun hn => hnot_both i ⟨hp, hn⟩
      simp [ξ0, hp, hnf]
  have hwt_eq : (∑ i : Fin r, (ξ0 i).natAbs) = wtXi := by
    rw [hwt, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.2, true_and, ξ0]
    cases hp : bitAt32 xiP i.1 <;> cases hn : bitAt32 xiN i.1 <;> simp
  have hadj_eq : ∀ j, adjValZ nNonPiv adjH ξ0 j = maskAdjSum r r nNonPiv adjH xiP xiN j := fun j => by
    unfold adjValZ maskAdjSum; refine Finset.sum_congr rfl fun i _ => by simp [i.2, ξ0]
  refine ⟨hmem, hwt_eq, hadj_eq, ?_⟩
  intro hft
  obtain ⟨hwt3, hgr, hrt_lo, hrt_hi⟩ := hcanon_ok ξ0 hmem hft
  refine ⟨by omega, fun hodd => hgr xiP xiN hmatch hodd, ?_⟩
  by_cases hodd : fullWtZ nNonPiv adjH ξ0 % 2 = 1
  · simp only [hodd, ↓reduceIte, signedRieszZ, hft]
    cases checkRiesz
    · simp
    · simp only [↓reduceIte]
      exact int64_toInt_add (by omega) (by omega)
  · simp only [hodd, ↓reduceIte, signedRieszZ, hft]
    cases checkRiesz
    · simp
    · simp only [↓reduceIte]
      exact int64_toInt_sub (by omega) (by omega)

private lemma int64_toInt_neg {x : Int64} (hx : -(2 ^ 63 : ℤ) < x.toInt) :
    (-x).toInt = -x.toInt := by
  have hx_lt : x.toInt < 2 ^ 63 := BitVec.toInt_lt
  have h0 : (0 : Int64) - x = -x := Int64.zero_sub x
  rw [← h0, int64_toInt_sub (by change -(2 ^ 63 : ℤ) ≤ 0 - x.toInt; omega)
      (by change 0 - x.toInt < 2 ^ 63; omega)]
  change 0 - x.toInt = -x.toInt; omega

private lemma int64_toInt_inj {a b : Int64} (h : a.toInt = b.toInt) : a = b :=
  Int64.toInt_inj.mp h

/-- Exact specification of `checkTernarySpanFast.enum1` (`nNonPiv = 1`). -/
private lemma enum1_spec {r : ℕ} {checkRiesz : Bool} {dAbs : Int64} {adjH : Array Int64}
    {rieszTerm : ℕ → Int64} {checkGreedy : UInt32 → UInt32 → ℕ → Bool}
    (hr7 : r ≤ 7) (hd_pos : 0 < dAbs.toInt) (hd_le : dAbs.toInt ≤ 1000000)
    (hadj_bd : ∀ idx < r * 1, -7000000 ≤ (adjH[idx]!).toInt ∧ (adjH[idx]!).toInt ≤ 7000000)
    (hcanon_ok : ∀ ξ ∈ canonTernBox r, isFullTernZ 1 adjH dAbs ξ →
      3 ≤ fullWtZ 1 adjH ξ ∧
      (∀ xp xn, xiMatches xp xn ξ → fullWtZ 1 adjH ξ % 2 = 1 → checkGreedy xp xn (fullWtZ 1 adjH ξ) = true) ∧
      -(60000000000 : ℤ) ≤ (rieszTerm (fullWtZ 1 adjH ξ)).toInt ∧
      (rieszTerm (fullWtZ 1 adjH ξ)).toInt ≤ 60000000000) :
    ∃ rOut : Int64,
      checkTernarySpanFast.enum1 r checkRiesz dAbs adjH rieszTerm checkGreedy 0 false 0 0 0 0 0 = some rOut ∧
      rOut.toInt = if checkRiesz then ∑ ξ ∈ canonTernBox r, signedRieszZ 1 adjH dAbs rieszTerm ξ else 0 := by
  have hsr_bd : ∀ ξ ∈ canonTernBox r,
      -(60000000000 : ℤ) ≤ signedRieszZ 1 adjH dAbs rieszTerm ξ ∧
      signedRieszZ 1 adjH dAbs rieszTerm ξ ≤ 60000000000 := by
    intro ξ hξ; unfold signedRieszZ
    split_ifs with hft hodd
    · exact ⟨(hcanon_ok ξ hξ hft).2.2.1, (hcanon_ok ξ hξ hft).2.2.2⟩
    · have := (hcanon_ok ξ hξ hft).2.2; omega
    · omega
  have hsum_bd : ∀ (S : Finset (Fin r → ℤ)), S ⊆ canonTernBox r →
      -((S.card : ℤ) * 60000000000) ≤ ∑ ξ ∈ S, signedRieszZ 1 adjH dAbs rieszTerm ξ ∧
      ∑ ξ ∈ S, signedRieszZ 1 adjH dAbs rieszTerm ξ ≤ (S.card : ℤ) * 60000000000 := by
    intro S hS; constructor
    · calc -((S.card : ℤ) * 60000000000) = ∑ _ξ ∈ S, (-60000000000 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ξ hξ => (hsr_bd ξ (hS hξ)).1
    · calc _ ≤ ∑ _ξ ∈ S, (60000000000 : ℤ) := Finset.sum_le_sum fun ξ hξ => (hsr_bd ξ (hS hξ)).2
        _ = (S.card : ℤ) * 60000000000 := by simp
  have hrec : ∀ (d pos : ℕ), r - pos = d →
      ∀ (firstNz : Bool) (wtXi : ℕ) (xiP xiN : UInt32) (a0 rLhs : Int64),
        EnumPreInv r pos firstNz wtXi xiP xiN →
        a0.toInt = maskAdjSum r pos 1 adjH xiP xiN 0 →
        (-(2500 : ℤ) + (3 ^ d : ℤ)) * 60000000000 ≤ rLhs.toInt →
        rLhs.toInt ≤ ((2500 : ℤ) - (3 ^ d : ℤ)) * 60000000000 →
        ∃ rOut : Int64,
          checkTernarySpanFast.enum1 r checkRiesz dAbs adjH rieszTerm checkGreedy pos firstNz wtXi xiP xiN a0 rLhs = some rOut ∧
          rOut.toInt = rLhs.toInt + if checkRiesz then ∑ ξ ∈ canonExt r pos xiP xiN, signedRieszZ 1 adjH dAbs rieszTerm ξ else 0 := by
    intro d; induction d with
    | zero =>
      intro pos hd firstNz wtXi xiP xiN a0 rLhs hinv ha0 hrLo hrHi
      have hpeq : pos = r := by have := hinv.1; omega
      subst pos
      rw [checkTernarySpanFast.enum1]
      simp only [le_refl, ↓reduceIte]
      cases firstNz
      · simp only [Bool.not_false, ↓reduceIte]
        rw [canonExt_end_false (fun i => hinv.2.2.2.2.1 rfl i i.2)]
        exact ⟨rLhs, rfl, by simp⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hleaf := enum_leaf_rLhs (nNonPiv := 1) (adjH := adjH) (dAbs := dAbs) (rLhs := rLhs)
          (rieszTerm := rieszTerm) (checkGreedy := checkGreedy) (checkRiesz := checkRiesz)
          hr7 hinv ⟨by omega, by omega⟩ hcanon_ok
        set ξ0 : Fin r → ℤ := fun i => if bitAt32 xiP i.1 then 1 else if bitAt32 xiN i.1 then -1 else 0
        have hext : canonExt r r xiP xiN = {ξ0} := by
          obtain ⟨i0, _, hlt0, hi0⟩ := hinv.2.2.2.2.2 rfl
          exact canonExt_end_true hr7 hinv.2.1 ⟨i0, hlt0, hi0⟩
        rw [hext, Finset.sum_singleton]
        have ha0_eq : a0.toInt = adjValZ 1 adjH ξ0 0 := by rw [ha0, hleaf.2.2.1 0]
        have hneg_d : (-dAbs).toInt = -dAbs.toInt := int64_toInt_neg (by omega)
        have ha0_0 : (a0 == 0) = true ↔ adjValZ 1 adjH ξ0 0 = 0 := by
          rw [beq_iff_eq, ← ha0_eq]; constructor
          · intro h; rw [h]; rfl
          · intro h; exact int64_toInt_inj h
        have ha0_pm : (a0 == dAbs || a0 == -dAbs) = true ↔ adjValZ 1 adjH ξ0 0 = dAbs.toInt ∨ adjValZ 1 adjH ξ0 0 = -dAbs.toInt := by
          simp only [Bool.or_eq_true, beq_iff_eq, ← ha0_eq, ← hneg_d]
          exact ⟨fun h => h.imp (congrArg Int64.toInt) (congrArg Int64.toInt), fun h => h.imp int64_toInt_inj int64_toInt_inj⟩
        have hft_iff : isFullTernZ 1 adjH dAbs ξ0 ↔
            (adjValZ 1 adjH ξ0 0 = 0 ∨ adjValZ 1 adjH ξ0 0 = dAbs.toInt ∨ adjValZ 1 adjH ξ0 0 = -dAbs.toInt) := by
          unfold isFullTernZ; exact ⟨fun h => h 0 Nat.zero_lt_one, fun h j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; exact h⟩
        by_cases hft : isFullTernZ 1 adjH dAbs ξ0
        · have hwt_val : (if (a0 == 0) = true then wtXi else if (a0 == dAbs || a0 == -dAbs) = true then wtXi + 1 else 0) =
              fullWtZ 1 adjH ξ0 := by
            unfold fullWtZ; rw [hleaf.2.1, show Finset.range 1 = {0} by decide, Finset.filter_singleton]
            by_cases h0 : adjValZ 1 adjH ξ0 0 = 0
            · simp [ha0_0.mpr h0, h0]
            · have hpm : adjValZ 1 adjH ξ0 0 = dAbs.toInt ∨ adjValZ 1 adjH ξ0 0 = -dAbs.toInt :=
                (hft_iff.mp hft).resolve_left h0
              have hb0 : (a0 == 0) = false := Bool.eq_false_iff.mpr fun h => h0 (ha0_0.mp h)
              simp [hb0, ha0_pm.mpr hpm, h0]
          obtain ⟨hgt2, hgr, hres⟩ := hleaf.2.2.2 hft
          rw [hwt_val]
          have hnz : (fullWtZ 1 adjH ξ0 == 0) = false := beq_false_of_ne (by omega)
          have hnot2 : ¬(fullWtZ 1 adjH ξ0 ≤ 2) := hgt2
          simp only [hnz, Bool.false_eq_true, ↓reduceIte, hnot2]
          by_cases hodd : fullWtZ 1 adjH ξ0 % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte, hgr hodd, Bool.not_true, Bool.false_eq_true]
            refine ⟨_, rfl, ?_⟩; simpa [hodd] using hres
          · have hbe : (fullWtZ 1 adjH ξ0 % 2 == 1) = false := beq_false_of_ne hodd
            simp only [hbe, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, rfl, ?_⟩; simpa [hodd] using hres
        · have hb0 : (a0 == 0) = false := Bool.eq_false_iff.mpr fun h => hft (hft_iff.mpr (Or.inl (ha0_0.mp h)))
          have hbpm : (a0 == dAbs || a0 == -dAbs) = false :=
            Bool.eq_false_iff.mpr fun h => hft (hft_iff.mpr (Or.inr (ha0_pm.mp h)))
          simp only [hb0, hbpm, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          exact ⟨rLhs, rfl, by simp [signedRieszZ, hft]⟩
    | succ d ih =>
      intro pos hd firstNz wtXi xiP xiN a0 rLhs hinv ha0 hrLo hrHi
      have hpos : pos < r := by omega
      rw [checkTernarySpanFast.enum1]
      simp only [show ¬(pos ≥ r) by omega, ↓reduceIte]
      have hd_le6 : d ≤ 6 := by omega
      have h3d_pos : (3 ^ d : ℤ) ≥ 1 := by exact_mod_cast Nat.one_le_pow d 3 (by omega)
      have h3succ : (3 ^ (d + 1) : ℤ) = 3 * 3 ^ d := by rw [pow_succ]; ring
      -- Branch 0 (`ξ pos = 0`)
      have hinv0 := enumPreInv_step_zero hpos hinv
      have ha0_step := maskAdjSum_step (nNonPiv := 1) (adjH := adjH) (j := 0) hr7 hpos hinv.2.2.1
      obtain ⟨r1, hr1_eq, hr1_toInt⟩ := ih (pos + 1) (by omega) firstNz wtXi xiP xiN a0 rLhs
        hinv0 (by rw [ha0, ha0_step.1]) (by nlinarith) (by nlinarith)
      rw [hr1_eq]
      -- Bound `r1` using `canonExt_card_le`!
      have hc0_le : (canonExt r (pos + 1) xiP xiN).card ≤ 3 ^ d := by
        simpa [show r - (pos + 1) = d by omega] using canonExt_card_le (pos := pos + 1) hr7 (by omega) xiP xiN
      have hs0_bd := hsum_bd (canonExt r (pos + 1) xiP xiN) (Finset.filter_subset _ _)
      have hr1_bd : (-(2500 : ℤ) + 2 * (3 ^ d : ℤ)) * 60000000000 ≤ r1.toInt ∧
          r1.toInt ≤ ((2500 : ℤ) - 2 * (3 ^ d : ℤ)) * 60000000000 := by
        have hc0Z : ((canonExt r (pos + 1) xiP xiN).card : ℤ) ≤ 3 ^ d := by exact_mod_cast hc0_le
        rw [hr1_toInt]; cases checkRiesz <;> simp <;> constructor <;> nlinarith
      -- Branch +1 (`ξ pos = +1`)
      set bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
      have hpos_idx : pos * 1 + 0 = pos := by omega
      have ha0_bd := maskAdjSum_le (pos := pos) (nNonPiv := 1) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) Nat.zero_lt_one hadj_bd
      have hh0_bd := hadj_bd pos (by omega)
      have hinv1 := enumPreInv_step_pos hr7 hpos hinv
      have ha0_pos_eq : (a0 + adjH[pos]!).toInt = maskAdjSum r (pos + 1) 1 adjH (xiP ||| bit) xiN 0 := by
        rw [int64_toInt_add (by rw [ha0]; omega) (by rw [ha0]; omega), ha0, ha0_step.2.1, hpos_idx]
      obtain ⟨r2, hr2_eq, hr2_toInt⟩ := ih (pos + 1) (by omega) true (wtXi + 1) (xiP ||| bit) xiN (a0 + adjH[pos]!) r1
        hinv1 ha0_pos_eq (by nlinarith) (by nlinarith)
      dsimp only; rw [hr2_eq]
      have hc1_le : (canonExt r (pos + 1) (xiP ||| bit) xiN).card ≤ 3 ^ d := by
        simpa [show r - (pos + 1) = d by omega] using canonExt_card_le (pos := pos + 1) hr7 (by omega) (xiP ||| bit) xiN
      have hs1_bd := hsum_bd (canonExt r (pos + 1) (xiP ||| bit) xiN) (Finset.filter_subset _ _)
      have hr2_bd : (-(2500 : ℤ) + (3 ^ d : ℤ)) * 60000000000 ≤ r2.toInt ∧
          r2.toInt ≤ ((2500 : ℤ) - (3 ^ d : ℤ)) * 60000000000 := by
        have hc1Z : ((canonExt r (pos + 1) (xiP ||| bit) xiN).card : ℤ) ≤ 3 ^ d := by exact_mod_cast hc1_le
        rw [hr2_toInt]; cases checkRiesz <;> simp <;> constructor <;> nlinarith
      have hsplit := canonExt_step hr7 hpos (firstNz := firstNz) hinv.2.2.1 hinv.2.2.2.2.1
      -- Branch -1 (`ξ pos = -1`, only if `firstNz = true`)
      cases firstNz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
        refine ⟨r2, rfl, ?_⟩
        rw [hr2_toInt, hr1_toInt, hsplit.2.2.2]
        cases checkRiesz
        · simp
        · simp only [↓reduceIte, Finset.sum_union hsplit.1]; ring
      · simp only [↓reduceIte] at hsplit ⊢
        have hinvm := enumPreInv_step_neg hr7 hpos hinv
        have ha0_neg_eq : (a0 - adjH[pos]!).toInt = maskAdjSum r (pos + 1) 1 adjH xiP (xiN ||| bit) 0 := by
          rw [int64_toInt_sub (by rw [ha0]; omega) (by rw [ha0]; omega), ha0, ha0_step.2.2, hpos_idx]
        obtain ⟨r3, hr3_eq, hr3_toInt⟩ := ih (pos + 1) (by omega) true (wtXi + 1) xiP (xiN ||| bit) (a0 - adjH[pos]!) r2
          hinvm ha0_neg_eq hr2_bd.1 hr2_bd.2
        refine ⟨r3, hr3_eq, ?_⟩
        rw [hr3_toInt, hr2_toInt, hr1_toInt, hsplit.2.2.2]
        cases checkRiesz
        · simp
        · simp only [↓reduceIte, Finset.sum_union hsplit.2.1, Finset.sum_union hsplit.1]; ring
  have h3r_le : (3 ^ r : ℤ) ≤ 2187 := by
    have : 3 ^ r ≤ 3 ^ 7 := Nat.pow_le_pow_right (by omega) hr7
    exact_mod_cast this
  have hinv0 : EnumPreInv r 0 false 0 0 0 :=
    ⟨Nat.zero_le r, by simp, fun i _ => ⟨bitAt32_zero i, bitAt32_zero i⟩,
     by simp [bitAt32_zero], fun _ _ h => (Nat.not_lt_zero _ h).elim, fun h => Bool.noConfusion h⟩
  have ha0_0 : (0 : Int64).toInt = maskAdjSum r 0 1 adjH 0 0 0 := by
    unfold maskAdjSum; simp [show (0 : Int64).toInt = 0 from rfl]
  obtain ⟨rOut, hr_eq, hr_toInt⟩ := hrec r 0 (Nat.sub_zero r) false 0 0 0 0 0 hinv0 ha0_0
    (by change (-(2500 : ℤ) + (3 ^ r : ℤ)) * 60000000000 ≤ 0; nlinarith)
    (by change (0 : ℤ) ≤ ((2500 : ℤ) - (3 ^ r : ℤ)) * 60000000000; nlinarith)
  refine ⟨rOut, hr_eq, ?_⟩
  rw [hr_toInt, canonExt_zero]
  change (0 : ℤ) + _ = _
  rw [zero_add]

set_option maxHeartbeats 600000 in
/-- Exact specification of `checkTernarySpanFast.enum2` (`nNonPiv = 2`). -/
private lemma enum2_spec {r : ℕ} {checkRiesz : Bool} {dAbs : Int64} {adjH : Array Int64}
    {rieszTerm : ℕ → Int64} {checkGreedy : UInt32 → UInt32 → ℕ → Bool}
    (hr7 : r ≤ 7) (hd_pos : 0 < dAbs.toInt) (hd_le : dAbs.toInt ≤ 1000000)
    (hadj_bd : ∀ idx < r * 2, -7000000 ≤ (adjH[idx]!).toInt ∧ (adjH[idx]!).toInt ≤ 7000000)
    (hcanon_ok : ∀ ξ ∈ canonTernBox r, isFullTernZ 2 adjH dAbs ξ →
      3 ≤ fullWtZ 2 adjH ξ ∧
      (∀ xp xn, xiMatches xp xn ξ → fullWtZ 2 adjH ξ % 2 = 1 → checkGreedy xp xn (fullWtZ 2 adjH ξ) = true) ∧
      -(60000000000 : ℤ) ≤ (rieszTerm (fullWtZ 2 adjH ξ)).toInt ∧
      (rieszTerm (fullWtZ 2 adjH ξ)).toInt ≤ 60000000000) :
    ∃ rOut : Int64,
      checkTernarySpanFast.enum2 r checkRiesz dAbs adjH rieszTerm checkGreedy 0 false 0 0 0 0 0 0 = some rOut ∧
      rOut.toInt = if checkRiesz then ∑ ξ ∈ canonTernBox r, signedRieszZ 2 adjH dAbs rieszTerm ξ else 0 := by
  have hsr_bd : ∀ ξ ∈ canonTernBox r,
      -(60000000000 : ℤ) ≤ signedRieszZ 2 adjH dAbs rieszTerm ξ ∧
      signedRieszZ 2 adjH dAbs rieszTerm ξ ≤ 60000000000 := by
    intro ξ hξ; unfold signedRieszZ
    split_ifs with hft hodd
    · exact ⟨(hcanon_ok ξ hξ hft).2.2.1, (hcanon_ok ξ hξ hft).2.2.2⟩
    · have := (hcanon_ok ξ hξ hft).2.2; omega
    · omega
  have hsum_bd : ∀ (S : Finset (Fin r → ℤ)), S ⊆ canonTernBox r →
      -((S.card : ℤ) * 60000000000) ≤ ∑ ξ ∈ S, signedRieszZ 2 adjH dAbs rieszTerm ξ ∧
      ∑ ξ ∈ S, signedRieszZ 2 adjH dAbs rieszTerm ξ ≤ (S.card : ℤ) * 60000000000 := by
    intro S hS; constructor
    · calc -((S.card : ℤ) * 60000000000) = ∑ _ξ ∈ S, (-60000000000 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ξ hξ => (hsr_bd ξ (hS hξ)).1
    · calc _ ≤ ∑ _ξ ∈ S, (60000000000 : ℤ) := Finset.sum_le_sum fun ξ hξ => (hsr_bd ξ (hS hξ)).2
        _ = (S.card : ℤ) * 60000000000 := by simp
  have hneg_d : (-dAbs).toInt = -dAbs.toInt := int64_toInt_neg (by omega)
  have hrec : ∀ (d pos : ℕ), r - pos = d →
      ∀ (firstNz : Bool) (wtXi : ℕ) (xiP xiN : UInt32) (a0 a1 rLhs : Int64),
        EnumPreInv r pos firstNz wtXi xiP xiN →
        a0.toInt = maskAdjSum r pos 2 adjH xiP xiN 0 →
        a1.toInt = maskAdjSum r pos 2 adjH xiP xiN 1 →
        (-(2500 : ℤ) + (3 ^ d : ℤ)) * 60000000000 ≤ rLhs.toInt →
        rLhs.toInt ≤ ((2500 : ℤ) - (3 ^ d : ℤ)) * 60000000000 →
        ∃ rOut : Int64,
          checkTernarySpanFast.enum2 r checkRiesz dAbs adjH rieszTerm checkGreedy pos firstNz wtXi xiP xiN a0 a1 rLhs = some rOut ∧
          rOut.toInt = rLhs.toInt + if checkRiesz then ∑ ξ ∈ canonExt r pos xiP xiN, signedRieszZ 2 adjH dAbs rieszTerm ξ else 0 := by
    intro d; induction d with
    | zero =>
      intro pos hd firstNz wtXi xiP xiN a0 a1 rLhs hinv ha0 ha1 hrLo hrHi
      have hpeq : pos = r := by have := hinv.1; omega
      subst pos
      rw [checkTernarySpanFast.enum2]
      simp only [le_refl, ↓reduceIte]
      cases firstNz
      · simp only [Bool.not_false, ↓reduceIte]
        rw [canonExt_end_false (fun i => hinv.2.2.2.2.1 rfl i i.2)]
        exact ⟨rLhs, rfl, by simp⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hleaf := enum_leaf_rLhs (nNonPiv := 2) (adjH := adjH) (dAbs := dAbs) (rLhs := rLhs)
          (rieszTerm := rieszTerm) (checkGreedy := checkGreedy) (checkRiesz := checkRiesz)
          hr7 hinv ⟨by omega, by omega⟩ hcanon_ok
        set ξ0 : Fin r → ℤ := fun i => if bitAt32 xiP i.1 then 1 else if bitAt32 xiN i.1 then -1 else 0
        have hext : canonExt r r xiP xiN = {ξ0} := by
          obtain ⟨i0, _, hlt0, hi0⟩ := hinv.2.2.2.2.2 rfl
          exact canonExt_end_true hr7 hinv.2.1 ⟨i0, hlt0, hi0⟩
        rw [hext, Finset.sum_singleton]
        have hw_eval : ∀ (aX : Int64) (j : ℕ), aX.toInt = adjValZ 2 adjH ξ0 j →
            let w := if aX == 0 then 0 else if aX == dAbs || aX == -dAbs then 1 else 99
            (w = 99 ↔ ¬(adjValZ 2 adjH ξ0 j = 0 ∨ adjValZ 2 adjH ξ0 j = dAbs.toInt ∨ adjValZ 2 adjH ξ0 j = -dAbs.toInt)) ∧
            (w ≠ 99 → w = if adjValZ 2 adjH ξ0 j ≠ 0 then 1 else 0) := by
          intro aX j haX; dsimp only
          have h0 : (aX == 0) = true ↔ adjValZ 2 adjH ξ0 j = 0 := by
            rw [beq_iff_eq, ← haX]; exact ⟨fun h => by rw [h]; rfl, fun h => int64_toInt_inj h⟩
          have hpm : (aX == dAbs || aX == -dAbs) = true ↔
              adjValZ 2 adjH ξ0 j = dAbs.toInt ∨ adjValZ 2 adjH ξ0 j = -dAbs.toInt := by
            simp only [Bool.or_eq_true, beq_iff_eq, ← haX, ← hneg_d]
            exact ⟨fun h => h.imp (congrArg Int64.toInt) (congrArg Int64.toInt), fun h => h.imp int64_toInt_inj int64_toInt_inj⟩
          by_cases hz : adjValZ 2 adjH ξ0 j = 0
          · simp [h0.mpr hz, hz]
          · have hbf : (aX == 0) = false := Bool.eq_false_iff.mpr fun h => hz (h0.mp h)
            by_cases hp : adjValZ 2 adjH ξ0 j = dAbs.toInt ∨ adjValZ 2 adjH ξ0 j = -dAbs.toInt
            · simp [hbf, hpm.mpr hp, hz, hp]
            · have hpf : (aX == dAbs || aX == -dAbs) = false := Bool.eq_false_iff.mpr fun h => hp (hpm.mp h)
              simp [hbf, hpf, hz, hp]
        have hw0 := hw_eval a0 0 (by rw [ha0, hleaf.2.2.1 0])
        have hw1 := hw_eval a1 1 (by rw [ha1, hleaf.2.2.1 1])
        set w0 := if a0 == 0 then 0 else if a0 == dAbs || a0 == -dAbs then 1 else 99
        set w1 := if a1 == 0 then 0 else if a1 == dAbs || a1 == -dAbs then 1 else 99
        have hft_iff : isFullTernZ 2 adjH dAbs ξ0 ↔ w0 ≠ 99 ∧ w1 ≠ 99 := by
          rw [← not_iff_not, not_and_or, not_not, not_not, hw0.1, hw1.1]
          unfold isFullTernZ; push Not; constructor
          · rintro ⟨j, hj, hbad⟩; have : j = 0 ∨ j = 1 := by omega
            rcases this with rfl | rfl; exact Or.inl hbad; exact Or.inr hbad
          · rintro (h | h); exact ⟨0, by omega, h⟩; exact ⟨1, by omega, h⟩
        by_cases hft : isFullTernZ 2 adjH dAbs ξ0
        · obtain ⟨hne0, hne1⟩ := hft_iff.mp hft
          have hwt_eq : wtXi + w0 + w1 = fullWtZ 2 adjH ξ0 := by
            unfold fullWtZ; rw [hleaf.2.1, hw0.2 hne0, hw1.2 hne1, show Finset.range 2 = {0, 1} by decide,
              Finset.filter_insert, Finset.filter_singleton]
            by_cases h0 : adjValZ 2 adjH ξ0 0 ≠ 0 <;> by_cases h1 : adjValZ 2 adjH ξ0 1 ≠ 0 <;> simp [h0, h1]
          obtain ⟨hgt2, hgr, hres⟩ := hleaf.2.2.2 hft
          simp only [show (w0 == 99) = false from beq_false_of_ne hne0,
            show (w1 == 99) = false from beq_false_of_ne hne1, Bool.false_eq_true, ↓reduceIte, hwt_eq, hgt2]
          by_cases hodd : fullWtZ 2 adjH ξ0 % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte, hgr hodd, Bool.not_true, Bool.false_eq_true]
            exact ⟨_, rfl, by simpa [hodd] using hres⟩
          · simp only [show (fullWtZ 2 adjH ξ0 % 2 == 1) = false from beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl, by simpa [hodd] using hres⟩
        · have hor : w0 = 99 ∨ w1 = 99 := by by_contra h; push Not at h; exact hft (hft_iff.mpr h)
          rcases hor with he0 | he1
          · simp only [he0, beq_self_eq_true, ↓reduceIte]; exact ⟨rLhs, rfl, by simp [signedRieszZ, hft]⟩
          · by_cases he0 : w0 = 99
            · simp only [he0, beq_self_eq_true, ↓reduceIte]; exact ⟨rLhs, rfl, by simp [signedRieszZ, hft]⟩
            · simp only [show (w0 == 99) = false from beq_false_of_ne he0, he1, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]
              exact ⟨rLhs, rfl, by simp [signedRieszZ, hft]⟩
    | succ d ih =>
      intro pos hd firstNz wtXi xiP xiN a0 a1 rLhs hinv ha0 ha1 hrLo hrHi
      have hpos : pos < r := by omega
      rw [checkTernarySpanFast.enum2]
      simp only [show ¬(pos ≥ r) by omega, ↓reduceIte]
      have hd_le6 : d ≤ 6 := by omega
      have h3d_pos : (3 ^ d : ℤ) ≥ 1 := by exact_mod_cast Nat.one_le_pow d 3 (by omega)
      have h3succ : (3 ^ (d + 1) : ℤ) = 3 * 3 ^ d := by rw [pow_succ]; ring
      have hinv0 := enumPreInv_step_zero hpos hinv
      have hs0 := maskAdjSum_step (nNonPiv := 2) (adjH := adjH) (j := 0) hr7 hpos hinv.2.2.1
      have hs1 := maskAdjSum_step (nNonPiv := 2) (adjH := adjH) (j := 1) hr7 hpos hinv.2.2.1
      obtain ⟨r1, hr1_eq, hr1_toInt⟩ := ih (pos + 1) (by omega) firstNz wtXi xiP xiN a0 a1 rLhs
        hinv0 (by rw [ha0, hs0.1]) (by rw [ha1, hs1.1]) (by nlinarith) (by nlinarith)
      rw [hr1_eq]
      have hc0_le : (canonExt r (pos + 1) xiP xiN).card ≤ 3 ^ d := by
        simpa [show r - (pos + 1) = d by omega] using canonExt_card_le (pos := pos + 1) hr7 (by omega) xiP xiN
      have hsum0 := hsum_bd (canonExt r (pos + 1) xiP xiN) (Finset.filter_subset _ _)
      have hr1_bd : (-(2500 : ℤ) + 2 * (3 ^ d : ℤ)) * 60000000000 ≤ r1.toInt ∧
          r1.toInt ≤ ((2500 : ℤ) - 2 * (3 ^ d : ℤ)) * 60000000000 := by
        have hc0Z : ((canonExt r (pos + 1) xiP xiN).card : ℤ) ≤ 3 ^ d := by exact_mod_cast hc0_le
        rw [hr1_toInt]; cases checkRiesz <;> simp <;> constructor <;> nlinarith
      set bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
      have ha0_bd := maskAdjSum_le (pos := pos) (nNonPiv := 2) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) (by omega : 0 < 2) hadj_bd
      have ha1_bd := maskAdjSum_le (pos := pos) (nNonPiv := 2) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) (by omega : 1 < 2) hadj_bd
      have hh0_bd := hadj_bd (pos * 2) (by omega)
      have hh1_bd := hadj_bd (pos * 2 + 1) (by omega)
      have hinv1 := enumPreInv_step_pos hr7 hpos hinv
      have ha0_p : (a0 + adjH[pos * 2]!).toInt = maskAdjSum r (pos + 1) 2 adjH (xiP ||| bit) xiN 0 := by
        rw [int64_toInt_add (by rw [ha0]; omega) (by rw [ha0]; omega), ha0, hs0.2.1]; simp
      have ha1_p : (a1 + adjH[pos * 2 + 1]!).toInt = maskAdjSum r (pos + 1) 2 adjH (xiP ||| bit) xiN 1 := by
        rw [int64_toInt_add (by rw [ha1]; omega) (by rw [ha1]; omega), ha1, hs1.2.1]
      obtain ⟨r2, hr2_eq, hr2_toInt⟩ := ih (pos + 1) (by omega) true (wtXi + 1) (xiP ||| bit) xiN
        (a0 + adjH[pos * 2]!) (a1 + adjH[pos * 2 + 1]!) r1 hinv1 ha0_p ha1_p (by nlinarith) (by nlinarith)
      dsimp only; rw [hr2_eq]
      have hc1_le : (canonExt r (pos + 1) (xiP ||| bit) xiN).card ≤ 3 ^ d := by
        simpa [show r - (pos + 1) = d by omega] using canonExt_card_le (pos := pos + 1) hr7 (by omega) (xiP ||| bit) xiN
      have hsum1 := hsum_bd (canonExt r (pos + 1) (xiP ||| bit) xiN) (Finset.filter_subset _ _)
      have hr2_bd : (-(2500 : ℤ) + (3 ^ d : ℤ)) * 60000000000 ≤ r2.toInt ∧
          r2.toInt ≤ ((2500 : ℤ) - (3 ^ d : ℤ)) * 60000000000 := by
        have hc1Z : ((canonExt r (pos + 1) (xiP ||| bit) xiN).card : ℤ) ≤ 3 ^ d := by exact_mod_cast hc1_le
        rw [hr2_toInt]; cases checkRiesz
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ⟨by nlinarith, by nlinarith⟩
        · simp only [↓reduceIte]; exact ⟨by nlinarith, by nlinarith⟩
      have hsplit := canonExt_step hr7 hpos (firstNz := firstNz) hinv.2.2.1 hinv.2.2.2.2.1
      cases firstNz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
        refine ⟨r2, rfl, ?_⟩
        rw [hr2_toInt, hr1_toInt, hsplit.2.2.2]
        cases checkRiesz
        · simp
        · simp only [↓reduceIte]; rw [Finset.sum_union hsplit.1]; ring
      · simp only [↓reduceIte] at hsplit ⊢
        have hinvm := enumPreInv_step_neg hr7 hpos hinv
        have ha0_n : (a0 - adjH[pos * 2]!).toInt = maskAdjSum r (pos + 1) 2 adjH xiP (xiN ||| bit) 0 := by
          rw [int64_toInt_sub (by rw [ha0]; omega) (by rw [ha0]; omega), ha0, hs0.2.2]; simp
        have ha1_n : (a1 - adjH[pos * 2 + 1]!).toInt = maskAdjSum r (pos + 1) 2 adjH xiP (xiN ||| bit) 1 := by
          rw [int64_toInt_sub (by rw [ha1]; omega) (by rw [ha1]; omega), ha1, hs1.2.2]
        obtain ⟨r3, hr3_eq, hr3_toInt⟩ := ih (pos + 1) (by omega) true (wtXi + 1) xiP (xiN ||| bit)
          (a0 - adjH[pos * 2]!) (a1 - adjH[pos * 2 + 1]!) r2 hinvm ha0_n ha1_n hr2_bd.1 hr2_bd.2
        refine ⟨r3, hr3_eq, ?_⟩
        rw [hr3_toInt, hr2_toInt, hr1_toInt, hsplit.2.2.2]
        cases checkRiesz
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        · simp only [↓reduceIte]
          rw [Finset.sum_union hsplit.2.1, Finset.sum_union hsplit.1]; ring
  have h3r_le : (3 ^ r : ℤ) ≤ 2187 := by
    have : 3 ^ r ≤ 3 ^ 7 := Nat.pow_le_pow_right (by omega) hr7
    exact_mod_cast this
  have hinv0 : EnumPreInv r 0 false 0 0 0 :=
    ⟨Nat.zero_le r, by simp, fun i _ => ⟨bitAt32_zero i, bitAt32_zero i⟩,
     by simp [bitAt32_zero], fun _ _ h => (Nat.not_lt_zero _ h).elim, fun h => Bool.noConfusion h⟩
  obtain ⟨rOut, hr_eq, hr_toInt⟩ := hrec r 0 (Nat.sub_zero r) false 0 0 0 0 0 0 hinv0
    (by unfold maskAdjSum; simp [show (0 : Int64).toInt = 0 from rfl])
    (by unfold maskAdjSum; simp [show (0 : Int64).toInt = 0 from rfl])
    (by change (-(2500 : ℤ) + (3 ^ r : ℤ)) * 60000000000 ≤ 0; nlinarith)
    (by change (0 : ℤ) ≤ ((2500 : ℤ) - (3 ^ r : ℤ)) * 60000000000; nlinarith)
  refine ⟨rOut, hr_eq, ?_⟩
  rw [hr_toInt, canonExt_zero]; change (0 : ℤ) + _ = _; rw [zero_add]

set_option maxHeartbeats 600000 in
/-- Exact specification of `checkTernarySpanFast.enum3` (`nNonPiv = 3`). -/
private lemma enum3_spec {r : ℕ} {checkRiesz : Bool} {dAbs : Int64} {adjH : Array Int64}
    {rieszTerm : ℕ → Int64} {checkGreedy : UInt32 → UInt32 → ℕ → Bool}
    (hr7 : r ≤ 7) (hd_pos : 0 < dAbs.toInt) (hd_le : dAbs.toInt ≤ 1000000)
    (hadj_bd : ∀ idx < r * 3, -7000000 ≤ (adjH[idx]!).toInt ∧ (adjH[idx]!).toInt ≤ 7000000)
    (hcanon_ok : ∀ ξ ∈ canonTernBox r, isFullTernZ 3 adjH dAbs ξ →
      3 ≤ fullWtZ 3 adjH ξ ∧
      (∀ xp xn, xiMatches xp xn ξ → fullWtZ 3 adjH ξ % 2 = 1 → checkGreedy xp xn (fullWtZ 3 adjH ξ) = true) ∧
      -(60000000000 : ℤ) ≤ (rieszTerm (fullWtZ 3 adjH ξ)).toInt ∧
      (rieszTerm (fullWtZ 3 adjH ξ)).toInt ≤ 60000000000) :
    ∃ rOut : Int64,
      checkTernarySpanFast.enum3 r checkRiesz dAbs adjH rieszTerm checkGreedy 0 false 0 0 0 0 0 0 0 = some rOut ∧
      rOut.toInt = if checkRiesz then ∑ ξ ∈ canonTernBox r, signedRieszZ 3 adjH dAbs rieszTerm ξ else 0 := by
  have hsr_bd : ∀ ξ ∈ canonTernBox r,
      -(60000000000 : ℤ) ≤ signedRieszZ 3 adjH dAbs rieszTerm ξ ∧
      signedRieszZ 3 adjH dAbs rieszTerm ξ ≤ 60000000000 := by
    intro ξ hξ; unfold signedRieszZ
    split_ifs with hft hodd
    · exact ⟨(hcanon_ok ξ hξ hft).2.2.1, (hcanon_ok ξ hξ hft).2.2.2⟩
    · have := (hcanon_ok ξ hξ hft).2.2; omega
    · omega
  have hsum_bd : ∀ (S : Finset (Fin r → ℤ)), S ⊆ canonTernBox r →
      -((S.card : ℤ) * 60000000000) ≤ ∑ ξ ∈ S, signedRieszZ 3 adjH dAbs rieszTerm ξ ∧
      ∑ ξ ∈ S, signedRieszZ 3 adjH dAbs rieszTerm ξ ≤ (S.card : ℤ) * 60000000000 := by
    intro S hS; constructor
    · calc -((S.card : ℤ) * 60000000000) = ∑ _ξ ∈ S, (-60000000000 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ξ hξ => (hsr_bd ξ (hS hξ)).1
    · calc _ ≤ ∑ _ξ ∈ S, (60000000000 : ℤ) := Finset.sum_le_sum fun ξ hξ => (hsr_bd ξ (hS hξ)).2
        _ = (S.card : ℤ) * 60000000000 := by simp
  have hneg_d : (-dAbs).toInt = -dAbs.toInt := int64_toInt_neg (by omega)
  have hrec : ∀ (d pos : ℕ), r - pos = d →
      ∀ (firstNz : Bool) (wtXi : ℕ) (xiP xiN : UInt32) (a0 a1 a2 rLhs : Int64),
        EnumPreInv r pos firstNz wtXi xiP xiN →
        a0.toInt = maskAdjSum r pos 3 adjH xiP xiN 0 →
        a1.toInt = maskAdjSum r pos 3 adjH xiP xiN 1 →
        a2.toInt = maskAdjSum r pos 3 adjH xiP xiN 2 →
        (-(2500 : ℤ) + (3 ^ d : ℤ)) * 60000000000 ≤ rLhs.toInt →
        rLhs.toInt ≤ ((2500 : ℤ) - (3 ^ d : ℤ)) * 60000000000 →
        ∃ rOut : Int64,
          checkTernarySpanFast.enum3 r checkRiesz dAbs adjH rieszTerm checkGreedy pos firstNz wtXi xiP xiN a0 a1 a2 rLhs = some rOut ∧
          rOut.toInt = rLhs.toInt + if checkRiesz then ∑ ξ ∈ canonExt r pos xiP xiN, signedRieszZ 3 adjH dAbs rieszTerm ξ else 0 := by
    intro d; induction d with
    | zero =>
      intro pos hd firstNz wtXi xiP xiN a0 a1 a2 rLhs hinv ha0 ha1 ha2 hrLo hrHi
      have hpeq : pos = r := by have := hinv.1; omega
      subst pos
      rw [checkTernarySpanFast.enum3]
      simp only [le_refl, ↓reduceIte]
      cases firstNz
      · simp only [Bool.not_false, ↓reduceIte]
        rw [canonExt_end_false (fun i => hinv.2.2.2.2.1 rfl i i.2)]
        exact ⟨rLhs, rfl, by simp⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hleaf := enum_leaf_rLhs (nNonPiv := 3) (adjH := adjH) (dAbs := dAbs) (rLhs := rLhs)
          (rieszTerm := rieszTerm) (checkGreedy := checkGreedy) (checkRiesz := checkRiesz)
          hr7 hinv ⟨by omega, by omega⟩ hcanon_ok
        set ξ0 : Fin r → ℤ := fun i => if bitAt32 xiP i.1 then 1 else if bitAt32 xiN i.1 then -1 else 0
        have hext : canonExt r r xiP xiN = {ξ0} := by
          obtain ⟨i0, _, hlt0, hi0⟩ := hinv.2.2.2.2.2 rfl
          exact canonExt_end_true hr7 hinv.2.1 ⟨i0, hlt0, hi0⟩
        rw [hext, Finset.sum_singleton]
        have hw_eval : ∀ (aX : Int64) (j : ℕ), aX.toInt = adjValZ 3 adjH ξ0 j →
            let w := if aX == 0 then 0 else if aX == dAbs || aX == -dAbs then 1 else 99
            (w = 99 ↔ ¬(adjValZ 3 adjH ξ0 j = 0 ∨ adjValZ 3 adjH ξ0 j = dAbs.toInt ∨ adjValZ 3 adjH ξ0 j = -dAbs.toInt)) ∧
            (w ≠ 99 → w = if adjValZ 3 adjH ξ0 j ≠ 0 then 1 else 0) := by
          intro aX j haX; dsimp only
          have h0 : (aX == 0) = true ↔ adjValZ 3 adjH ξ0 j = 0 := by
            rw [beq_iff_eq, ← haX]; exact ⟨fun h => by rw [h]; rfl, fun h => int64_toInt_inj h⟩
          have hpm : (aX == dAbs || aX == -dAbs) = true ↔
              adjValZ 3 adjH ξ0 j = dAbs.toInt ∨ adjValZ 3 adjH ξ0 j = -dAbs.toInt := by
            simp only [Bool.or_eq_true, beq_iff_eq, ← haX, ← hneg_d]
            exact ⟨fun h => h.imp (congrArg Int64.toInt) (congrArg Int64.toInt), fun h => h.imp int64_toInt_inj int64_toInt_inj⟩
          by_cases hz : adjValZ 3 adjH ξ0 j = 0
          · simp [h0.mpr hz, hz]
          · have hbf : (aX == 0) = false := Bool.eq_false_iff.mpr fun h => hz (h0.mp h)
            by_cases hp : adjValZ 3 adjH ξ0 j = dAbs.toInt ∨ adjValZ 3 adjH ξ0 j = -dAbs.toInt
            · simp [hbf, hpm.mpr hp, hz, hp]
            · have hpf : (aX == dAbs || aX == -dAbs) = false := Bool.eq_false_iff.mpr fun h => hp (hpm.mp h)
              simp [hbf, hpf, hz, hp]
        have hw0 := hw_eval a0 0 (by rw [ha0, hleaf.2.2.1 0])
        have hw1 := hw_eval a1 1 (by rw [ha1, hleaf.2.2.1 1])
        have hw2 := hw_eval a2 2 (by rw [ha2, hleaf.2.2.1 2])
        set w0 := if a0 == 0 then 0 else if a0 == dAbs || a0 == -dAbs then 1 else 99
        set w1 := if a1 == 0 then 0 else if a1 == dAbs || a1 == -dAbs then 1 else 99
        set w2 := if a2 == 0 then 0 else if a2 == dAbs || a2 == -dAbs then 1 else 99
        have hft_iff : isFullTernZ 3 adjH dAbs ξ0 ↔ w0 ≠ 99 ∧ w1 ≠ 99 ∧ w2 ≠ 99 := by
          rw [← not_iff_not]; simp only [not_and_or, not_not, hw0.1, hw1.1, hw2.1]
          unfold isFullTernZ; push Not; constructor
          · rintro ⟨j, hj, hbad⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases this with rfl | rfl | rfl
            · exact Or.inl hbad
            · exact Or.inr (Or.inl hbad)
            · exact Or.inr (Or.inr hbad)
          · rintro (h | h | h); exact ⟨0, by omega, h⟩; exact ⟨1, by omega, h⟩; exact ⟨2, by omega, h⟩
        by_cases hft : isFullTernZ 3 adjH dAbs ξ0
        · obtain ⟨hne0, hne1, hne2⟩ := hft_iff.mp hft
          have hwt_eq : wtXi + w0 + w1 + w2 = fullWtZ 3 adjH ξ0 := by
            unfold fullWtZ; rw [hleaf.2.1, hw0.2 hne0, hw1.2 hne1, hw2.2 hne2,
              show Finset.range 3 = {0, 1, 2} by decide, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
            by_cases h0 : adjValZ 3 adjH ξ0 0 ≠ 0 <;> by_cases h1 : adjValZ 3 adjH ξ0 1 ≠ 0 <;>
              by_cases h2 : adjValZ 3 adjH ξ0 2 ≠ 0 <;> simp [h0, h1, h2]
          obtain ⟨hgt2, hgr, hres⟩ := hleaf.2.2.2 hft
          simp only [show (w0 == 99) = false from beq_false_of_ne hne0,
            show (w1 == 99) = false from beq_false_of_ne hne1,
            show (w2 == 99) = false from beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte, hwt_eq, hgt2]
          by_cases hodd : fullWtZ 3 adjH ξ0 % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte, hgr hodd, Bool.not_true, Bool.false_eq_true]
            exact ⟨_, rfl, by simpa [hodd] using hres⟩
          · simp only [show (fullWtZ 3 adjH ξ0 % 2 == 1) = false from beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl, by simpa [hodd] using hres⟩
        · by_cases he0 : w0 = 99
          · simp only [he0, beq_self_eq_true, ↓reduceIte]; exact ⟨rLhs, rfl, by simp [signedRieszZ, hft]⟩
          · by_cases he1 : w1 = 99
            · simp only [show (w0 == 99) = false from beq_false_of_ne he0, he1, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]
              exact ⟨rLhs, rfl, by simp [signedRieszZ, hft]⟩
            · have he2 : w2 = 99 := by by_contra h; exact hft (hft_iff.mpr ⟨he0, he1, h⟩)
              simp only [show (w0 == 99) = false from beq_false_of_ne he0,
                show (w1 == 99) = false from beq_false_of_ne he1, he2, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]
              exact ⟨rLhs, rfl, by simp [signedRieszZ, hft]⟩
    | succ d ih =>
      intro pos hd firstNz wtXi xiP xiN a0 a1 a2 rLhs hinv ha0 ha1 ha2 hrLo hrHi
      have hpos : pos < r := by omega
      rw [checkTernarySpanFast.enum3]
      simp only [show ¬(pos ≥ r) by omega, ↓reduceIte]
      have hd_le6 : d ≤ 6 := by omega
      have h3d_pos : (3 ^ d : ℤ) ≥ 1 := by exact_mod_cast Nat.one_le_pow d 3 (by omega)
      have h3succ : (3 ^ (d + 1) : ℤ) = 3 * 3 ^ d := by rw [pow_succ]; ring
      have hinv0 := enumPreInv_step_zero hpos hinv
      have hs0 := maskAdjSum_step (nNonPiv := 3) (adjH := adjH) (j := 0) hr7 hpos hinv.2.2.1
      have hs1 := maskAdjSum_step (nNonPiv := 3) (adjH := adjH) (j := 1) hr7 hpos hinv.2.2.1
      have hs2 := maskAdjSum_step (nNonPiv := 3) (adjH := adjH) (j := 2) hr7 hpos hinv.2.2.1
      obtain ⟨r1, hr1_eq, hr1_toInt⟩ := ih (pos + 1) (by omega) firstNz wtXi xiP xiN a0 a1 a2 rLhs
        hinv0 (by rw [ha0, hs0.1]) (by rw [ha1, hs1.1]) (by rw [ha2, hs2.1]) (by nlinarith) (by nlinarith)
      rw [hr1_eq]
      have hc0_le : (canonExt r (pos + 1) xiP xiN).card ≤ 3 ^ d := by
        simpa [show r - (pos + 1) = d by omega] using canonExt_card_le (pos := pos + 1) hr7 (by omega) xiP xiN
      have hsum0 := hsum_bd (canonExt r (pos + 1) xiP xiN) (Finset.filter_subset _ _)
      have hr1_bd : (-(2500 : ℤ) + 2 * (3 ^ d : ℤ)) * 60000000000 ≤ r1.toInt ∧
          r1.toInt ≤ ((2500 : ℤ) - 2 * (3 ^ d : ℤ)) * 60000000000 := by
        have hc0Z : ((canonExt r (pos + 1) xiP xiN).card : ℤ) ≤ 3 ^ d := by exact_mod_cast hc0_le
        rw [hr1_toInt]; cases checkRiesz <;> simp <;> constructor <;> nlinarith
      set bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
      have ha0_bd := maskAdjSum_le (pos := pos) (nNonPiv := 3) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) (by omega : 0 < 3) hadj_bd
      have ha1_bd := maskAdjSum_le (pos := pos) (nNonPiv := 3) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) (by omega : 1 < 3) hadj_bd
      have ha2_bd := maskAdjSum_le (pos := pos) (nNonPiv := 3) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) (by omega : 2 < 3) hadj_bd
      have hh0_bd := hadj_bd (pos * 3) (by omega)
      have hh1_bd := hadj_bd (pos * 3 + 1) (by omega)
      have hh2_bd := hadj_bd (pos * 3 + 2) (by omega)
      have hinv1 := enumPreInv_step_pos hr7 hpos hinv
      have ha0_p : (a0 + adjH[pos * 3]!).toInt = maskAdjSum r (pos + 1) 3 adjH (xiP ||| bit) xiN 0 := by
        rw [int64_toInt_add (by rw [ha0]; omega) (by rw [ha0]; omega), ha0, hs0.2.1]; simp
      have ha1_p : (a1 + adjH[pos * 3 + 1]!).toInt = maskAdjSum r (pos + 1) 3 adjH (xiP ||| bit) xiN 1 := by
        rw [int64_toInt_add (by rw [ha1]; omega) (by rw [ha1]; omega), ha1, hs1.2.1]
      have ha2_p : (a2 + adjH[pos * 3 + 2]!).toInt = maskAdjSum r (pos + 1) 3 adjH (xiP ||| bit) xiN 2 := by
        rw [int64_toInt_add (by rw [ha2]; omega) (by rw [ha2]; omega), ha2, hs2.2.1]
      obtain ⟨r2, hr2_eq, hr2_toInt⟩ := ih (pos + 1) (by omega) true (wtXi + 1) (xiP ||| bit) xiN
        (a0 + adjH[pos * 3]!) (a1 + adjH[pos * 3 + 1]!) (a2 + adjH[pos * 3 + 2]!) r1
        hinv1 ha0_p ha1_p ha2_p (by nlinarith) (by nlinarith)
      dsimp only; rw [hr2_eq]
      have hc1_le : (canonExt r (pos + 1) (xiP ||| bit) xiN).card ≤ 3 ^ d := by
        simpa [show r - (pos + 1) = d by omega] using canonExt_card_le (pos := pos + 1) hr7 (by omega) (xiP ||| bit) xiN
      have hsum1 := hsum_bd (canonExt r (pos + 1) (xiP ||| bit) xiN) (Finset.filter_subset _ _)
      have hr2_bd : (-(2500 : ℤ) + (3 ^ d : ℤ)) * 60000000000 ≤ r2.toInt ∧
          r2.toInt ≤ ((2500 : ℤ) - (3 ^ d : ℤ)) * 60000000000 := by
        have hc1Z : ((canonExt r (pos + 1) (xiP ||| bit) xiN).card : ℤ) ≤ 3 ^ d := by exact_mod_cast hc1_le
        rw [hr2_toInt]; cases checkRiesz
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ⟨by nlinarith, by nlinarith⟩
        · simp only [↓reduceIte]; exact ⟨by nlinarith, by nlinarith⟩
      have hsplit := canonExt_step hr7 hpos (firstNz := firstNz) hinv.2.2.1 hinv.2.2.2.2.1
      cases firstNz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
        refine ⟨r2, rfl, ?_⟩
        rw [hr2_toInt, hr1_toInt, hsplit.2.2.2]
        cases checkRiesz
        · simp
        · simp only [↓reduceIte]; rw [Finset.sum_union hsplit.1]; ring
      · simp only [↓reduceIte] at hsplit ⊢
        have hinvm := enumPreInv_step_neg hr7 hpos hinv
        have ha0_n : (a0 - adjH[pos * 3]!).toInt = maskAdjSum r (pos + 1) 3 adjH xiP (xiN ||| bit) 0 := by
          rw [int64_toInt_sub (by rw [ha0]; omega) (by rw [ha0]; omega), ha0, hs0.2.2]; simp
        have ha1_n : (a1 - adjH[pos * 3 + 1]!).toInt = maskAdjSum r (pos + 1) 3 adjH xiP (xiN ||| bit) 1 := by
          rw [int64_toInt_sub (by rw [ha1]; omega) (by rw [ha1]; omega), ha1, hs1.2.2]
        have ha2_n : (a2 - adjH[pos * 3 + 2]!).toInt = maskAdjSum r (pos + 1) 3 adjH xiP (xiN ||| bit) 2 := by
          rw [int64_toInt_sub (by rw [ha2]; omega) (by rw [ha2]; omega), ha2, hs2.2.2]
        obtain ⟨r3, hr3_eq, hr3_toInt⟩ := ih (pos + 1) (by omega) true (wtXi + 1) xiP (xiN ||| bit)
          (a0 - adjH[pos * 3]!) (a1 - adjH[pos * 3 + 1]!) (a2 - adjH[pos * 3 + 2]!) r2
          hinvm ha0_n ha1_n ha2_n hr2_bd.1 hr2_bd.2
        refine ⟨r3, hr3_eq, ?_⟩
        rw [hr3_toInt, hr2_toInt, hr1_toInt, hsplit.2.2.2]
        cases checkRiesz
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        · simp only [↓reduceIte]
          rw [Finset.sum_union hsplit.2.1, Finset.sum_union hsplit.1]; ring
  have h3r_le : (3 ^ r : ℤ) ≤ 2187 := by
    have : 3 ^ r ≤ 3 ^ 7 := Nat.pow_le_pow_right (by omega) hr7
    exact_mod_cast this
  have hinv0 : EnumPreInv r 0 false 0 0 0 :=
    ⟨Nat.zero_le r, by simp, fun i _ => ⟨bitAt32_zero i, bitAt32_zero i⟩,
     by simp [bitAt32_zero], fun _ _ h => (Nat.not_lt_zero _ h).elim, fun h => Bool.noConfusion h⟩
  obtain ⟨rOut, hr_eq, hr_toInt⟩ := hrec r 0 (Nat.sub_zero r) false 0 0 0 0 0 0 0 hinv0
    (by unfold maskAdjSum; simp [show (0 : Int64).toInt = 0 from rfl])
    (by unfold maskAdjSum; simp [show (0 : Int64).toInt = 0 from rfl])
    (by unfold maskAdjSum; simp [show (0 : Int64).toInt = 0 from rfl])
    (by change (-(2500 : ℤ) + (3 ^ r : ℤ)) * 60000000000 ≤ 0; nlinarith)
    (by change (0 : ℤ) ≤ ((2500 : ℤ) - (3 ^ r : ℤ)) * 60000000000; nlinarith)
  refine ⟨rOut, hr_eq, ?_⟩
  rw [hr_toInt, canonExt_zero]; change (0 : ℤ) + _ = _; rw [zero_add]

/-- Generic in-place `for j in [0 : m] do v := v.set! j (f v[j]! j)` specification. -/
private lemma array_update_range_spec {α : Type} [Inhabited α] (m : ℕ) (arr : Array α) (hsz : arr.size = m)
    (f : α → ℕ → α) :
    let out := Id.run do
      let mut v := arr
      for j in [0 : m] do v := v.set! j (f v[j]! j)
      return v
    out.size = m ∧ ∀ j < m, out[j]! = f arr[j]! j := by
  have hdo : (Id.run do
      let mut v := arr
      for j in [0 : m] do v := v.set! j (f v[j]! j)
      return v) = (List.range m).foldl (fun v j => v.set! j (f v[j]! j)) arr := by
    have h1 := forIn_range_foldl 0 m arr (fun j v => v.set! j (f v[j]! j))
    simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
    exact h1
  dsimp only; rw [hdo]
  have hfold : ∀ k ≤ m,
      ((List.range k).foldl (fun v j => v.set! j (f v[j]! j)) arr).size = m ∧
      (∀ j < k, ((List.range k).foldl (fun v j => v.set! j (f v[j]! j)) arr)[j]! = f arr[j]! j) ∧
      (∀ j, k ≤ j → j < m → ((List.range k).foldl (fun v j => v.set! j (f v[j]! j)) arr)[j]! = arr[j]!) := by
    intro k; induction k with
    | zero => intro _; exact ⟨hsz, fun _ h => by omega, fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hs, hlt, hge⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set v := (List.range k).foldl (fun v j => v.set! j (f v[j]! j)) arr
      simp only [Array.set!_eq_setIfInBounds]
      refine ⟨by simp [hs], fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · have hjm : j < v.size := by omega
        have hjm' : j < (v.setIfInBounds k (f v[k]! k)).size := by simp [hjm]
        rw [getElem!_pos _ j hjm', Array.getElem_setIfInBounds (hj := hjm)]
        by_cases heq : k = j
        · subst heq; simp [hge k le_rfl (by omega)]
        · simp only [heq, ↓reduceIte]; rw [← getElem!_pos v j hjm]; exact hlt j (by omega)
      · have hjm : j < v.size := by omega
        have hjm' : j < (v.setIfInBounds k (f v[k]! k)).size := by simp [hjm]
        rw [getElem!_pos _ j hjm', Array.getElem_setIfInBounds (hj := hjm)]
        simp only [show k ≠ j by omega, ↓reduceIte]; rw [← getElem!_pos v j hjm]; exact hge j (by omega) hj2
  exact ⟨(hfold m le_rfl).1, (hfold m le_rfl).2.1⟩

set_option maxHeartbeats 600000 in
/-- Exact specification of `checkTernarySpanFast.enumGen` (arbitrary `nNonPiv`). -/
private lemma enumGen_spec {r nNonPiv : ℕ} {checkRiesz : Bool} {dAbs : Int64} {adjH : Array Int64}
    {rieszTerm : ℕ → Int64} {checkGreedy : UInt32 → UInt32 → ℕ → Bool}
    (hr7 : r ≤ 7) (hd_pos : 0 < dAbs.toInt) (hd_le : dAbs.toInt ≤ 1000000)
    (hadj_bd : ∀ idx < r * nNonPiv, -7000000 ≤ (adjH[idx]!).toInt ∧ (adjH[idx]!).toInt ≤ 7000000)
    (hcanon_ok : ∀ ξ ∈ canonTernBox r, isFullTernZ nNonPiv adjH dAbs ξ →
      3 ≤ fullWtZ nNonPiv adjH ξ ∧
      (∀ xp xn, xiMatches xp xn ξ → fullWtZ nNonPiv adjH ξ % 2 = 1 → checkGreedy xp xn (fullWtZ nNonPiv adjH ξ) = true) ∧
      -(60000000000 : ℤ) ≤ (rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt ∧
      (rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt ≤ 60000000000) :
    ∃ accOut rOut,
      checkTernarySpanFast.enumGen r checkRiesz dAbs nNonPiv adjH rieszTerm checkGreedy
        0 false 0 0 0 (Array.replicate nNonPiv 0) 0 = some (accOut, rOut) ∧
      rOut.toInt = if checkRiesz then ∑ ξ ∈ canonTernBox r, signedRieszZ nNonPiv adjH dAbs rieszTerm ξ else 0 := by
  classical
  have hsr_bd : ∀ ξ ∈ canonTernBox r,
      -(60000000000 : ℤ) ≤ signedRieszZ nNonPiv adjH dAbs rieszTerm ξ ∧
      signedRieszZ nNonPiv adjH dAbs rieszTerm ξ ≤ 60000000000 := by
    intro ξ hξ; unfold signedRieszZ
    split_ifs with hft hodd
    · exact ⟨(hcanon_ok ξ hξ hft).2.2.1, (hcanon_ok ξ hξ hft).2.2.2⟩
    · have := (hcanon_ok ξ hξ hft).2.2; omega
    · omega
  have hsum_bd : ∀ (S : Finset (Fin r → ℤ)), S ⊆ canonTernBox r →
      -((S.card : ℤ) * 60000000000) ≤ ∑ ξ ∈ S, signedRieszZ nNonPiv adjH dAbs rieszTerm ξ ∧
      ∑ ξ ∈ S, signedRieszZ nNonPiv adjH dAbs rieszTerm ξ ≤ (S.card : ℤ) * 60000000000 := by
    intro S hS; constructor
    · calc -((S.card : ℤ) * 60000000000) = ∑ _ξ ∈ S, (-60000000000 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ξ hξ => (hsr_bd ξ (hS hξ)).1
    · calc _ ≤ ∑ _ξ ∈ S, (60000000000 : ℤ) := Finset.sum_le_sum fun ξ hξ => (hsr_bd ξ (hS hξ)).2
        _ = (S.card : ℤ) * 60000000000 := by simp
  have hneg_d : (-dAbs).toInt = -dAbs.toInt := int64_toInt_neg (by omega)
  have hwtOpt_spec : ∀ (acc : Array Int64) (wtXi : ℕ) (ξ0 : Fin r → ℤ),
      (∀ j < nNonPiv, (acc[j]!).toInt = adjValZ nNonPiv adjH ξ0 j) →
      (∑ i : Fin r, (ξ0 i).natAbs) = wtXi →
      (Id.run do
        let mut wt := wtXi
        for j in [0 : nNonPiv] do
          let num := acc[j]!
          if num == 0 then pure ()
          else if num == dAbs || num == -dAbs then wt := wt + 1
          else return none
        return some wt : Option ℕ) =
      if isFullTernZ nNonPiv adjH dAbs ξ0 then some (fullWtZ nNonPiv adjH ξ0) else none := by
    intro acc wtXi ξ0 hacc hwt_eq
    let step (j : ℕ) (st : Option (Option ℕ) × ℕ) : Id (ForInStep (Option (Option ℕ) × ℕ)) :=
      let num := acc[j]!
      if num == 0 then pure (ForInStep.yield (none, st.2))
      else if num == dAbs || num == -dAbs then pure (ForInStep.yield (none, st.2 + 1))
      else pure (ForInStep.done (some none, st.2))
    have hdo : (Id.run do
        let mut wt := wtXi
        for j in [0 : nNonPiv] do
          let num := acc[j]!
          if num == 0 then pure ()
          else if num == dAbs || num == -dAbs then wt := wt + 1
          else return none
        return some wt : Option ℕ) =
        match (forIn (m := Id) [0 : nNonPiv] ((none : Option (Option ℕ)), wtXi) step).run with
        | (some r, _) => r
        | (none, wt') => some wt' := by
      dsimp only [Id.run, pure, bind, step]
      cases (forIn (m := Id) [0 : nNonPiv] ((none : Option (Option ℕ)), wtXi) fun j __s =>
        if (acc[j]! == 0) = true then ForInStep.yield (none, __s.2)
        else if (acc[j]! == dAbs || acc[j]! == -dAbs) = true then ForInStep.yield (none, __s.2 + 1)
        else ForInStep.done (some none, __s.2)) with
      | mk o w => cases o <;> rfl
    rw [hdo]
    have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([0 : nNonPiv] : Std.Legacy.Range)
      ((none : Option (Option ℕ)), wtXi) step
    have hr : ([0 : nNonPiv] : Std.Legacy.Range).start = 0 ∧ ([0 : nNonPiv] : Std.Legacy.Range).size = nNonPiv ∧
        ([0 : nNonPiv] : Std.Legacy.Range).step = 1 := by simp [Std.Legacy.Range.size]
    rw [hr.1, hr.2.1, hr.2.2, List.range'_eq_map_range] at hrew
    simp only [Nat.zero_add, List.map_id'] at hrew
    rw [hrew]
    let evalLoop (xs : List ℕ) (w : ℕ) : Option ℕ :=
      match (forIn (m := Id) xs ((none : Option (Option ℕ)), w) step).run with
      | (some r, _) => r
      | (none, wt') => some wt'
    have hlist : ∀ (xs : List ℕ) (w : ℕ), (∀ j ∈ xs, j < nNonPiv) →
        evalLoop xs w =
        if ∀ j ∈ xs, adjValZ nNonPiv adjH ξ0 j = 0 ∨ adjValZ nNonPiv adjH ξ0 j = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 j = -dAbs.toInt then
          some (w + (xs.filter fun j => decide (adjValZ nNonPiv adjH ξ0 j ≠ 0)).length)
        else none := by
      intro xs; induction xs with
      | nil => intro w _; simp [evalLoop, Id.run, pure]
      | cons x rest ih =>
        intro w hxs
        have hx_lt : x < nNonPiv := hxs x (by simp)
        have haX : (acc[x]!).toInt = adjValZ nNonPiv adjH ξ0 x := hacc x hx_lt
        have h0 : (acc[x]! == 0) = true ↔ adjValZ nNonPiv adjH ξ0 x = 0 := by
          rw [beq_iff_eq, ← haX]; exact ⟨fun h => by rw [h]; rfl, fun h => int64_toInt_inj h⟩
        have hpm : (acc[x]! == dAbs || acc[x]! == -dAbs) = true ↔
            adjValZ nNonPiv adjH ξ0 x = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 x = -dAbs.toInt := by
          simp only [Bool.or_eq_true, beq_iff_eq, ← haX, ← hneg_d]
          exact ⟨fun h => h.imp (congrArg Int64.toInt) (congrArg Int64.toInt), fun h => h.imp int64_toInt_inj int64_toInt_inj⟩
        have hstep_unfold : ∀ st, step x st =
            if (acc[x]! == 0) = true then ForInStep.yield (none, st.2)
            else if (acc[x]! == dAbs || acc[x]! == -dAbs) = true then ForInStep.yield (none, st.2 + 1)
            else ForInStep.done (some none, st.2) := fun _ => rfl
        have hcons : evalLoop (x :: rest) w =
            match step x ((none : Option (Option ℕ)), w) with
            | ForInStep.done st => match st with | (some r, _) => r | (none, wt') => some wt'
            | ForInStep.yield st => match (forIn (m := Id) rest st step).run with | (some r, _) => r | (none, wt') => some wt' := by
          dsimp only [evalLoop]
          rw [List.forIn_cons]; cases step x (none, w) <;> rfl
        rw [hcons, hstep_unfold]
        by_cases hz : adjValZ nNonPiv adjH ξ0 x = 0
        · simp only [h0.mpr hz, ↓reduceIte]
          change evalLoop rest w = _
          rw [ih w (fun j hj => hxs j (by simp [hj]))]
          have hall : (∀ j ∈ x :: rest, adjValZ nNonPiv adjH ξ0 j = 0 ∨ adjValZ nNonPiv adjH ξ0 j = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 j = -dAbs.toInt) ↔
              (∀ j ∈ rest, adjValZ nNonPiv adjH ξ0 j = 0 ∨ adjValZ nNonPiv adjH ξ0 j = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 j = -dAbs.toInt) := by
            simp [hz]
          simp only [hall, List.filter_cons, hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        · have hbf : (acc[x]! == 0) = false := Bool.eq_false_iff.mpr fun h => hz (h0.mp h)
          by_cases hp : adjValZ nNonPiv adjH ξ0 x = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 x = -dAbs.toInt
          · simp only [hbf, Bool.false_eq_true, hpm.mpr hp, ↓reduceIte]
            change evalLoop rest (w + 1) = _
            rw [ih (w + 1) (fun j hj => hxs j (by simp [hj]))]
            have hall : (∀ j ∈ x :: rest, adjValZ nNonPiv adjH ξ0 j = 0 ∨ adjValZ nNonPiv adjH ξ0 j = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 j = -dAbs.toInt) ↔
                (∀ j ∈ rest, adjValZ nNonPiv adjH ξ0 j = 0 ∨ adjValZ nNonPiv adjH ξ0 j = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 j = -dAbs.toInt) := by
              simp [hp]
            simp only [hall, List.filter_cons, hz, ne_eq, not_false_eq_true, decide_true]
            split_ifs
            · simp; omega
            · simp
          · have hpf : (acc[x]! == dAbs || acc[x]! == -dAbs) = false := Bool.eq_false_iff.mpr fun h => hp (hpm.mp h)
            simp only [hbf, hpf, Bool.false_eq_true, ↓reduceIte]
            have hnot : ¬(∀ j ∈ x :: rest, adjValZ nNonPiv adjH ξ0 j = 0 ∨ adjValZ nNonPiv adjH ξ0 j = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 j = -dAbs.toInt) := by
              intro h; exact (h x (by simp)).elim hz hp
            simp only [hnot, ↓reduceIte]
    change evalLoop (List.range nNonPiv) wtXi = _
    rw [hlist (List.range nNonPiv) wtXi (fun j hj => List.mem_range.mp hj)]
    have hiff : (∀ j ∈ List.range nNonPiv, adjValZ nNonPiv adjH ξ0 j = 0 ∨ adjValZ nNonPiv adjH ξ0 j = dAbs.toInt ∨ adjValZ nNonPiv adjH ξ0 j = -dAbs.toInt) ↔
        isFullTernZ nNonPiv adjH dAbs ξ0 := by
      unfold isFullTernZ; simp [List.mem_range]
    simp only [hiff]
    split_ifs
    · unfold fullWtZ; rw [hwt_eq]
      refine congrArg some (congrArg (wtXi + ·) ?_)
      have hnodup : (List.range nNonPiv).Nodup := List.nodup_range
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1; ext j; simp [List.mem_range]
    · rfl
  have hrec : ∀ (d pos : ℕ), r - pos = d →
      ∀ (firstNz : Bool) (wtXi : ℕ) (xiP xiN : UInt32) (acc : Array Int64) (rLhs : Int64),
        EnumPreInv r pos firstNz wtXi xiP xiN →
        acc.size = nNonPiv →
        (∀ j < nNonPiv, (acc[j]!).toInt = maskAdjSum r pos nNonPiv adjH xiP xiN j) →
        (-(2500 : ℤ) + (3 ^ d : ℤ)) * 60000000000 ≤ rLhs.toInt →
        rLhs.toInt ≤ ((2500 : ℤ) - (3 ^ d : ℤ)) * 60000000000 →
        ∃ accOut rOut,
          checkTernarySpanFast.enumGen r checkRiesz dAbs nNonPiv adjH rieszTerm checkGreedy pos firstNz wtXi xiP xiN acc rLhs = some (accOut, rOut) ∧
          accOut.size = nNonPiv ∧
          (∀ j < nNonPiv, accOut[j]! = acc[j]!) ∧
          rOut.toInt = rLhs.toInt + if checkRiesz then ∑ ξ ∈ canonExt r pos xiP xiN, signedRieszZ nNonPiv adjH dAbs rieszTerm ξ else 0 := by
    intro d; induction d with
    | zero =>
      intro pos hd firstNz wtXi xiP xiN acc rLhs hinv hsz hacc hrLo hrHi
      have hpeq : pos = r := by have := hinv.1; omega
      subst pos
      rw [checkTernarySpanFast.enumGen]
      simp only [le_refl, ↓reduceIte]
      cases firstNz
      · simp only [Bool.not_false, ↓reduceIte]
        rw [canonExt_end_false (fun i => hinv.2.2.2.2.1 rfl i i.2)]
        exact ⟨acc, rLhs, rfl, hsz, fun _ _ => rfl, by simp⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hleaf := enum_leaf_rLhs (nNonPiv := nNonPiv) (adjH := adjH) (dAbs := dAbs) (rLhs := rLhs)
          (rieszTerm := rieszTerm) (checkGreedy := checkGreedy) (checkRiesz := checkRiesz)
          hr7 hinv ⟨by omega, by omega⟩ hcanon_ok
        set ξ0 : Fin r → ℤ := fun i => if bitAt32 xiP i.1 then 1 else if bitAt32 xiN i.1 then -1 else 0
        have hext : canonExt r r xiP xiN = {ξ0} := by
          obtain ⟨i0, _, hlt0, hi0⟩ := hinv.2.2.2.2.2 rfl
          exact canonExt_end_true hr7 hinv.2.1 ⟨i0, hlt0, hi0⟩
        rw [hext, Finset.sum_singleton]
        have hwo := hwtOpt_spec acc wtXi ξ0 (fun j hj => by rw [hacc j hj, hleaf.2.2.1 j]) hleaf.2.1
        rw [hwo]
        by_cases hft : isFullTernZ nNonPiv adjH dAbs ξ0
        · simp only [hft, ↓reduceIte]
          obtain ⟨hgt2, hgr, hres⟩ := hleaf.2.2.2 hft
          simp only [hgt2, ↓reduceIte]
          by_cases hodd : fullWtZ nNonPiv adjH ξ0 % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte, hgr hodd, Bool.not_true, Bool.false_eq_true]
            exact ⟨acc, _, rfl, hsz, fun _ _ => rfl, by simpa [hodd] using hres⟩
          · simp only [show (fullWtZ nNonPiv adjH ξ0 % 2 == 1) = false from beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]
            exact ⟨acc, _, rfl, hsz, fun _ _ => rfl, by simpa [hodd] using hres⟩
        · simp only [hft, ↓reduceIte]
          exact ⟨acc, rLhs, rfl, hsz, fun _ _ => rfl, by simp [signedRieszZ, hft]⟩
    | succ d ih =>
      intro pos hd firstNz wtXi xiP xiN acc rLhs hinv hsz hacc hrLo hrHi
      have hpos : pos < r := by omega
      rw [checkTernarySpanFast.enumGen]
      simp only [show ¬(pos ≥ r) by omega, ↓reduceIte]
      have hd_le6 : d ≤ 6 := by omega
      have h3d_pos : (3 ^ d : ℤ) ≥ 1 := by exact_mod_cast Nat.one_le_pow d 3 (by omega)
      have h3succ : (3 ^ (d + 1) : ℤ) = 3 * 3 ^ d := by rw [pow_succ]; ring
      have hinv0 := enumPreInv_step_zero hpos hinv
      obtain ⟨acc1, r1, hr1_eq, hsz1, hacc1_eq, hr1_toInt⟩ := ih (pos + 1) (by omega) firstNz wtXi xiP xiN acc rLhs
        hinv0 hsz (fun j hj => by rw [hacc j hj, (maskAdjSum_step (nNonPiv := nNonPiv) (adjH := adjH) (j := j) hr7 hpos hinv.2.2.1).1])
        (by nlinarith) (by nlinarith)
      rw [hr1_eq]
      have hc0_le : (canonExt r (pos + 1) xiP xiN).card ≤ 3 ^ d := by
        simpa [show r - (pos + 1) = d by omega] using canonExt_card_le (pos := pos + 1) hr7 (by omega) xiP xiN
      have hsum0 := hsum_bd (canonExt r (pos + 1) xiP xiN) (Finset.filter_subset _ _)
      have hr1_bd : (-(2500 : ℤ) + 2 * (3 ^ d : ℤ)) * 60000000000 ≤ r1.toInt ∧
          r1.toInt ≤ ((2500 : ℤ) - 2 * (3 ^ d : ℤ)) * 60000000000 := by
        have hc0Z : ((canonExt r (pos + 1) xiP xiN).card : ℤ) ≤ 3 ^ d := by exact_mod_cast hc0_le
        rw [hr1_toInt]; cases checkRiesz <;> simp <;> constructor <;> nlinarith
      set bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat pos
      have hpos_spec := array_update_range_spec nNonPiv acc1 hsz1 (fun v j => v + adjH[pos * nNonPiv + j]!)
      set accPos := Id.run do
        let mut v := acc1
        for j in [0 : nNonPiv] do v := v.set! j (v[j]! + adjH[pos * nNonPiv + j]!)
        return v
      have haccPos_val : ∀ j < nNonPiv, (accPos[j]!).toInt = maskAdjSum r (pos + 1) nNonPiv adjH (xiP ||| bit) xiN j := by
        intro j hj
        have ha_bd := maskAdjSum_le (pos := pos) (nNonPiv := nNonPiv) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) hj hadj_bd
        have hh_bd := hadj_bd (pos * nNonPiv + j) (by nlinarith)
        rw [hpos_spec.2 j hj, hacc1_eq j hj,
          int64_toInt_add (by rw [hacc j hj]; omega) (by rw [hacc j hj]; omega),
          hacc j hj, (maskAdjSum_step (nNonPiv := nNonPiv) (adjH := adjH) (j := j) hr7 hpos hinv.2.2.1).2.1]
      have hinv1 := enumPreInv_step_pos hr7 hpos hinv
      obtain ⟨acc2, r2, hr2_eq, hsz2, hacc2_eq, hr2_toInt⟩ := ih (pos + 1) (by omega) true (wtXi + 1) (xiP ||| bit) xiN
        accPos r1 hinv1 hpos_spec.1 haccPos_val (by nlinarith) (by nlinarith)
      dsimp only; rw [hr2_eq]
      have hc1_le : (canonExt r (pos + 1) (xiP ||| bit) xiN).card ≤ 3 ^ d := by
        simpa [show r - (pos + 1) = d by omega] using canonExt_card_le (pos := pos + 1) hr7 (by omega) (xiP ||| bit) xiN
      have hsum1 := hsum_bd (canonExt r (pos + 1) (xiP ||| bit) xiN) (Finset.filter_subset _ _)
      have hr2_bd : (-(2500 : ℤ) + (3 ^ d : ℤ)) * 60000000000 ≤ r2.toInt ∧
          r2.toInt ≤ ((2500 : ℤ) - (3 ^ d : ℤ)) * 60000000000 := by
        have hc1Z : ((canonExt r (pos + 1) (xiP ||| bit) xiN).card : ℤ) ≤ 3 ^ d := by exact_mod_cast hc1_le
        rw [hr2_toInt]; cases checkRiesz <;> simp <;> constructor <;> nlinarith
      have hsplit := canonExt_step hr7 hpos (firstNz := firstNz) hinv.2.2.1 hinv.2.2.2.2.1
      cases firstNz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
        have hrest_spec := array_update_range_spec nNonPiv acc2 hsz2 (fun v j => v - adjH[pos * nNonPiv + j]!)
        refine ⟨_, r2, rfl, hrest_spec.1, fun j hj => ?_, ?_⟩
        · rw [hrest_spec.2 j hj, hacc2_eq j hj, hpos_spec.2 j hj, hacc1_eq j hj]
          apply int64_toInt_inj
          have ha_bd := maskAdjSum_le (pos := pos) (nNonPiv := nNonPiv) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) hj hadj_bd
          have hh_bd := hadj_bd (pos * nNonPiv + j) (by nlinarith)
          have h1 : (acc[j]! + adjH[pos * nNonPiv + j]!).toInt = (acc[j]!).toInt + (adjH[pos * nNonPiv + j]!).toInt :=
            int64_toInt_add (by rw [hacc j hj]; omega) (by rw [hacc j hj]; omega)
          rw [int64_toInt_sub (by rw [h1, hacc j hj]; omega) (by rw [h1, hacc j hj]; omega), h1]; omega
        · rw [hr2_toInt, hr1_toInt, hsplit.2.2.2]
          cases checkRiesz
          · simp
          · simp only [↓reduceIte]; rw [Finset.sum_union hsplit.1]; ring
      · simp only [↓reduceIte] at hsplit ⊢
        have hneg_spec := array_update_range_spec nNonPiv acc2 hsz2 (fun v j => v - 2 * adjH[pos * nNonPiv + j]!)
        set accNeg := Id.run do
          let mut v := acc2
          for j in [0 : nNonPiv] do v := v.set! j (v[j]! - 2 * adjH[pos * nNonPiv + j]!)
          return v
        have haccNeg_val : ∀ j < nNonPiv, (accNeg[j]!).toInt = maskAdjSum r (pos + 1) nNonPiv adjH xiP (xiN ||| bit) j := by
          intro j hj
          have ha_bd := maskAdjSum_le (pos := pos) (nNonPiv := nNonPiv) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) hj hadj_bd
          have hh_bd := hadj_bd (pos * nNonPiv + j) (by nlinarith)
          have h1 : (acc2[j]!).toInt = (acc[j]!).toInt + (adjH[pos * nNonPiv + j]!).toInt := by
            rw [hacc2_eq j hj, hpos_spec.2 j hj, hacc1_eq j hj]
            exact int64_toInt_add (by rw [hacc j hj]; omega) (by rw [hacc j hj]; omega)
          have h2 : (2 * adjH[pos * nNonPiv + j]!).toInt = 2 * (adjH[pos * nNonPiv + j]!).toInt := by
            rw [int64_toInt_mul (by change -(2^63 : ℤ) ≤ 2 * _; omega) (by change 2 * _ < 2^63; omega)]; rfl
          rw [hneg_spec.2 j hj, int64_toInt_sub (by rw [h1, h2, hacc j hj]; omega) (by rw [h1, h2, hacc j hj]; omega),
            h1, h2, hacc j hj, (maskAdjSum_step (nNonPiv := nNonPiv) (adjH := adjH) (j := j) hr7 hpos hinv.2.2.1).2.2]
          omega
        have hinvm := enumPreInv_step_neg hr7 hpos hinv
        obtain ⟨acc3, r3, hr3_eq, hsz3, hacc3_eq, hr3_toInt⟩ := ih (pos + 1) (by omega) true (wtXi + 1) xiP (xiN ||| bit)
          accNeg r2 hinvm hneg_spec.1 haccNeg_val hr2_bd.1 hr2_bd.2
        rw [hr3_eq]
        have hrest_spec := array_update_range_spec nNonPiv acc3 hsz3 (fun v j => v + adjH[pos * nNonPiv + j]!)
        refine ⟨_, r3, rfl, hrest_spec.1, fun j hj => ?_, ?_⟩
        · rw [hrest_spec.2 j hj, hacc3_eq j hj]
          apply int64_toInt_inj
          have ha_bd := maskAdjSum_le (pos := pos) (nNonPiv := nNonPiv) (adjH := adjH) (xiP := xiP) (xiN := xiN) (by omega) hj hadj_bd
          have hh_bd := hadj_bd (pos * nNonPiv + j) (by nlinarith)
          have hneg_j : (accNeg[j]!).toInt = (acc[j]!).toInt - (adjH[pos * nNonPiv + j]!).toInt := by
            rw [haccNeg_val j hj, hacc j hj, (maskAdjSum_step (nNonPiv := nNonPiv) (adjH := adjH) (j := j) hr7 hpos hinv.2.2.1).2.2]
          rw [int64_toInt_add (by rw [hneg_j, hacc j hj]; omega) (by rw [hneg_j, hacc j hj]; omega), hneg_j]; omega
        · rw [hr3_toInt, hr2_toInt, hr1_toInt, hsplit.2.2.2]
          cases checkRiesz
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [↓reduceIte]
            rw [Finset.sum_union hsplit.2.1, Finset.sum_union hsplit.1]; ring
  have h3r_le : (3 ^ r : ℤ) ≤ 2187 := by
    have : 3 ^ r ≤ 3 ^ 7 := Nat.pow_le_pow_right (by omega) hr7
    exact_mod_cast this
  have hinv0 : EnumPreInv r 0 false 0 0 0 :=
    ⟨Nat.zero_le r, by simp, fun i _ => ⟨bitAt32_zero i, bitAt32_zero i⟩,
     by simp [bitAt32_zero], fun _ _ h => (Nat.not_lt_zero _ h).elim, fun h => Bool.noConfusion h⟩
  obtain ⟨accOut, rOut, hr_eq, _, _, hr_toInt⟩ := hrec r 0 (Nat.sub_zero r) false 0 0 0 (Array.replicate nNonPiv 0) 0 hinv0
    (by simp) (fun j hj => by
      rw [getElem!_pos _ j (by simp [hj]), Array.getElem_replicate]; unfold maskAdjSum; simp [show (0 : Int64).toInt = 0 from rfl])
    (by change (-(2500 : ℤ) + (3 ^ r : ℤ)) * 60000000000 ≤ 0; nlinarith)
    (by change (0 : ℤ) ≤ ((2500 : ℤ) - (3 ^ r : ℤ)) * 60000000000; nlinarith)
  refine ⟨accOut, rOut, hr_eq, ?_⟩
  rw [hr_toInt, canonExt_zero]; change (0 : ℤ) + _ = _; rw [zero_add]

/-- Helper: exact evaluation of `((1 : UInt64) <<< UInt64.ofNat s).toInt64.toInt = 2 ^ s` for `s ≤ 20`. -/
private lemma uint64_shl_one_toInt64_toInt {s : ℕ} (hs : s ≤ 20) :
    (((1 : UInt64) <<< UInt64.ofNat s).toInt64).toInt = (2 ^ s : ℤ) := by
  interval_cases s <;> decide

set_option maxHeartbeats 1200000 in
/-- **Master Soundness Theorem for `checkTernarySpanFast` (both prefix `checkRiesz = false` and leaf `checkRiesz = true`):**
For any `CanonicalDFSBasis v h`, any prefix `1 ≤ r' ≤ r` with `rows[0..r'-1]` matching `C.brows[0..r'-1]`
and `profile[0..r'-1]` matching `l1Weight (h k)`, `checkTernarySpanFast` MUST return `true`
(assuming when `checkRiesz = true` that `r' = r` and `dNum / dDen ≤ rieszDelta n`). -/
theorem checkTernarySpanFast_necessary {n r a r' u : ℕ}
    (_hn : 2 ≤ n) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20)
    (hr'1 : 1 ≤ r') (hr'r : r' ≤ r) (hu_le : u ≤ a)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hhi_u : ∀ k : Fin r', ∀ c ≥ u, (C.brows ⟨k.1, by omega⟩).vec c = 0)
    {rows : Array BitRow} (_hrows_sz : r' ≤ rows.size)
    (hrows_eq : ∀ k : Fin r', rows[k.1]! = C.brows ⟨k.1, by omega⟩)
    {profile : Array ℕ} (hprof : ∀ k : Fin r', profile[k.1]! = l1Weight (h ⟨k.1, by omega⟩))
    (checkRiesz : Bool) (hcr_full : checkRiesz = true → r' = r ∧ u = a)
    (dNum dDen : Int64)
    (hd_le_delta : checkRiesz = true → 0 ≤ dNum.toInt → 0 < dDen.toInt →
      (dNum.toInt : ℝ) / (dDen.toInt : ℝ) ≤ rieszDelta n) :
    checkTernarySpanFast rows profile r' u checkRiesz dNum dDen = true := by
  classical
  unfold checkTernarySpanFast
  dsimp only [Id.run, pure, bind]
  by_cases hbadD : (dNum < 0 || dNum > 20000 || dDen <= 0 || dDen > 10000) = true
  · simp [hbadD]
  simp only [hbadD, Bool.false_eq_true, ↓reduceIte]
  have hdNum_lo : 0 ≤ dNum.toInt := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbadD
    have hnot : ¬ dNum.toInt < 0 := fun h => hbadD.1.1.1 (Int64.lt_iff_toInt_lt.mpr (by simpa using h))
    omega
  have hdNum_hi : dNum.toInt ≤ 20000 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbadD
    have hnot : ¬ (20000 : ℤ) < dNum.toInt := fun h => hbadD.1.1.2 (Int64.lt_iff_toInt_lt.mpr (by simpa using h))
    omega
  have hdDen_lo : 0 < dDen.toInt := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbadD
    have hnot : ¬ dDen.toInt ≤ 0 := fun h => hbadD.1.2 (Int64.le_iff_toInt_le.mpr (by simpa using h))
    omega
  have hdDen_hi : dDen.toInt ≤ 10000 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbadD
    have hnot : ¬ (10000 : ℤ) < dDen.toInt := fun h => hbadD.2 (Int64.lt_iff_toInt_lt.mpr (by simpa using h))
    omega
  cases hfind : findPivotInverse rows r' u with
  | none => rfl
  | some tup =>
    rcases tup with ⟨pivCols, nonPiv, inv, dAbs⟩
    dsimp only
    by_cases hver : verifyPivotInvInt64 rows pivCols nonPiv inv dAbs r' u = true
    swap
    · simp [hver]
    simp only [hver, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hrows_valid : ∀ k < r', ValidBitRow u rows[k]! := fun k hk => by
      rw [hrows_eq ⟨k, hk⟩]
      have hv := (C.hvalid ⟨k, by omega⟩).1
      exact ⟨by omega, hv.disj, fun c hc => (hv.vec_eq_zero_iff c).mp (hhi_u ⟨k, hk⟩ c hc), hv.wtEq⟩
    obtain ⟨_, _, hr'u, hu20, hpiv_sz, hnp_sz, hinv_sz, hd_pos, hd_le, hinv_bd, hpiv_lt, hnp_lt,
      hnd_all, hcov_col, hinv_mul⟩ := verifyPivotInvInt64_spec hrows_valid hver
    have hnd_p : pivCols.toList.Nodup := (List.nodup_append.mp hnd_all).1
    have hnd_n : nonPiv.toList.Nodup := (List.nodup_append.mp hnd_all).2.1
    have hdisj_pn := (List.nodup_append.mp hnd_all).2.2
    have hpiv_inj : ∀ j1 < r', ∀ j2 < r', pivCols[j1]! = pivCols[j2]! → j1 = j2 := by
      intro j1 hj1 j2 hj2 heq
      have h1 : pivCols.toList[j1]'(by rw [Array.length_toList]; omega) =
          pivCols.toList[j2]'(by rw [Array.length_toList]; omega) := by
        simpa [Array.getElem_toList, getElem!_pos pivCols j1 (by omega), getElem!_pos pivCols j2 (by omega)] using heq
      exact (List.Nodup.getElem_inj_iff hnd_p).mp h1
    have hnp_inj : ∀ j1 < u - r', ∀ j2 < u - r', nonPiv[j1]! = nonPiv[j2]! → j1 = j2 := by
      intro j1 hj1 j2 hj2 heq
      have h1 : nonPiv.toList[j1]'(by rw [Array.length_toList]; omega) =
          nonPiv.toList[j2]'(by rw [Array.length_toList]; omega) := by
        simpa [Array.getElem_toList, getElem!_pos nonPiv j1 (by omega), getElem!_pos nonPiv j2 (by omega)] using heq
      exact (List.Nodup.getElem_inj_iff hnd_n).mp h1
    have hdisj_col : ∀ j1 < r', ∀ j2 < u - r', pivCols[j1]! ≠ nonPiv[j2]! := by
      intro j1 hj1 j2 hj2
      have hm1 : pivCols[j1]! ∈ pivCols.toList := by
        rw [getElem!_pos pivCols j1 (by omega)]; exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
      have hm2 : nonPiv[j2]! ∈ nonPiv.toList := by
        rw [getElem!_pos nonPiv j2 (by omega)]; exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
      exact hdisj_pn _ hm1 _ hm2
    set nNonPiv := nonPiv.size
    have hnp_eq_sub : u - r' = nNonPiv := hnp_sz.symm
    rw [hnp_eq_sub] at hnp_lt hcov_col hnp_inj hdisj_col
    -- Exact characterization of `adjH`
    let adjH : Array Int64 := Id.run do
      let mut arr : Array Int64 := Array.replicate (r' * nNonPiv) 0
      for i in [0 : r'] do
        for j in [0 : nNonPiv] do
          let col := nonPiv[j]!
          let mut s : Int64 := 0
          for k in [0 : r'] do
            s := s + inv[i * r' + k]! * rows[k]!.entry col
          arr := arr.set! (i * nNonPiv + j) s
      return arr
    have hinner_sum : ∀ (i j : ℕ), i < r' → j < nNonPiv →
        (Id.run do
          let mut s : Int64 := 0
          for k in [0 : r'] do
            s := s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!
          return s).toInt =
        ∑ k : Fin r', (inv[i * r' + k.1]!).toInt * (C.brows ⟨k.1, by omega⟩).vec nonPiv[j]! := by
      intro i j hi hj
      have hdo : (Id.run do
          let mut s : Int64 := 0
          for k in [0 : r'] do
            s := s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!
          return s) = (List.range r').foldl (fun s k => s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!) (0 : Int64) := by
        have h1 := forIn_range_foldl 0 r' (0 : Int64) (fun k s => s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!)
        simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1; exact h1
      rw [hdo]
      have hfold : ∀ (m : ℕ) (hm : m ≤ r'),
          ((List.range m).foldl (fun s k => s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!) (0 : Int64)).toInt =
            ∑ k : Fin m, (inv[i * r' + k.1]!).toInt * (C.brows ⟨k.1, by have := k.2; omega⟩).vec nonPiv[j]! ∧
          -((m : ℤ) * 1000000) ≤ ((List.range m).foldl (fun s k => s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!) (0 : Int64)).toInt ∧
          ((List.range m).foldl (fun s k => s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!) (0 : Int64)).toInt ≤ (m : ℤ) * 1000000 := by
        intro m; induction m with
        | zero => intro _; simp [show (0 : Int64).toInt = 0 from rfl]
        | succ m ih =>
          intro hm
          obtain ⟨heq, hlo, hhi⟩ := ih (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hib := hinv_bd (i * r' + m) (by nlinarith)
          have hcol_lt : nonPiv[j]! < u := hnp_lt j hj
          have hent : (rows[m]!.entry nonPiv[j]!).toInt = (C.brows ⟨m, by omega⟩).vec nonPiv[j]! := by
            rw [hrows_eq ⟨m, by omega⟩]
            exact FastGenumCore.BitRow.entry_toInt _ (by omega)
          have htern := (C.hvalid ⟨m, by omega⟩).1.vec_ternary nonPiv[j]!
          have hprod_bd : -(1000000 : ℤ) ≤ (inv[i * r' + m]!).toInt * (C.brows ⟨m, by omega⟩).vec nonPiv[j]! ∧
              (inv[i * r' + m]!).toInt * (C.brows ⟨m, by omega⟩).vec nonPiv[j]! ≤ 1000000 := by
            rcases htern with h | h | h <;> rw [h] <;> omega
          have hmul : (inv[i * r' + m]! * rows[m]!.entry nonPiv[j]!).toInt =
              (inv[i * r' + m]!).toInt * (C.brows ⟨m, by omega⟩).vec nonPiv[j]! := by
            rw [int64_toInt_mul (by rw [hent]; omega) (by rw [hent]; omega), hent]
          have hadd : ((List.range m).foldl (fun s k => s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!) 0 +
              inv[i * r' + m]! * rows[m]!.entry nonPiv[j]!).toInt =
              ((List.range m).foldl (fun s k => s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!) 0).toInt +
              (inv[i * r' + m]!).toInt * (C.brows ⟨m, by omega⟩).vec nonPiv[j]! := by
            rw [int64_toInt_add (by rw [hmul]; omega) (by rw [hmul]; omega), hmul]
          refine ⟨by rw [hadd, heq, Fin.sum_univ_castSucc]; rfl, by rw [hadd]; omega, by rw [hadd]; omega⟩
      exact (hfold r' le_rfl).1
    have hadj_spec : adjH.size = r' * nNonPiv ∧
        ∀ i < r', ∀ j < nNonPiv,
          (adjH[i * nNonPiv + j]!).toInt =
            ∑ k : Fin r', (inv[i * r' + k.1]!).toInt * (C.brows ⟨k.1, by omega⟩).vec nonPiv[j]! := by
      let stepJ (i : ℕ) (arr : Array Int64) (j : ℕ) : Array Int64 :=
        arr.set! (i * nNonPiv + j) (Id.run do
          let mut s : Int64 := 0
          for k in [0 : r'] do s := s + inv[i * r' + k]! * rows[k]!.entry nonPiv[j]!
          return s)
      let stepI (arr : Array Int64) (i : ℕ) : Array Int64 := (List.range nNonPiv).foldl (stepJ i) arr
      have hadj_eq : adjH = (List.range r').foldl stepI (Array.replicate (r' * nNonPiv) 0) := by
        dsimp only [adjH]
        have h1 := forIn_range_foldl 0 r' (Array.replicate (r' * nNonPiv) (0 : Int64))
          (fun i arr => Id.run (forIn [0 : nNonPiv] arr fun j arr' => pure (ForInStep.yield (stepJ i arr' j))))
        simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
        have h2 : ∀ i arr, Id.run (forIn [0 : nNonPiv] arr fun j arr' => pure (ForInStep.yield (stepJ i arr' j))) =
            stepI arr i := fun i arr => by
          have h := forIn_range_foldl 0 nNonPiv arr (fun j arr' => stepJ i arr' j)
          simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h; exact h
        calc (Id.run do
              let mut arr : Array Int64 := Array.replicate (r' * nNonPiv) 0
              for i in [0 : r'] do
                for j in [0 : nNonPiv] do
                  let col := nonPiv[j]!
                  let mut s : Int64 := 0
                  for k in [0 : r'] do
                    s := s + inv[i * r' + k]! * rows[k]!.entry col
                  arr := arr.set! (i * nNonPiv + j) s
              return arr)
            = (List.range r').foldl (fun arr i => Id.run (forIn [0 : nNonPiv] arr fun j arr' => pure (ForInStep.yield (stepJ i arr' j))))
                (Array.replicate (r' * nNonPiv) 0) := h1
          _ = (List.range r').foldl stepI (Array.replicate (r' * nNonPiv) 0) := by
              congr 1; funext arr i; exact h2 i arr
      rw [hadj_eq]
      have hfoldI : ∀ m ≤ r',
          ((List.range m).foldl stepI (Array.replicate (r' * nNonPiv) 0)).size = r' * nNonPiv ∧
          ∀ i < m, ∀ j < nNonPiv,
            (((List.range m).foldl stepI (Array.replicate (r' * nNonPiv) 0))[i * nNonPiv + j]!).toInt =
              ∑ k : Fin r', (inv[i * r' + k.1]!).toInt * (C.brows ⟨k.1, by omega⟩).vec nonPiv[j]! := by
        intro m; induction m with
        | zero => intro _; exact ⟨by simp, fun _ h => by omega⟩
        | succ m ihm =>
          intro hm
          obtain ⟨hs_m, hv_m⟩ := ihm (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set arr0 := (List.range m).foldl stepI (Array.replicate (r' * nNonPiv) 0)
          dsimp only [stepI]
          have hfoldJ : ∀ t ≤ nNonPiv,
              ((List.range t).foldl (stepJ m) arr0).size = r' * nNonPiv ∧
              (∀ j < t, (((List.range t).foldl (stepJ m) arr0)[m * nNonPiv + j]!).toInt =
                ∑ k : Fin r', (inv[m * r' + k.1]!).toInt * (C.brows ⟨k.1, by omega⟩).vec nonPiv[j]!) ∧
              (∀ idx < m * nNonPiv, ((List.range t).foldl (stepJ m) arr0)[idx]! = arr0[idx]!) := by
            intro t; induction t with
            | zero => intro _; exact ⟨hs_m, fun _ h => by omega, fun _ _ => rfl⟩
            | succ t iht =>
              intro ht
              obtain ⟨hs_t, hv_t, ho_t⟩ := iht (by omega)
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              set arr1 := (List.range t).foldl (stepJ m) arr0
              dsimp only [stepJ]; simp only [Array.set!_eq_setIfInBounds]
              refine ⟨by simp [hs_t], fun j hj => ?_, fun idx hidx => ?_⟩
              · have hlt : m * nNonPiv + j < arr1.size := by rw [hs_t]; nlinarith
                rw [getElem!_pos _ _ (by simp [hlt]), Array.getElem_setIfInBounds (hj := hlt)]
                by_cases heq : m * nNonPiv + t = m * nNonPiv + j
                · have htj : t = j := by omega
                  subst htj; simp only [↓reduceIte]; exact hinner_sum m t (by omega) (by omega)
                · simp only [heq, ↓reduceIte]; rw [← getElem!_pos arr1 _ hlt]; exact hv_t j (by omega)
              · have hlt : idx < arr1.size := by rw [hs_t]; nlinarith
                rw [getElem!_pos _ _ (by simp [hlt]), Array.getElem_setIfInBounds (hj := hlt)]
                simp only [show m * nNonPiv + t ≠ idx by omega, ↓reduceIte]
                rw [← getElem!_pos arr1 idx hlt]; exact ho_t idx hidx
          obtain ⟨hs_n, hv_n, ho_n⟩ := hfoldJ nNonPiv le_rfl
          refine ⟨hs_n, fun i hi j hj => ?_⟩
          by_cases him : i < m
          · have hidx : i * nNonPiv + j < m * nNonPiv := by nlinarith
            rw [ho_n _ hidx]; exact hv_m i him j hj
          · have hie : i = m := by omega
            subst hie; exact hv_n j hj
      exact hfoldI r' le_rfl
    have hadj_bd : ∀ idx < r' * nNonPiv, -7000000 ≤ (adjH[idx]!).toInt ∧ (adjH[idx]!).toInt ≤ 7000000 := by
      intro idx hidx
      have hnp_pos : 0 < nNonPiv := by
        by_contra h0
        have hz : nNonPiv = 0 := by omega
        rw [hz, Nat.mul_zero] at hidx
        exact Nat.not_lt_zero _ hidx
      set i := idx / nNonPiv
      set j := idx % nNonPiv
      have hi : i < r' := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
      have hj : j < nNonPiv := Nat.mod_lt idx hnp_pos
      have hidx_eq : idx = i * nNonPiv + j := by rw [mul_comm]; exact (Nat.div_add_mod idx nNonPiv).symm
      rw [hidx_eq, hadj_spec.2 i hi j hj]
      have h1 : ∀ k : Fin r', -(1000000 : ℤ) ≤ (inv[i * r' + k.1]!).toInt * (C.brows ⟨k.1, by omega⟩).vec nonPiv[j]! ∧
          (inv[i * r' + k.1]!).toInt * (C.brows ⟨k.1, by omega⟩).vec nonPiv[j]! ≤ 1000000 := fun k => by
        have hib := hinv_bd (i * r' + k.1) (by have := k.2; nlinarith)
        rcases (C.hvalid ⟨k.1, by omega⟩).1.vec_ternary nonPiv[j]! with h | h | h <;> rw [h] <;> omega
      constructor
      · calc -(7000000 : ℤ) ≤ -((r' : ℤ) * 1000000) := by omega
          _ = ∑ _k : Fin r', (-1000000 : ℤ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun k _ => (h1 k).1
      · calc _ ≤ ∑ _k : Fin r', (1000000 : ℤ) := Finset.sum_le_sum fun k _ => (h1 k).2
          _ = (r' : ℤ) * 1000000 := by simp
          _ ≤ 7000000 := by omega
    -- Exact `rieszTerm` specification
    let rieszTerm (wt : ℕ) : Int64 :=
      let wi := Int64.ofNat wt
      let shift := UInt64.ofNat (u - wt)
      (2 * (dNum + wi * dDen)) * ((1 : UInt64) <<< shift).toInt64
    have hrt_spec : ∀ wt, 3 ≤ wt → wt ≤ u →
        (rieszTerm wt).toInt = 2 * (dNum.toInt + (wt : ℤ) * dDen.toInt) * (2 ^ (u - wt) : ℤ) ∧
        0 ≤ (rieszTerm wt).toInt ∧ (rieszTerm wt).toInt ≤ 60000000000 := by
      intro wt hwt3 hwtu
      dsimp only [rieszTerm]
      have hwi : (Int64.ofNat wt).toInt = (wt : ℤ) := int64_toInt_ofNat (by omega)
      have hmul1 : (Int64.ofNat wt * dDen).toInt = (wt : ℤ) * dDen.toInt := by
        rw [int64_toInt_mul (by rw [hwi]; nlinarith) (by rw [hwi]; nlinarith), hwi]
      have hadd1 : (dNum + Int64.ofNat wt * dDen).toInt = dNum.toInt + (wt : ℤ) * dDen.toInt := by
        rw [int64_toInt_add (by rw [hmul1]; nlinarith) (by rw [hmul1]; nlinarith), hmul1]
      have h2i : (2 : Int64).toInt = 2 := by decide
      have hmul2 : (2 * (dNum + Int64.ofNat wt * dDen)).toInt = 2 * (dNum.toInt + (wt : ℤ) * dDen.toInt) := by
        rw [int64_toInt_mul (by rw [h2i, hadd1]; nlinarith) (by rw [h2i, hadd1]; nlinarith), h2i, hadd1]
      have hsh : (((1 : UInt64) <<< UInt64.ofNat (u - wt)).toInt64).toInt = (2 ^ (u - wt) : ℤ) :=
        uint64_shl_one_toInt64_toInt (by omega)
      have hpow_le : (2 ^ (u - wt) : ℤ) ≤ 131072 := by
        have : 2 ^ (u - wt) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast this
      have hpow_pos : (1 : ℤ) ≤ 2 ^ (u - wt) := by exact_mod_cast Nat.one_le_two_pow
      have hcoef_bd : 0 ≤ 2 * (dNum.toInt + (wt : ℤ) * dDen.toInt) ∧
          2 * (dNum.toInt + (wt : ℤ) * dDen.toInt) ≤ 440000 := by constructor <;> nlinarith
      have hprod_eq : ((2 * (dNum + Int64.ofNat wt * dDen)) * ((1 : UInt64) <<< UInt64.ofNat (u - wt)).toInt64).toInt =
          2 * (dNum.toInt + (wt : ℤ) * dDen.toInt) * (2 ^ (u - wt) : ℤ) := by
        rw [int64_toInt_mul (by rw [hmul2, hsh]; nlinarith) (by rw [hmul2, hsh]; nlinarith), hmul2, hsh]
      exact ⟨hprod_eq, by rw [hprod_eq]; nlinarith, by rw [hprod_eq]; nlinarith⟩
    -- Exact `checkGreedy` specification
    let checkGreedy (xiPos xiNeg : UInt32) (wt : ℕ) : Bool := Id.run do
      for kRev in [0 : r'] do
        let k := r' - 1 - kRev
        let mut ck : Int64 := 0
        for i in [0 : r'] do
          let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat i
          if (xiPos &&& bit) != 0 then ck := ck + inv[i * r' + k]!
          else if (xiNeg &&& bit) != 0 then ck := ck - inv[i * r' + k]!
        if ck != 0 then
          return wt >= profile[k]!
      return true
    have hck_sum : ∀ (xiP xiN : UInt32) (ξ : Fin r' → ℤ) (k : ℕ), k < r' → ξ ∈ ternaryBox r' → xiMatches xiP xiN ξ →
        (Id.run do
          let mut ck : Int64 := 0
          for i in [0 : r'] do
            let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat i
            if (xiP &&& bit) != 0 then ck := ck + inv[i * r' + k]!
            else if (xiN &&& bit) != 0 then ck := ck - inv[i * r' + k]!
          return ck).toInt = ∑ i : Fin r', ξ i * (inv[i.1 * r' + k]!).toInt := by
      intro xiP xiN ξ k hk hξ_box hmatch
      let stepCk (ck : Int64) (i : ℕ) : Int64 :=
        let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat i
        if (xiP &&& bit) != 0 then ck + inv[i * r' + k]!
        else if (xiN &&& bit) != 0 then ck - inv[i * r' + k]!
        else ck
      have hdo : (Id.run do
          let mut ck : Int64 := 0
          for i in [0 : r'] do
            let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat i
            if (xiP &&& bit) != 0 then ck := ck + inv[i * r' + k]!
            else if (xiN &&& bit) != 0 then ck := ck - inv[i * r' + k]!
          return ck) = (List.range r').foldl stepCk (0 : Int64) := by
        have h1 := forIn_range_foldl 0 r' (0 : Int64) (fun i ck => stepCk ck i)
        simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
        rw [← h1]
        apply congrArg (fun f => Id.run (forIn [0 : r'] (0 : Int64) f))
        funext i ck; dsimp only [stepCk]; split_ifs <;> rfl
      rw [hdo]
      have hfold : ∀ (m : ℕ) (hm : m ≤ r'),
          ((List.range m).foldl stepCk (0 : Int64)).toInt = ∑ i : Fin m, ξ ⟨i.1, by have := i.2; omega⟩ * (inv[i.1 * r' + k]!).toInt ∧
          -((m : ℤ) * 1000000) ≤ ((List.range m).foldl stepCk (0 : Int64)).toInt ∧
          ((List.range m).foldl stepCk (0 : Int64)).toInt ≤ (m : ℤ) * 1000000 := by
        intro m; induction m with
        | zero => intro _; simp [show (0 : Int64).toInt = 0 from rfl]
        | succ m ih =>
          intro hm
          obtain ⟨heq, hlo, hhi⟩ := ih (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hib := hinv_bd (m * r' + k) (by nlinarith)
          have hm7 : m < 7 := by omega
          have hbitP : ((xiP &&& ((1 : UInt32) <<< UInt32.ofNat m)) != 0) = bitAt32 xiP m :=
            uint32_and_one_shl_ne_zero (by omega)
          have hbitN : ((xiN &&& ((1 : UInt32) <<< UInt32.ofNat m)) != 0) = bitAt32 xiN m :=
            uint32_and_one_shl_ne_zero (by omega)
          have hmξ := hmatch.2.2 ⟨m, by omega⟩
          dsimp only [stepCk] at heq hlo hhi ⊢; rw [hbitP, hbitN]
          cases hbp : bitAt32 xiP m <;> cases hbn : bitAt32 xiN m
          · have h0 : ξ ⟨m, by omega⟩ = 0 := by
              have hp0 : ξ ⟨m, by omega⟩ ≠ 1 := by rw [hbp] at hmξ; simpa using hmξ.1
              have hn0 : ξ ⟨m, by omega⟩ ≠ -1 := by rw [hbn] at hmξ; simpa using hmξ.2
              rcases mem_ternaryBox.mp hξ_box ⟨m, by omega⟩ with h | h | h
              · exact (hn0 h).elim
              · exact h
              · exact (hp0 h).elim
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, by omega, by omega⟩
            rw [heq, Fin.sum_univ_castSucc]; dsimp only [Fin.last]; rw [h0, zero_mul, add_zero]; rfl
          · have hm1 : ξ ⟨m, by omega⟩ = -1 := by rw [hbn] at hmξ; simpa using hmξ.2
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [int64_toInt_sub (by omega) (by omega), heq]
            refine ⟨?_, by omega, by omega⟩
            rw [Fin.sum_univ_castSucc]; dsimp only [Fin.last]; rw [hm1]; simp [sub_eq_add_neg]
          · have hp1 : ξ ⟨m, by omega⟩ = 1 := by rw [hbp] at hmξ; simpa using hmξ.1
            simp only [↓reduceIte]
            rw [int64_toInt_add (by omega) (by omega), heq]
            refine ⟨?_, by omega, by omega⟩
            rw [Fin.sum_univ_castSucc]; dsimp only [Fin.last]; rw [hp1, one_mul]; rfl
          · exfalso
            have := congrArg (fun z => bitAt32 z m) hmatch.1
            rw [bitAt32_and, bitAt32_zero, hbp, hbn] at this; simp at this
      exact (hfold r' le_rfl).1
    -- Reconstruct full vector `zOf ξ : Fin a → ℤ` (supported on `0..u-1`) for any `ξ ∈ canonTernBox r'` with `isFullTernZ`!
    let colIdx : Fin u → Sum (Fin r') (Fin nNonPiv) := fun c =>
      if hp : ∃ i : Fin r', pivCols[i.1]! = c.1 then Sum.inl (Classical.choose hp)
      else Sum.inr (Classical.choose (show ∃ j : Fin nNonPiv, nonPiv[j.1]! = c.1 by
        rcases hcov_col c.1 c.2 with ⟨i, hi, heq⟩ | ⟨j, hj, heq⟩
        · exact (hp ⟨⟨i, hi⟩, heq⟩).elim
        · exact ⟨⟨j, hj⟩, heq⟩))
    have hcolIdx_piv : ∀ i : Fin r', colIdx ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩ = Sum.inl i := fun i => by
      dsimp only [colIdx]
      have hex : ∃ m : Fin r', pivCols[m.1]! = pivCols[i.1]! := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      congr 1; exact Fin.ext (hpiv_inj _ (Classical.choose hex).2 _ i.2 (Classical.choose_spec hex))
    have hcolIdx_np : ∀ j : Fin nNonPiv, colIdx ⟨nonPiv[j.1]!, hnp_lt j.1 j.2⟩ = Sum.inr j := fun j => by
      dsimp only [colIdx]
      have hno : ¬ ∃ i : Fin r', pivCols[i.1]! = nonPiv[j.1]! := fun ⟨i, hi⟩ => hdisj_col i.1 i.2 j.1 j.2 hi
      simp only [hno, ↓reduceDIte]
      have hex : ∃ j' : Fin nNonPiv, nonPiv[j'.1]! = nonPiv[j.1]! := ⟨j, rfl⟩
      congr 1; exact Fin.ext (hnp_inj _ (Classical.choose hex).2 _ j.2 (Classical.choose_spec hex))
    let zOf (ξ : Fin r' → ℤ) (c : Fin a) : ℤ :=
      if hc : c.1 < u then
        match colIdx ⟨c.1, hc⟩ with
        | Sum.inl i => ξ i
        | Sum.inr j => adjValZ nNonPiv adjH ξ j.1 / dAbs.toInt
      else 0
    have hzOf_piv : ∀ ξ (i : Fin r'), zOf ξ ⟨pivCols[i.1]!, by have := hpiv_lt i.1 i.2; omega⟩ = ξ i := fun ξ i => by
      simp [zOf, hpiv_lt i.1 i.2, hcolIdx_piv i]
    have hzOf_np : ∀ ξ (j : Fin nNonPiv), zOf ξ ⟨nonPiv[j.1]!, by have := hnp_lt j.1 j.2; omega⟩ = adjValZ nNonPiv adjH ξ j.1 / dAbs.toInt := fun ξ j => by
      simp [zOf, hnp_lt j.1 j.2, hcolIdx_np j]
    -- Key algebraic identity: `∑ k, (∑ i, ξ i * inv[i, k]) * H[k, c] = dAbs * zOf ξ c`!
    have hzOf_span : ∀ ξ, isFullTernZ nNonPiv adjH dAbs ξ →
        let coeff : Fin r' → ℤ := fun k => ∑ i : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt
        (∀ c : Fin a, ∑ k : Fin r', coeff k * (C.brows ⟨k.1, by omega⟩).vec c.1 = dAbs.toInt * zOf ξ c) ∧
        (∀ c : Fin a, (ξ ∈ canonTernBox r') → zOf ξ c = -1 ∨ zOf ξ c = 0 ∨ zOf ξ c = 1) ∧
        (l1Weight (zOf ξ) = fullWtZ nNonPiv adjH ξ) := by
      intro ξ hft coeff
      have hnp_mul : ∀ j : Fin nNonPiv, dAbs.toInt * (adjValZ nNonPiv adjH ξ j.1 / dAbs.toInt) = adjValZ nNonPiv adjH ξ j.1 := fun j => by
        rcases hft j.1 j.2 with h0 | hp | hm
        · rw [h0]; simp
        · rw [hp, Int.ediv_self (by omega), mul_one]
        · rw [hm, Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self (by omega), mul_neg_one]
      have hspan : ∀ c : Fin a, ∑ k : Fin r', coeff k * (C.brows ⟨k.1, by omega⟩).vec c.1 = dAbs.toInt * zOf ξ c := by
        intro c
        by_cases hcu : c.1 < u
        · rcases hcov_col c.1 hcu with ⟨m, hm, hcm⟩ | ⟨j, hj, hcj⟩
          · have hce : c = ⟨pivCols[m]!, by have := hpiv_lt m hm; omega⟩ := Fin.ext hcm.symm
            rw [hce, hzOf_piv ξ ⟨m, hm⟩]
            dsimp only [coeff]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            have hrow : ∀ i : Fin r', ∑ k : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt * (C.brows ⟨k.1, by omega⟩).vec pivCols[m]! =
                if i = ⟨m, hm⟩ then dAbs.toInt * ξ ⟨m, hm⟩ else 0 := fun i => by
              have hmul_eq : ∑ k : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt * (C.brows ⟨k.1, by omega⟩).vec pivCols[m]! =
                  ξ i * ∑ k : Fin r', (inv[i.1 * r' + k.1]!).toInt * (rows[k.1]!).vec pivCols[m]! := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hrows_eq k]; ring
              rw [hmul_eq, hinv_mul i.1 i.2 m hm]
              by_cases hij : i = ⟨m, hm⟩
              · subst hij; simp [mul_comm]
              · have hne : i.1 ≠ m := fun h => hij (Fin.ext h); simp [hij, hne]
            simp_rw [hrow]; simp
          · have hce : c = ⟨nonPiv[j]!, by have := hnp_lt j hj; omega⟩ := Fin.ext hcj.symm
            rw [hce, hzOf_np ξ ⟨j, hj⟩, hnp_mul ⟨j, hj⟩]
            dsimp only [coeff, adjValZ]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hadj_spec.2 i.1 i.2 j hj, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        · simp only [zOf, hcu, ↓reduceDIte, mul_zero]
          exact Finset.sum_eq_zero fun k _ => by rw [hhi_u k c.1 (by omega), mul_zero]
      have htern : ∀ c : Fin a, ξ ∈ canonTernBox r' → zOf ξ c = -1 ∨ zOf ξ c = 0 ∨ zOf ξ c = 1 := by
        intro c hξ
        have hbox := mem_ternaryBox.mp (Finset.mem_filter.mp hξ).1
        by_cases hcu : c.1 < u
        · rcases hcov_col c.1 hcu with ⟨m, hm, hcm⟩ | ⟨j, hj, hcj⟩
          · rw [show c = ⟨pivCols[m]!, by have := hpiv_lt m hm; omega⟩ from Fin.ext hcm.symm, hzOf_piv ξ ⟨m, hm⟩]; exact hbox ⟨m, hm⟩
          · rw [show c = ⟨nonPiv[j]!, by have := hnp_lt j hj; omega⟩ from Fin.ext hcj.symm, hzOf_np ξ ⟨j, hj⟩]
            rcases hft j hj with h0 | hp | hm
            · rw [h0]; simp
            · rw [hp, Int.ediv_self (by omega)]; exact Or.inr (Or.inr rfl)
            · rw [hm, Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self (by omega)]; exact Or.inl rfl
        · simp [zOf, hcu]
      have hwt_eq : l1Weight (zOf ξ) = fullWtZ nNonPiv adjH ξ := by
        unfold l1Weight fullWtZ
        -- Partition `Finset.univ : Finset (Fin a)` into `c.1 < u` (covered by `Spiv ∪ Snp`) and `c.1 ≥ u` (`zOf = 0`)!
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin a => c.1 < u)]
        have hhi0 : ∑ c ∈ Finset.univ.filter (fun c : Fin a => ¬c.1 < u), (zOf ξ c).natAbs = 0 :=
          Finset.sum_eq_zero fun c hc => by simp [zOf, (Finset.mem_filter.mp hc).2]
        rw [hhi0, add_zero]
        let Spiv : Finset (Fin a) := Finset.univ.image fun i : Fin r' => ⟨pivCols[i.1]!, by have := hpiv_lt i.1 i.2; omega⟩
        let Snp : Finset (Fin a) := Finset.univ.image fun j : Fin nNonPiv => ⟨nonPiv[j.1]!, by have := hnp_lt j.1 j.2; omega⟩
        have hdisjS : Disjoint Spiv Snp := by
          rw [Finset.disjoint_left]; intro c h1 h2
          rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
          exact hdisj_col i.1 i.2 j.1 j.2 (congrArg Fin.val hj).symm
        have hunS : Spiv ∪ Snp = Finset.univ.filter (fun c : Fin a => c.1 < u) := by
          ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (h | h)
            · rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩; exact hpiv_lt i.1 i.2
            · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩; exact hnp_lt j.1 j.2
          · intro hcu
            rcases hcov_col c.1 hcu with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
            · exact Or.inl (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext hci⟩)
            · exact Or.inr (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext hcj⟩)
        rw [← hunS, Finset.sum_union hdisjS]
        congr 1
        · dsimp only [Spiv]
          rw [Finset.sum_image (fun i1 _ i2 _ h => Fin.ext (hpiv_inj i1.1 i1.2 i2.1 i2.2 (congrArg Fin.val h)))]
          refine Finset.sum_congr rfl fun i _ => by rw [hzOf_piv]
        · dsimp only [Snp]
          rw [Finset.sum_image (fun j1 _ j2 _ h => Fin.ext (hnp_inj j1.1 j1.2 j2.1 j2.2 (congrArg Fin.val h)))]
          have h1 : ∀ j : Fin nNonPiv, (zOf ξ ⟨nonPiv[j.1]!, by have := hnp_lt j.1 j.2; omega⟩).natAbs =
              if adjValZ nNonPiv adjH ξ j.1 ≠ 0 then 1 else 0 := fun j => by
            rw [hzOf_np]
            rcases hft j.1 j.2 with h0 | hp | hm
            · rw [h0]; simp
            · rw [hp, Int.ediv_self (by omega)]; simp [show dAbs.toInt ≠ 0 by omega]
            · rw [hm, Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self (by omega)]; simp [show -dAbs.toInt ≠ 0 by omega]
          simp_rw [h1, ← Finset.card_filter]
          refine Finset.card_bij (fun j _ => j.1) (fun j hj => by simp at hj ⊢; exact hj)
            (fun _ _ _ _ h => Fin.ext h) (fun j hj => by simp at hj; exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩)
      exact ⟨hspan, htern, hwt_eq⟩
    -- Prove `hcanon_ok`: every full ternary vector `ξ ∈ canonTernBox r'` has `wt ≥ 3`, passes `checkGreedy`, and has bounded `rieszTerm`!
    have hcanon_ok : ∀ ξ ∈ canonTernBox r', isFullTernZ nNonPiv adjH dAbs ξ →
        3 ≤ fullWtZ nNonPiv adjH ξ ∧
        (∀ xp xn, xiMatches xp xn ξ → fullWtZ nNonPiv adjH ξ % 2 = 1 → checkGreedy xp xn (fullWtZ nNonPiv adjH ξ) = true) ∧
        -(60000000000 : ℤ) ≤ (rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt ∧
        (rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt ≤ 60000000000 := by
      intro ξ hξ hft
      obtain ⟨hspan, htern, hwt_eq⟩ := hzOf_span ξ hft
      let zU : Fin a → ℤ := fun c => C.sg c * zOf ξ c
      have hzU_wt : l1Weight zU = fullWtZ nNonPiv adjH ξ := by
        rw [← hwt_eq]; unfold l1Weight; refine Finset.sum_congr rfl fun c _ => ?_
        rcases C.hsg c with hs | hs <;> simp [zU, hs]
      have hzU_mem : zU ∈ ternaryRels (fun c => v (C.S c)) := by
        rw [mem_ternaryRels]
        refine ⟨fun c => ?_, ?_⟩
        · rcases C.hsg c with hs | hs <;> rcases htern c hξ with h | h | h <;> simp [zU, hs, h]
        · have hmul_d : dAbs.toInt * ∑ c : Fin a, zU c * (v (C.S c) : ℤ) = 0 := by
            rw [Finset.mul_sum]
            calc ∑ c : Fin a, dAbs.toInt * (zU c * (v (C.S c) : ℤ))
                = ∑ c : Fin a, (∑ k : Fin r', (∑ i : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt) *
                    (C.brows ⟨k.1, by omega⟩).vec c.1) * (C.sg c * (v (C.S c) : ℤ)) := by
                  refine Finset.sum_congr rfl fun c _ => by rw [hspan c]; dsimp only [zU]; ring
              _ = ∑ k : Fin r', (∑ i : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt) *
                    ∑ c : Fin a, (C.brows ⟨k.1, by omega⟩).vec c.1 * (C.sg c * (v (C.S c) : ℤ)) := by
                  rw [Finset.sum_congr rfl fun c _ => Finset.sum_mul .., Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
              _ = 0 := Finset.sum_eq_zero fun k _ => by rw [C.horth ⟨k.1, by omega⟩, mul_zero]
          exact (mul_eq_zero.mp hmul_d).resolve_left (by omega)
      have hzU_ne : zU ≠ 0 := by
        obtain ⟨i0, _, hi0⟩ := (Finset.mem_filter.mp hξ).2
        intro h0
        have := congrFun h0 ⟨pivCols[i0.1]!, by have := hpiv_lt i0.1 i0.2; omega⟩
        dsimp only [zU, Pi.zero_apply] at this
        rw [hzOf_piv, hi0, mul_one] at this
        rcases C.hsg ⟨pivCols[i0.1]!, by have := hpiv_lt i0.1 i0.2; omega⟩ with hs | hs <;> omega
      have hwt3 : 3 ≤ fullWtZ nNonPiv adjH ξ := by
        rw [← hzU_wt]
        exact l1Weight_ge_three_of_ne_zero (hv_inj.comp C.S.injective) (fun c => hv_pos (C.S c)) hzU_mem hzU_ne
      have hwtu : fullWtZ nNonPiv adjH ξ ≤ u := by
        unfold fullWtZ
        have hbox := mem_ternaryBox.mp (Finset.mem_filter.mp hξ).1
        have h1 : ∑ i : Fin r', (ξ i).natAbs ≤ r' := by
          calc ∑ i : Fin r', (ξ i).natAbs ≤ ∑ _i : Fin r', (1 : ℕ) :=
                Finset.sum_le_sum fun i _ => by rcases hbox i with h | h | h <;> simp [h]
            _ = r' := by simp
        have h2 : ((Finset.range nNonPiv).filter fun j => adjValZ nNonPiv adjH ξ j ≠ 0).card ≤ nNonPiv := by
          calc _ ≤ (Finset.range nNonPiv).card := Finset.card_filter_le _ _
            _ = nNonPiv := Finset.card_range _
        omega
      have hrt := hrt_spec (fullWtZ nNonPiv adjH ξ) hwt3 hwtu
      refine ⟨hwt3, ?_, by omega, hrt.2.2⟩
      -- Prove `checkGreedy xp xn wt = true` when `wt % 2 = 1`!
      intro xp xn hmatch hodd
      have hodd_zU : Odd (l1Weight zU) := by rw [hzU_wt]; exact Nat.odd_iff.mpr hodd
      let coeff : Fin r' → ℤ := fun k => ∑ i : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt
      -- `checkGreedy` scans `k = r' - 1 - kRev` downward and stops at the first `k` with `coeff k ≠ 0`!
      have hgr_k : ∀ k : Fin r', coeff k ≠ 0 → (∀ m : Fin r', k.1 < m.1 → coeff m = 0) →
          profile[k.1]! ≤ fullWtZ nNonPiv adjH ξ := by
        intro k hk_ne hhi_zero
        rw [hprof k, ← hzU_wt]
        -- `vecQ zU = ∑_{j ≤ k} (coeff j / dAbs) • vecQ (hU j)` with `coeff k ≠ 0`, so `vecQ zU ∉ span(hU 0..k-1)`!
        let hU : Fin r → Fin a → ℤ := fun m c => C.sg c * (C.brows m).vec c.1
        have hnot_span : vecQ zU ∉ Submodule.span ℚ (Set.range fun j : Fin k.1 => vecQ (hU ⟨j.1, by omega⟩)) := by
          intro hmem
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          rcases hmem with ⟨β, hβ⟩
          have hzU_eq : vecQ zU = ∑ m : Fin r', ((coeff m : ℚ) / (dAbs.toInt : ℚ)) • vecQ (hU ⟨m.1, by omega⟩) := by
            funext c
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, hU, zU]
            have hsc := congrArg (fun z : ℤ => (z : ℚ)) (hspan c)
            push_cast at hsc
            have hds : (dAbs.toInt : ℚ) ≠ 0 := by exact_mod_cast (by omega : dAbs.toInt ≠ 0)
            simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
            rw [eq_div_iff hds]
            calc ((C.sg c * zOf ξ c : ℤ) : ℚ) * (dAbs.toInt : ℚ)
                = (C.sg c : ℚ) * ((dAbs.toInt : ℚ) * (zOf ξ c : ℚ)) := by push_cast; ring
              _ = (C.sg c : ℚ) * ∑ m : Fin r', (coeff m : ℚ) * ((C.brows ⟨m.1, by omega⟩).vec c.1 : ℚ) := by
                  dsimp only [coeff]; push_cast; rw [← hsc]
              _ = ∑ m : Fin r', (coeff m : ℚ) * ((C.sg c * (C.brows ⟨m.1, by omega⟩).vec c.1 : ℤ) : ℚ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by push_cast; ring
          let γ : Fin r → ℚ := fun m =>
            (if hm : m.1 < r' then (coeff ⟨m.1, hm⟩ : ℚ) / (dAbs.toInt : ℚ) else 0) -
            (if hk' : m.1 < k.1 then β ⟨m.1, hk'⟩ else 0)
          have hlin0 : ∑ m : Fin r, γ m • vecQ (hU m) = 0 := by
            have h1 : ∑ m : Fin r, (if hm : m.1 < r' then (coeff ⟨m.1, hm⟩ : ℚ) / (dAbs.toInt : ℚ) else 0) • vecQ (hU m) = vecQ zU := by
              rw [hzU_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin r => m.1 < r')]
              have h0 : ∑ m ∈ Finset.univ.filter (fun m : Fin r => ¬m.1 < r'),
                  (if hm : m.1 < r' then (coeff ⟨m.1, hm⟩ : ℚ) / (dAbs.toInt : ℚ) else 0) • vecQ (hU m) = 0 :=
                Finset.sum_eq_zero fun m hm => by simp [(Finset.mem_filter.mp hm).2]
              rw [h0, add_zero]
              symm; refine Finset.sum_bij (fun m _ => ⟨m.1, by omega⟩) (fun m _ => by simp [m.2])
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun m hm => ⟨⟨m.1, by simp at hm; exact hm⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun m _ => by simp [m.2])
            have h2 : ∑ m : Fin r, (if hk' : m.1 < k.1 then β ⟨m.1, hk'⟩ else 0) • vecQ (hU m) = vecQ zU := by
              rw [← hβ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin r => m.1 < k.1)]
              have h0 : ∑ m ∈ Finset.univ.filter (fun m : Fin r => ¬m.1 < k.1),
                  (if hk' : m.1 < k.1 then β ⟨m.1, hk'⟩ else 0) • vecQ (hU m) = 0 :=
                Finset.sum_eq_zero fun m hm => by simp [(Finset.mem_filter.mp hm).2]
              rw [h0, add_zero]
              symm; refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun j _ => by simp [j.2])
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun m hm => ⟨⟨m.1, by simp at hm; exact hm⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun j _ => by simp [j.2])
            calc ∑ m : Fin r, γ m • vecQ (hU m)
                = (∑ m : Fin r, (if hm : m.1 < r' then (coeff ⟨m.1, hm⟩ : ℚ) / (dAbs.toInt : ℚ) else 0) • vecQ (hU m)) -
                  (∑ m : Fin r, (if hk' : m.1 < k.1 then β ⟨m.1, hk'⟩ else 0) • vecQ (hU m)) := by
                    simp only [γ, sub_smul, Finset.sum_sub_distrib]
              _ = vecQ zU - vecQ zU := by rw [h1, h2]
              _ = 0 := sub_self _
          have hγ0 := Fintype.linearIndependent_iff.mp C.hgreedy_unsign.2.1 γ hlin0 ⟨k.1, by omega⟩
          simp only [γ, k.2, ↓reduceDIte, lt_irrefl, sub_zero] at hγ0
          have hds : (dAbs.toInt : ℚ) ≠ 0 := by exact_mod_cast (by omega : dAbs.toInt ≠ 0)
          have : (coeff k : ℚ) = 0 := (div_eq_zero_iff.mp hγ0).resolve_right hds
          exact hk_ne (by exact_mod_cast this)
        have hgr := C.hgreedy_unsign.2.2.2 ⟨k.1, by omega⟩ zU (Finset.mem_filter.mpr ⟨hzU_mem, hodd_zU⟩) hnot_span
        have hwt_k : l1Weight (hU ⟨k.1, by omega⟩) = l1Weight (h ⟨k.1, by omega⟩) := by
          rw [← (C.hvalid ⟨k.1, by omega⟩).2, (C.hvalid ⟨k.1, by omega⟩).1.wt_eq_sum_natAbs]
          unfold l1Weight; refine Finset.sum_congr rfl fun c _ => ?_
          rcases C.hsg c with hs | hs <;> simp [hU, hs]
        rwa [← hwt_k]
      -- Unfold `checkGreedy` using `Std.Legacy.Range.forIn_eq_forIn_range'`!
      dsimp only [checkGreedy, Id.run, pure, bind]
      let ckOf (k : ℕ) : Int64 :=
        forIn (m := Id) [0 : r'] (0 : Int64) fun i ck =>
          if (xp &&& ((1 : UInt32) <<< UInt32.ofNat i) != 0) = true then ForInStep.yield (ck + inv[i * r' + k]!)
          else if (xn &&& ((1 : UInt32) <<< UInt32.ofNat i) != 0) = true then ForInStep.yield (ck - inv[i * r' + k]!)
          else ForInStep.yield ck
      let stepGr (kRev : ℕ) (_ : Option Bool × Unit) : Id (ForInStep (Option Bool × Unit)) :=
        let k := r' - 1 - kRev
        if (ckOf k != 0) = true then ForInStep.done (some (decide (fullWtZ nNonPiv adjH ξ ≥ profile[k]!)), ())
        else ForInStep.yield (none, ())
      have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([0 : r'] : Std.Legacy.Range)
        ((none : Option Bool), ()) stepGr
      have hr_rng : ([0 : r'] : Std.Legacy.Range).start = 0 ∧ ([0 : r'] : Std.Legacy.Range).size = r' ∧
          ([0 : r'] : Std.Legacy.Range).step = 1 := by simp [Std.Legacy.Range.size]
      rw [hr_rng.1, hr_rng.2.1, hr_rng.2.2, List.range'_eq_map_range] at hrew
      simp only [Nat.zero_add, List.map_id'] at hrew
      -- Direct induction on `d` for `List.range' start d 1` (`start + d = r'`)!
      have hrange_gr : ∀ (d start : ℕ), start + d = r' →
          (∀ j : Fin r', r' - start ≤ j.1 → coeff j = 0) →
          (forIn (m := Id) (List.range' start d 1) ((none : Option Bool), ()) stepGr).run.1 = none ∨
          (forIn (m := Id) (List.range' start d 1) ((none : Option Bool), ()) stepGr).run.1 = some true := by
        intro d; induction d with
        | zero => intro _ _ _; exact Or.inl rfl
        | succ d ih =>
          intro start hsd hhi_z
          rw [List.range'_succ]
          have hcons_gr : (forIn (m := Id) (start :: List.range' (start + 1) d 1) ((none : Option Bool), ()) stepGr).run.1 =
              match stepGr start (none, ()) with
              | ForInStep.done st => st.1
              | ForInStep.yield st => (forIn (m := Id) (List.range' (start + 1) d 1) st stepGr).run.1 := by
            rw [List.forIn_cons]; cases stepGr start (none, ()) <;> rfl
          rw [hcons_gr]
          dsimp only [stepGr]
          set k := r' - 1 - start
          have hk_lt : k < r' := by omega
          have hck_eq : (ckOf k).toInt = coeff ⟨k, hk_lt⟩ :=
            hck_sum xp xn ξ k hk_lt (Finset.mem_filter.mp hξ).1 hmatch
          by_cases hnz : (ckOf k != 0) = true
          · simp only [hnz, ↓reduceIte]
            have hck_ne : coeff ⟨k, hk_lt⟩ ≠ 0 := by
              rw [← hck_eq]; intro h0; rw [bne_iff_ne] at hnz; exact hnz (int64_toInt_inj h0)
            have hge := hgr_k ⟨k, hk_lt⟩ hck_ne (fun m hm => hhi_z m (by dsimp only [k] at hm; have := m.2; omega))
            exact Or.inr (by simp [hge])
          · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
            have hck0 : coeff ⟨k, hk_lt⟩ = 0 := by
              rw [← hck_eq]; simp only [bne_iff_ne, not_not] at hnz; rw [hnz]; rfl
            exact ih (start + 1) (by omega) fun j hj => by
              by_cases hjk : j.1 = k
              · exact (Fin.ext hjk.symm : ⟨k, hk_lt⟩ = j) ▸ hck0
              · exact hhi_z j (by dsimp only [k] at hjk; have := j.2; omega)
      have hres := hrange_gr r' 0 (by omega) (fun j hj => by have := j.2; omega)
      rw [List.range'_eq_map_range] at hres
      simp only [Nat.zero_add, List.map_id'] at hres
      have hrew' : (forIn (m := Id) [0 : r'] ((none : Option Bool), ()) stepGr) =
          (forIn (m := Id) (List.range r') ((none : Option Bool), ()) stepGr) := hrew
      dsimp only [stepGr, ckOf] at hrew'
      rw [hrew']
      have hres' : (forIn (m := Id) (List.range r') ((none : Option Bool), ()) stepGr).1 = none ∨
          (forIn (m := Id) (List.range r') ((none : Option Bool), ()) stepGr).1 = some true := hres
      dsimp only [stepGr, ckOf] at hres'
      rcases hres' with h | h <;> rw [h]
    -- Now prove the Riesz inequality `∑_{ξ ∈ canonTernBox r'} signedRieszZ > rieszRhs` when `checkRiesz = true`!
    let rieszRhs : Int64 := dNum * ((1 : UInt64) <<< UInt64.ofNat u).toInt64
    have hriesz_gt : checkRiesz = true →
        rieszRhs.toInt < ∑ ξ ∈ canonTernBox r', signedRieszZ nNonPiv adjH dAbs rieszTerm ξ := by
      intro hcr
      obtain ⟨hr'eq, hueq⟩ := hcr_full hcr
      rw [eq_comm] at hueq
      subst hr'eq; subst hueq
      have hrhs_eq : rieszRhs.toInt = dNum.toInt * (2 ^ a : ℤ) := by
        dsimp only [rieszRhs]
        have hsh := uint64_shl_one_toInt64_toInt ha20
        have hpow_le : (2 ^ a : ℤ) ≤ 1048576 := by
          have : 2 ^ a ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) ha20; exact_mod_cast this
        have hpow_nn : (0 : ℤ) ≤ 2 ^ a := by positivity
        rw [int64_toInt_mul (by rw [hsh]; nlinarith) (by rw [hsh]; nlinarith), hsh]
      rw [hrhs_eq]
      -- Pull `H_piv` right-inverse `H_piv * inv = dAbs * I` over `ℚ` to establish bijection on `T_span \ {0}`!
      let HpivQ : Matrix (Fin r') (Fin r') ℚ := Matrix.of fun k j => ((C.brows k).vec pivCols[j.1]! : ℚ)
      let InvQ : Matrix (Fin r') (Fin r') ℚ := Matrix.of fun i k => ((inv[i.1 * r' + k.1]!).toInt : ℚ)
      have hdsQ : (dAbs.toInt : ℚ) ≠ 0 := by exact_mod_cast (by omega : dAbs.toInt ≠ 0)
      have hleft_inv : ((dAbs.toInt : ℚ)⁻¹ • InvQ) * HpivQ = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, InvQ, HpivQ, Matrix.of_apply, Matrix.one_apply]
        have hm := congrArg (fun z : ℤ => (z : ℚ)) (hinv_mul i.1 i.2 j.1 j.2)
        push_cast at hm
        have hsum_eq : ∑ k : Fin r', (dAbs.toInt : ℚ)⁻¹ * ((inv[i.1 * r' + k.1]!).toInt : ℚ) * ((C.brows k).vec pivCols[j.1]! : ℚ) =
            (dAbs.toInt : ℚ)⁻¹ * ∑ k : Fin r', ((inv[i.1 * r' + k.1]!).toInt : ℚ) * ((rows[k.1]!).vec pivCols[j.1]! : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hrows_eq k]; ring
        rw [hsum_eq, hm]
        by_cases hij : i = j
        · subst hij; simp [hdsQ]
        · have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); simp [hij, this]
      have hright_inv : HpivQ * ((dAbs.toInt : ℚ)⁻¹ • InvQ) = 1 := mul_eq_one_comm.mp hleft_inv
      -- Every nonzero `y ∈ ternaryRels vS` in `span(hU)` corresponds to a unique `ξ ∈ canonTernBox r'` (`isFullTernZ`) up to `±1`!
      set vS : Fin a → ℕ := fun c => v (C.S c)
      let hU : Fin r' → Fin a → ℤ := fun k c => C.sg c * (C.brows k).vec c.1
      let Tspan : Finset (Fin a → ℤ) := (ternaryRels vS).filter fun y =>
        y ≠ 0 ∧ vecQ y ∈ Submodule.span ℚ (Set.range fun k : Fin r' => vecQ (hU k))
      let Cfull : Finset (Fin r' → ℤ) := (canonTernBox r').filter fun ξ => isFullTernZ nNonPiv adjH dAbs ξ
      let mapP (ξ : Fin r' → ℤ) : Fin a → ℤ := fun c => C.sg c * zOf ξ c
      let mapN (ξ : Fin r' → ℤ) : Fin a → ℤ := fun c => -(C.sg c * zOf ξ c)
      have hmapP_mem : ∀ ξ ∈ Cfull, mapP ξ ∈ Tspan := fun ξ hξ => by
        obtain ⟨hξc, hft⟩ := Finset.mem_filter.mp hξ
        obtain ⟨hspan, htern, _⟩ := hzOf_span ξ hft
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · rw [mem_ternaryRels]
          refine ⟨fun c => by rcases C.hsg c with hs | hs <;> rcases htern c hξc with h | h | h <;> simp [mapP, hs, h], ?_⟩
          have hmul_d : dAbs.toInt * ∑ c : Fin a, mapP ξ c * (vS c : ℤ) = 0 := by
            rw [Finset.mul_sum]
            calc ∑ c : Fin a, dAbs.toInt * (mapP ξ c * (vS c : ℤ))
                = ∑ c : Fin a, (∑ k : Fin r', (∑ i : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt) *
                    (C.brows k).vec c.1) * (C.sg c * (vS c : ℤ)) :=
                  Finset.sum_congr rfl fun c _ => by rw [hspan c]; dsimp only [mapP]; ring
              _ = ∑ k : Fin r', (∑ i : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt) *
                    ∑ c : Fin a, (C.brows k).vec c.1 * (C.sg c * (vS c : ℤ)) := by
                  rw [Finset.sum_congr rfl fun c _ => Finset.sum_mul .., Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
              _ = 0 := Finset.sum_eq_zero fun k _ => by rw [C.horth k, mul_zero]
          exact (mul_eq_zero.mp hmul_d).resolve_left (by omega)
        · obtain ⟨i0, _, hi0⟩ := (Finset.mem_filter.mp hξc).2
          intro h0; have := congrFun h0 ⟨pivCols[i0.1]!, hpiv_lt i0.1 i0.2⟩
          dsimp only [mapP, Pi.zero_apply] at this; rw [hzOf_piv, hi0, mul_one] at this
          rcases C.hsg ⟨pivCols[i0.1]!, hpiv_lt i0.1 i0.2⟩ with hs | hs <;> omega
        · rw [Submodule.mem_span_range_iff_exists_fun]
          refine ⟨fun k => ((∑ i : Fin r', ξ i * (inv[i.1 * r' + k.1]!).toInt : ℤ) : ℚ) / (dAbs.toInt : ℚ), ?_⟩
          funext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, hU, mapP]
          have hsc := congrArg (fun z : ℤ => (z : ℚ)) (hspan c); push_cast at hsc
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
          rw [div_eq_iff hdsQ]; push_cast
          calc ∑ k : Fin r', (∑ i : Fin r', (ξ i : ℚ) * ((inv[i.1 * r' + k.1]!).toInt : ℚ)) *
                ((C.sg c : ℚ) * ((C.brows k).vec c.1 : ℚ))
              = (C.sg c : ℚ) * ∑ k : Fin r', (∑ i : Fin r', (ξ i : ℚ) * ((inv[i.1 * r' + k.1]!).toInt : ℚ)) *
                ((C.brows k).vec c.1 : ℚ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = (C.sg c : ℚ) * ((dAbs.toInt : ℚ) * (zOf ξ c : ℚ)) := by rw [hsc]
            _ = (C.sg c : ℚ) * (zOf ξ c : ℚ) * (dAbs.toInt : ℚ) := by ring
      have hmapN_mem : ∀ ξ ∈ Cfull, mapN ξ ∈ Tspan := fun ξ hξ => by
        have hp := hmapP_mem ξ hξ; rw [Finset.mem_filter] at hp ⊢
        refine ⟨?_, fun h0 => hp.2.1 (funext fun c => neg_eq_zero.mp (congrFun h0 c)), ?_⟩
        · rw [mem_ternaryRels] at hp ⊢
          refine ⟨fun c => by rcases hp.1.1 c with h | h | h <;> simp [mapN, mapP, h], ?_⟩
          calc ∑ c : Fin a, mapN ξ c * (vS c : ℤ) = -(∑ c : Fin a, mapP ξ c * (vS c : ℤ)) := by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ => by dsimp only [mapN, mapP]; ring
            _ = 0 := by rw [hp.1.2, neg_zero]
        · have : vecQ (mapN ξ) = -vecQ (mapP ξ) := by funext c; simp [vecQ, mapN, mapP]
          rw [this]; exact Submodule.neg_mem _ hp.2.2
      have hmapP_inj : Set.InjOn mapP Cfull := fun ξ1 _ ξ2 _ heq => by
        funext i; have hc := congrFun heq ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩
        dsimp only [mapP] at hc; rw [hzOf_piv, hzOf_piv] at hc
        rcases C.hsg ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩ with hs | hs <;> simp [hs] at hc <;> exact hc
      have hmapN_inj : Set.InjOn mapN Cfull := fun ξ1 _ ξ2 _ heq => by
        funext i; have hc := congrFun heq ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩
        dsimp only [mapN] at hc; rw [hzOf_piv, hzOf_piv] at hc
        rcases C.hsg ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩ with hs | hs <;> simp [hs] at hc <;> exact hc
      have hdisj_PN : Disjoint (Cfull.image mapP) (Cfull.image mapN) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        rcases Finset.mem_image.mp h1 with ⟨ξ1, hξ1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨ξ2, hξ2, heq⟩
        have hξ1_eq : ξ1 = fun i => -ξ2 i := by
          funext i; have hc := congrFun heq ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩
          dsimp only [mapN, mapP] at hc; rw [hzOf_piv, hzOf_piv] at hc
          rcases C.hsg ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩ with hs | hs <;> simp [hs] at hc <;> omega
        obtain ⟨i1, hlt1, hi1⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hξ1).1).2
        obtain ⟨i2, hlt2, hi2⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hξ2).1).2
        by_cases h12 : i1.1 < i2.1
        · have := hlt2 i1 h12; have := congrFun hξ1_eq i1; omega
        · by_cases h21 : i2.1 < i1.1
          · have := hlt1 i2 h21; have := congrFun hξ1_eq i2; omega
          · have : i1 = i2 := Fin.ext (by omega); subst this; have := congrFun hξ1_eq i1; omega
      have hcover_Tspan : Cfull.image mapP ∪ Cfull.image mapN = Tspan := by
        apply Finset.Subset.antisymm
        · exact Finset.union_subset (Finset.image_subset_iff.mpr hmapP_mem) (Finset.image_subset_iff.mpr hmapN_mem)
        · intro y hy
          obtain ⟨hy_rel, hy_ne, hy_sp⟩ := Finset.mem_filter.mp hy
          rw [Submodule.mem_span_range_iff_exists_fun] at hy_sp
          rcases hy_sp with ⟨α, hα⟩
          let z : Fin a → ℤ := fun c => C.sg c * y c
          have hz_eq : ∀ c : Fin a, (z c : ℚ) = ∑ k : Fin r', α k * ((C.brows k).vec c.1 : ℚ) := fun c => by
            have hc := congrFun hα c
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, hU] at hc
            have hmul := congrArg (fun q : ℚ => (C.sg c : ℚ) * q) hc
            rw [Finset.mul_sum] at hmul
            have hL : (C.sg c : ℚ) * (y c : ℚ) = (z c : ℚ) := by simp [z]
            rw [← hL, ← hmul]; refine Finset.sum_congr rfl fun k _ => ?_
            rcases C.hsg c with hs | hs <;> simp [hs]
          let ξy : Fin r' → ℤ := fun i => z ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩
          -- Using `hright_inv`, `α k = (dAbs⁻¹) * ∑ i, ξy i * inv[i, k]`!
          have hα_eq : ∀ k : Fin r', α k = (dAbs.toInt : ℚ)⁻¹ * ∑ i : Fin r', (ξy i : ℚ) * ((inv[i.1 * r' + k.1]!).toInt : ℚ) := fun k => by
            calc α k = ∑ m : Fin r', α m * (1 : Matrix (Fin r') (Fin r') ℚ) m k := by simp [Matrix.one_apply]
              _ = ∑ m : Fin r', α m * (HpivQ * ((dAbs.toInt : ℚ)⁻¹ • InvQ)) m k := by rw [hright_inv]
              _ = ∑ m : Fin r', α m * ∑ i : Fin r', ((C.brows m).vec pivCols[i.1]! : ℚ) *
                    ((dAbs.toInt : ℚ)⁻¹ * ((inv[i.1 * r' + k.1]!).toInt : ℚ)) := by
                  simp [Matrix.mul_apply, HpivQ, InvQ]
              _ = (dAbs.toInt : ℚ)⁻¹ * ∑ i : Fin r', (∑ m : Fin r', α m * ((C.brows m).vec pivCols[i.1]! : ℚ)) *
                    ((inv[i.1 * r' + k.1]!).toInt : ℚ) := by
                  rw [Finset.sum_congr rfl fun m _ => Finset.mul_sum .., Finset.sum_comm, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by
                    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
              _ = (dAbs.toInt : ℚ)⁻¹ * ∑ i : Fin r', (ξy i : ℚ) * ((inv[i.1 * r' + k.1]!).toInt : ℚ) := by
                  congr 1; refine Finset.sum_congr rfl fun i _ => by rw [← hz_eq ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩]
          have hnp_eq : ∀ j : Fin nNonPiv, adjValZ nNonPiv adjH ξy j.1 = dAbs.toInt * z ⟨nonPiv[j.1]!, hnp_lt j.1 j.2⟩ := fun j => by
            have hQ : (adjValZ nNonPiv adjH ξy j.1 : ℚ) = (dAbs.toInt : ℚ) * (z ⟨nonPiv[j.1]!, hnp_lt j.1 j.2⟩ : ℚ) := by
              rw [hz_eq ⟨nonPiv[j.1]!, hnp_lt j.1 j.2⟩]
              simp_rw [hα_eq, adjValZ]; push_cast
              rw [Finset.mul_sum]
              calc ∑ i : Fin r', (ξy i : ℚ) * ((adjH[i.1 * nNonPiv + j.1]!).toInt : ℚ)
                  = ∑ i : Fin r', (ξy i : ℚ) * ∑ k : Fin r', ((inv[i.1 * r' + k.1]!).toInt : ℚ) *
                      ((C.brows k).vec nonPiv[j.1]! : ℚ) := by
                    refine Finset.sum_congr rfl fun i _ => by rw [hadj_spec.2 i.1 i.2 j.1 j.2]; push_cast; rfl
                _ = ∑ k : Fin r', (dAbs.toInt : ℚ) * ((dAbs.toInt : ℚ)⁻¹ *
                      (∑ i : Fin r', (ξy i : ℚ) * ((inv[i.1 * r' + k.1]!).toInt : ℚ)) * ((C.brows k).vec nonPiv[j.1]! : ℚ)) := by
                    rw [Finset.sum_congr rfl fun i _ => Finset.mul_sum .., Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => by
                      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hdsQ, one_mul, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ => by ring
            exact_mod_cast hQ
          have hξy_ne : ξy ≠ 0 := by
            intro h0; apply hy_ne; funext c
            have hα0 : ∀ k, α k = 0 := fun k => by rw [hα_eq k]; simp [h0]
            have hz0Q : (z c : ℚ) = 0 := by rw [hz_eq c]; simp [hα0]
            have hz0 : C.sg c * y c = 0 := by exact_mod_cast hz0Q
            rcases C.hsg c with hs | hs <;> simp [hs] at hz0 <;> exact hz0
          have hξy_box : ξy ∈ ternaryBox r' := mem_ternaryBox.mpr fun i => by
            rcases C.hsg ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩ with hs | hs <;>
              rcases (mem_ternaryRels.mp hy_rel).1 ⟨pivCols[i.1]!, hpiv_lt i.1 i.2⟩ with h | h | h <;> simp [ξy, z, hs, h]
          have hex_nz : ∃ i : ℕ, ∃ hi : i < r', ξy ⟨i, hi⟩ ≠ 0 := by
            by_contra hall; push Not at hall; exact hξy_ne (funext fun i => hall i.1 i.2)
          set i0 := Nat.find hex_nz
          obtain ⟨hi0, hne0⟩ := Nat.find_spec hex_nz
          have hzero_lt : ∀ j : Fin r', j.1 < i0 → ξy j = 0 := fun j hj => by
            by_contra hne; exact Nat.find_min hex_nz hj ⟨j.2, hne⟩
          have hft_y : isFullTernZ nNonPiv adjH dAbs ξy := fun j hj => by
            rw [hnp_eq ⟨j, hj⟩]
            rcases C.hsg ⟨nonPiv[j]!, hnp_lt j hj⟩ with hs | hs <;>
              rcases (mem_ternaryRels.mp hy_rel).1 ⟨nonPiv[j]!, hnp_lt j hj⟩ with h | h | h <;> simp [z, hs, h]
          have hz_eq_zOf : zOf ξy = z := by
            funext c; rcases hcov_col c.1 c.2 with ⟨m, hm, hcm⟩ | ⟨j, hj, hcj⟩
            · rw [show c = ⟨pivCols[m]!, hpiv_lt m hm⟩ from Fin.ext hcm.symm, hzOf_piv ξy ⟨m, hm⟩]
            · rw [show c = ⟨nonPiv[j]!, hnp_lt j hj⟩ from Fin.ext hcj.symm, hzOf_np ξy ⟨j, hj⟩, hnp_eq ⟨j, hj⟩,
                mul_comm, Int.mul_ediv_cancel _ (by omega)]
          rcases (mem_ternaryBox.mp hξy_box) ⟨i0, hi0⟩ with hm1 | h0 | hp1
          · -- `-ξy ∈ Cfull` and `mapN (-ξy) = y`!
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨fun i => -ξy i, ?_, ?_⟩)
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_ternaryBox.mpr fun i => by
                rcases (mem_ternaryBox.mp hξy_box) i with h | h | h <;> simp [h],
                ⟨⟨i0, hi0⟩, fun j hj => by simp [hzero_lt j hj], by simp [hm1]⟩⟩, fun j hj => ?_⟩
              have hadj_neg : adjValZ nNonPiv adjH (fun i => -ξy i) j = -adjValZ nNonPiv adjH ξy j := by
                unfold adjValZ; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
              rw [hadj_neg]; rcases hft_y j hj with h | h | h <;> simp [h]
            · funext c; dsimp only [mapN]
              have hz_neg : zOf (fun i => -ξy i) c = -zOf ξy c := by
                rcases hcov_col c.1 c.2 with ⟨m, hm, hcm⟩ | ⟨j, hj, hcj⟩
                · rw [show c = ⟨pivCols[m]!, hpiv_lt m hm⟩ from Fin.ext hcm.symm, hzOf_piv _ ⟨m, hm⟩, hzOf_piv ξy ⟨m, hm⟩]
                · rw [show c = ⟨nonPiv[j]!, hnp_lt j hj⟩ from Fin.ext hcj.symm, hzOf_np _ ⟨j, hj⟩, hzOf_np ξy ⟨j, hj⟩]
                  have hadj_neg : adjValZ nNonPiv adjH (fun i => -ξy i) j = -adjValZ nNonPiv adjH ξy j := by
                    unfold adjValZ; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
                  rw [hadj_neg, hnp_eq ⟨j, hj⟩, ← mul_neg, mul_comm, Int.mul_ediv_cancel _ (by omega),
                    mul_comm, Int.mul_ediv_cancel _ (by omega)]
              rw [hz_neg, hz_eq_zOf]; dsimp only [z]
              rcases C.hsg c with hs | hs <;> simp [hs]
          · exact (hne0 h0).elim
          · -- `ξy ∈ Cfull` and `mapP ξy = y`!
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ξy, ?_, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hξy_box, ⟨⟨i0, hi0⟩, hzero_lt, hp1⟩⟩, hft_y⟩
            · funext c; dsimp only [mapP]; rw [hz_eq_zOf]; dsimp only [z]
              rcases C.hsg c with hs | hs <;> simp [hs]
      -- Connect `∑_{ξ ∈ canonTernBox r'} signedRieszZ` to the exact real Riesz sum over `Tspan`!
      let d0 : ℝ := (dNum.toInt : ℝ) / (dDen.toInt : ℝ)
      have hd0_le : d0 ≤ rieszDelta n := hd_le_delta hcr hdNum_lo hdDen_lo
      have hriesz_d0 : d0 <
          (∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)), (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
          (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
        have h1 := C.hriesz_vS
        have hnn := one_add_even_sub_odd_nonneg vS
        have hdiff_nn : 0 ≤ rieszDelta n - d0 := sub_nonneg.mpr hd0_le
        have hsplit : ∀ (δ : ℝ),
            ((∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
             (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) - δ =
            ((∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)), (l1Weight x : ℝ) / (2 : ℝ) ^ l1Weight x) -
             (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (l1Weight x : ℝ) / (2 : ℝ) ^ l1Weight x)) -
            δ * (1 + (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (1 : ℝ) / (2 : ℝ) ^ l1Weight x) -
                     (∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)), (1 : ℝ) / (2 : ℝ) ^ l1Weight x)) := fun δ => by
          have ha : ∀ S : Finset (Fin a → ℤ),
              ∑ x ∈ S, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
              δ * (∑ x ∈ S, (1 : ℝ) / (2 : ℝ) ^ l1Weight x) + ∑ x ∈ S, (l1Weight x : ℝ) / (2 : ℝ) ^ l1Weight x := fun S => by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [ha, ha]; ring
        have hpos_δ := sub_pos.mpr h1
        rw [hsplit (rieszDelta n)] at hpos_δ
        apply sub_pos.mp; rw [hsplit d0]
        nlinarith
      -- Dropping even relations outside `Tspan` ONLY INCREASES the LHS!
      let Ospan : Finset (Fin a → ℤ) := Tspan.filter (fun z => Odd (l1Weight z))
      let Espan : Finset (Fin a → ℤ) := Tspan.filter (fun z => Even (l1Weight z))
      have hO_eq : Ospan = (ternaryRels vS).filter (fun z => Odd (l1Weight z)) := by
        ext z; simp only [Ospan, Tspan, Finset.mem_filter]; constructor
        · rintro ⟨⟨hr, _, _⟩, ho⟩; exact ⟨hr, ho⟩
        · rintro ⟨hr, ho⟩
          have hne : z ≠ 0 := by intro h0; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
          exact ⟨⟨hr, hne, C.hgreedy_unsign.2.2.1 z (Finset.mem_filter.mpr ⟨hr, ho⟩)⟩, ho⟩
      have hE_sub : Espan ⊆ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
        intro z hz; simp only [Espan, Tspan, Finset.mem_filter] at hz ⊢; exact ⟨hz.1.1, hz.1.2.1, hz.2⟩
      have hE_le : (∑ x ∈ Espan, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤
          ∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
        Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun x _ _ =>
          div_nonneg (add_nonneg (div_nonneg (by exact_mod_cast hdNum_lo) (by exact_mod_cast le_of_lt hdDen_lo)) (Nat.cast_nonneg _)) (by positivity)
      have hTspan_gt : d0 <
          ∑ x ∈ Tspan, (if Odd (l1Weight x) then (1 : ℝ) else -1) * ((d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
        have hpart : ∑ x ∈ Tspan, (if Odd (l1Weight x) then (1 : ℝ) else -1) * ((d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
            (∑ x ∈ Ospan, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ Espan, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
          rw [← Finset.sum_filter_add_sum_filter_not Tspan (fun z => Odd (l1Weight z))]
          have h1 : ∑ x ∈ Tspan.filter (fun z => Odd (l1Weight z)),
              (if Odd (l1Weight x) then (1 : ℝ) else -1) * ((d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
              ∑ x ∈ Ospan, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
            Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          have h2 : ∑ x ∈ Tspan.filter (fun z => ¬Odd (l1Weight z)),
              (if Odd (l1Weight x) then (1 : ℝ) else -1) * ((d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
              -(∑ x ∈ Espan, (d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
            have hfeq : Tspan.filter (fun z => ¬Odd (l1Weight z)) = Espan := by
              ext z; simp [Espan, Nat.not_odd_iff_even]
            rw [hfeq, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x hx => by
              have hno : ¬Odd (l1Weight x) := Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hx).2
              simp [hno]
          rw [h1, h2, sub_eq_add_neg]
        rw [hpart, hO_eq]; linarith
      -- Scale by `dDen * 2^a > 0` and push across the 2-to-1 bijection `Cfull → Tspan`!
      have hscale_pos : (0 : ℝ) < (dDen.toInt : ℝ) * (2 : ℝ) ^ a := by
        have : (0 : ℝ) < (dDen.toInt : ℝ) := by exact_mod_cast hdDen_lo
        positivity
      have hR_lt : ((dNum.toInt * (2 ^ a : ℤ) : ℤ) : ℝ) <
          ((∑ ξ ∈ canonTernBox r', signedRieszZ nNonPiv adjH dAbs rieszTerm ξ : ℤ) : ℝ) := by
        have hL_eq : ((dNum.toInt * (2 ^ a : ℤ) : ℤ) : ℝ) = d0 * ((dDen.toInt : ℝ) * (2 : ℝ) ^ a) := by
          dsimp only [d0]; push_cast
          have hden_ne : (dDen.toInt : ℝ) ≠ 0 := by exact_mod_cast (by omega : dDen.toInt ≠ 0)
          field_simp [hden_ne]
        have hR_eq : ((∑ ξ ∈ canonTernBox r', signedRieszZ nNonPiv adjH dAbs rieszTerm ξ : ℤ) : ℝ) =
            ((dDen.toInt : ℝ) * (2 : ℝ) ^ a) *
              ∑ x ∈ Tspan, (if Odd (l1Weight x) then (1 : ℝ) else -1) * ((d0 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
          rw [← hcover_Tspan, Finset.sum_union hdisj_PN, Finset.sum_image (fun x hx y hy h => hmapP_inj hx hy h),
            Finset.sum_image (fun x hx y hy h => hmapN_inj hx hy h)]
          have hsum_cf : ∑ ξ ∈ canonTernBox r', signedRieszZ nNonPiv adjH dAbs rieszTerm ξ =
              ∑ ξ ∈ Cfull, signedRieszZ nNonPiv adjH dAbs rieszTerm ξ := by
            rw [← Finset.sum_filter_add_sum_filter_not (canonTernBox r') (fun ξ => isFullTernZ nNonPiv adjH dAbs ξ)]
            have h0 : ∑ ξ ∈ (canonTernBox r').filter (fun ξ => ¬isFullTernZ nNonPiv adjH dAbs ξ),
                signedRieszZ nNonPiv adjH dAbs rieszTerm ξ = 0 :=
              Finset.sum_eq_zero fun ξ hξ => by simp [signedRieszZ, (Finset.mem_filter.mp hξ).2]
            rw [h0, add_zero]
          rw [hsum_cf, Int.cast_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ξ hξ => ?_
          obtain ⟨hξc, hft⟩ := Finset.mem_filter.mp hξ
          obtain ⟨_, _, hwt_eq⟩ := hzOf_span ξ hft
          have hwtP : l1Weight (mapP ξ) = fullWtZ nNonPiv adjH ξ := by
            rw [← hwt_eq]; unfold l1Weight; refine Finset.sum_congr rfl fun c _ => by
              rcases C.hsg c with hs | hs <;> simp [mapP, hs]
          have hwtN : l1Weight (mapN ξ) = fullWtZ nNonPiv adjH ξ := by
            rw [← hwt_eq]; unfold l1Weight; refine Finset.sum_congr rfl fun c _ => by
              rcases C.hsg c with hs | hs <;> simp [mapN, hs]
          have hwt3 := (hcanon_ok ξ hξc hft).1
          have hwta : fullWtZ nNonPiv adjH ξ ≤ a := by
            rw [← hwtP]; exact l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hmapP_mem ξ hξ)).1).1)
          have hrt := (hrt_spec (fullWtZ nNonPiv adjH ξ) hwt3 hwta).1
          have h2split : (2 : ℝ) ^ a = (2 : ℝ) ^ (a - fullWtZ nNonPiv adjH ξ) * (2 : ℝ) ^ fullWtZ nNonPiv adjH ξ := by
            rw [← pow_add, Nat.sub_add_cancel hwta]
          have hden_ne : (dDen.toInt : ℝ) ≠ 0 := by exact_mod_cast (by omega : dDen.toInt ≠ 0)
          have hpow_ne : (2 : ℝ) ^ fullWtZ nNonPiv adjH ξ ≠ 0 := by positivity
          have hterm_eq : ((rieszTerm (fullWtZ nNonPiv adjH ξ)).toInt : ℝ) =
              2 * (((dDen.toInt : ℝ) * (2 : ℝ) ^ a) * ((d0 + (fullWtZ nNonPiv adjH ξ : ℝ)) / (2 : ℝ) ^ fullWtZ nNonPiv adjH ξ)) := by
            rw [hrt, h2split]; dsimp only [d0]; push_cast; field_simp [hden_ne, hpow_ne]
          rw [hwtP, hwtN]; unfold signedRieszZ
          by_cases hodd : fullWtZ nNonPiv adjH ξ % 2 = 1
          · have ho : Odd (fullWtZ nNonPiv adjH ξ) := Nat.odd_iff.mpr hodd
            simp only [hft, hodd, ho, ↓reduceIte, one_mul, hterm_eq]; ring
          · have hno : ¬Odd (fullWtZ nNonPiv adjH ξ) := by rw [Nat.odd_iff]; exact hodd
            simp only [hft, hodd, hno, ↓reduceIte, Int.cast_neg, hterm_eq]; ring
        rw [hL_eq, hR_eq]
        nlinarith
      exact_mod_cast hR_lt
    -- Dispatch on `nNonPiv == 1`, `2`, `3`, or general!
    have hr'7 : r' ≤ 7 := by omega
    by_cases hnp1 : (nNonPiv == 1) = true
    · have hnp1' : nNonPiv = 1 := beq_iff_eq.mp hnp1
      simp only [hnp1, ↓reduceIte]
      obtain ⟨rOut, hr_eq, hr_toInt⟩ := enum1_spec (r := r') (checkRiesz := checkRiesz) (dAbs := dAbs)
        (adjH := adjH) (rieszTerm := rieszTerm) (checkGreedy := checkGreedy) hr'7 hd_pos hd_le
        (by simpa [hnp1'] using hadj_bd) (by simpa [hnp1'] using hcanon_ok)
      dsimp only [adjH, rieszTerm, checkGreedy, Id.run, pure, bind] at hr_eq
      rw [hr_eq]
      cases checkRiesz
      · rfl
      · simp only [↓reduceIte, decide_eq_true_eq]
        exact Int64.lt_iff_toInt_lt.mpr (by rw [hr_toInt, ← hnp1']; exact hriesz_gt rfl)
    · simp only [hnp1, Bool.false_eq_true, ↓reduceIte]
      by_cases hnp2 : (nNonPiv == 2) = true
      · have hnp2' : nNonPiv = 2 := beq_iff_eq.mp hnp2
        simp only [hnp2, ↓reduceIte]
        obtain ⟨rOut, hr_eq, hr_toInt⟩ := enum2_spec (r := r') (checkRiesz := checkRiesz) (dAbs := dAbs)
          (adjH := adjH) (rieszTerm := rieszTerm) (checkGreedy := checkGreedy) hr'7 hd_pos hd_le
          (by simpa [hnp2'] using hadj_bd) (by simpa [hnp2'] using hcanon_ok)
        dsimp only [adjH, rieszTerm, checkGreedy, Id.run, pure, bind] at hr_eq
        rw [hr_eq]
        cases checkRiesz
        · rfl
        · simp only [↓reduceIte, decide_eq_true_eq]
          exact Int64.lt_iff_toInt_lt.mpr (by rw [hr_toInt, ← hnp2']; exact hriesz_gt rfl)
      · simp only [hnp2, Bool.false_eq_true, ↓reduceIte]
        by_cases hnp3 : (nNonPiv == 3) = true
        · have hnp3' : nNonPiv = 3 := beq_iff_eq.mp hnp3
          simp only [hnp3, ↓reduceIte]
          obtain ⟨rOut, hr_eq, hr_toInt⟩ := enum3_spec (r := r') (checkRiesz := checkRiesz) (dAbs := dAbs)
            (adjH := adjH) (rieszTerm := rieszTerm) (checkGreedy := checkGreedy) hr'7 hd_pos hd_le
            (by simpa [hnp3'] using hadj_bd) (by simpa [hnp3'] using hcanon_ok)
          dsimp only [adjH, rieszTerm, checkGreedy, Id.run, pure, bind] at hr_eq
          rw [hr_eq]
          cases checkRiesz
          · rfl
          · simp only [↓reduceIte, decide_eq_true_eq]
            exact Int64.lt_iff_toInt_lt.mpr (by rw [hr_toInt, ← hnp3']; exact hriesz_gt rfl)
        · simp only [hnp3, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨accOut, rOut, hr_eq, hr_toInt⟩ := enumGen_spec (r := r') (nNonPiv := nNonPiv)
            (checkRiesz := checkRiesz) (dAbs := dAbs) (adjH := adjH) (rieszTerm := rieszTerm)
            (checkGreedy := checkGreedy) hr'7 hd_pos hd_le hadj_bd hcanon_ok
          dsimp only [adjH, rieszTerm, checkGreedy, Id.run, pure, bind] at hr_eq
          rw [hr_eq]
          cases checkRiesz
          · rfl
          · simp only [↓reduceIte, decide_eq_true_eq]
            exact Int64.lt_iff_toInt_lt.mpr (by rw [hr_toInt]; exact hriesz_gt rfl)

/-! ## §5D. Lattice Saturation Checker (`verifySaturationWitness`, `checkSaturationLt`) -/

set_option linter.auxLemma false in
/-- Exact soundness of `verifySaturationWitness`:
If `verifySaturationWitness rows r a detH gMin matM bSat = true`, where `rows[0..r-1] = C.brows`
and `(gramMat (vecR ∘ C.brows)).det = (detH : ℝ)` and `gMin = maxg + 1`, then `maxg ≠ 0` and
there exists a saturated integral basis `b : Fin r → Fin n → ℤ` of `span_ℝ h` orthogonal to `v`
with `(gramMat (vecR ∘ b)).det ≤ (maxg : ℝ)`! -/
theorem verifySaturationWitness_spec {n r a maxg detH : ℕ}
    (ha20 : a ≤ 20)
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {rows : Array BitRow} (hrows_eq : ∀ k : Fin r, rows[k.1]! = C.brows k)
    (hdet_eq : (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det = (detH : ℝ))
    {matM bSat : Array (Array ℤ)}
    (hver : verifySaturationWitness rows r a detH (maxg + 1) matM bSat = true) :
    maxg ≠ 0 ∧
    ∃ b : Fin r → Fin n → ℤ,
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (maxg : ℝ) := by
  unfold verifySaturationWitness at hver
  dsimp only [Id.run, pure, bind] at hver
  by_cases h0 : (decide (maxg + 1 ≤ 1) || matM.size != r || bSat.size != r) = true
  · simp only [h0, ↓reduceIte] at hver; cases hver
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hver
  have hmaxg_ne0 : maxg ≠ 0 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at h0; omega
  -- Loop 1: lower triangularity of `matM` (`∀ i < r, ∀ j, i + 1 ≤ j → j < r → ((matM[i]!)[j]!) = 0`)
  let stepTri (i : ℕ) : ForInStep (Option Bool × Unit) :=
    if (matM[i]!.size != r || bSat[i]!.size != a) = true then ForInStep.done (some false, ())
    else
      Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Unit)))
        (forIn (m := Id) [i + 1 : r] ((none : Option Bool), ()) fun j _ =>
          if (((matM[i]!)[j]!) != 0) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ())).1
        (fun res => ForInStep.done (some res, ()))
        (fun _ => ForInStep.yield (none, ()))
  have hdisp1 := forIn_range_early_dispatch 0 r stepTri
    (fun i => ∀ j, i + 1 ≤ j → j < r → ((matM[i]!)[j]!) = 0) (fun i _ hi => by
      dsimp only [stepTri]
      by_cases hsz : (matM[i]!.size != r || bSat[i]!.size != a) = true
      · exact Or.inr (by simp [hsz])
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
        have hinner := forIn_range_early_dispatch (i + 1) r
          (fun j => if (((matM[i]!)[j]!) != 0) = true then ForInStep.done (some false, ()) else ForInStep.yield (none, ()))
          (fun j => ((matM[i]!)[j]!) = 0) (fun j _ _ => by
            by_cases hnz : (((matM[i]!)[j]!) != 0) = true
            · exact Or.inr (by simp [hnz])
            · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
              exact Or.inl ⟨trivial, by simp only [bne_iff_ne, not_not] at hnz; exact hnz⟩)
        dsimp only at hinner
        rcases hinner with ⟨hnone, hall⟩ | hfalse
        · exact Or.inl ⟨by rw [hnone], hall⟩
        · exact Or.inr (by rw [hfalse]))
  dsimp only [stepTri] at hdisp1
  obtain ⟨htri_none, htri_ok'⟩ := hdisp1.resolve_right (fun hfalse => by rw [hfalse] at hver; cases hver)
  have htri_ok : ∀ i < r, ∀ j, i + 1 ≤ j → j < r → ((matM[i]!)[j]!) = 0 := fun i hi => htri_ok' i (Nat.zero_le i) hi
  rw [htri_none] at hver
  -- Loop 2: `detM = ∏ i : Fin r, ((matM[i.1]!)[i.1]!).natAbs`
  let detM : ℕ := (List.range r).foldl (fun acc i => acc * ((matM[i]!)[i]!).natAbs) 1
  have hdetM_eq : detM = ∏ i : Fin r, ((matM[i.1]!)[i.1]!).natAbs := by
    have hfold : ∀ m ≤ r, ∀ acc, (List.range m).foldl (fun p i => p * ((matM[i]!)[i]!).natAbs) acc =
        acc * ∏ i : Fin m, ((matM[i.1]!)[i.1]!).natAbs := by
      intro m; induction m with
      | zero => intro _ acc; simp
      | succ m ih =>
        intro hm acc; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
          Fin.prod_univ_castSucc, mul_assoc]; rfl
    simpa [detM] using hfold r le_rfl 1
  have hloop2 : (forIn (m := Id) [0 : r] (1 : ℕ) fun i d => ForInStep.yield (d * ((matM[i]!)[i]!).natAbs)) = detM := by
    have h1 := forIn_range_foldl 0 r (1 : ℕ) (fun i d => d * ((matM[i]!)[i]!).natAbs)
    simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1; exact h1
  rw [hloop2] at hver
  have hdetM_gt1 : 1 < detM := by
    by_contra hle; simp [show detM ≤ 1 by omega] at hver
  have hdetH_lt : detH < (maxg + 1) * detM * detM := by
    by_contra hge
    simp only [show ¬(detM ≤ 1) by omega, ↓reduceIte, show detH ≥ (maxg + 1) * detM * detM by omega] at hver
    cases hver
  simp only [show ¬(detM ≤ 1) by omega, show ¬(detH ≥ (maxg + 1) * detM * detM) by omega, ↓reduceIte] at hver
  -- Loop 3: exact matrix product `H = M * B`!
  have hinner_prod : ∀ i c : ℕ,
      (forIn (m := Id) [0 : r] (0 : ℤ) fun k s => ForInStep.yield (s + ((matM[i]!)[k]!) * ((bSat[k]!)[c]!))) =
        ∑ k : Fin r, ((matM[i]!)[k.1]!) * ((bSat[k.1]!)[c]!) := by
    intro i c
    have h1 := forIn_range_foldl 0 r (0 : ℤ) (fun k s => s + ((matM[i]!)[k]!) * ((bSat[k]!)[c]!))
    simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
    change (forIn (m := Id) [0 : r] (0 : ℤ) fun k s => pure (ForInStep.yield (s + ((matM[i]!)[k]!) * ((bSat[k]!)[c]!)))).run = _
    rw [h1]
    have hfold : ∀ m ≤ r, (List.range m).foldl (fun s k => s + ((matM[i]!)[k]!) * ((bSat[k]!)[c]!)) 0 =
        ∑ k : Fin m, ((matM[i]!)[k.1]!) * ((bSat[k.1]!)[c]!) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih => intro hm; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), Fin.sum_univ_castSucc]; rfl
    exact hfold r le_rfl
  have hdisp3 := forIn_range2_early_dispatch r a
    (fun i c =>
      let s : ℤ := forIn (m := Id) [0 : r] (0 : ℤ) fun k s => ForInStep.yield (s + ((matM[i]!)[k]!) * ((bSat[k]!)[c]!))
      if (s != (rows[i]!.entry c).toInt) = true then ForInStep.done (some false, ()) else ForInStep.yield (none, ()))
    (fun i c => ∑ k : Fin r, ((matM[i]!)[k.1]!) * ((bSat[k.1]!)[c]!) = (rows[i]!.entry c).toInt)
    (fun i _ c _ => by
      dsimp only
      rw [hinner_prod i c]
      by_cases hne : (∑ k : Fin r, ((matM[i]!)[k.1]!) * ((bSat[k.1]!)[c]!) != (rows[i]!.entry c).toInt) = true
      · exact Or.inr (by simp [hne])
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact Or.inl ⟨trivial, by simp only [bne_iff_ne, not_not] at hne; exact hne⟩)
  dsimp only at hdisp3
  have hmat_eq : ∀ (i : Fin r) (c : Fin a),
      ∑ k : Fin r, ((matM[i.1]!)[k.1]!) * ((bSat[k.1]!)[c.1]!) = (C.brows i).vec c.1 := by
    rcases hdisp3 with ⟨_, hall⟩ | hfalse
    · intro i c
      rw [hall i.1 i.2 c.1 c.2, hrows_eq i]
      exact FastGenumCore.BitRow.entry_toInt _ (by omega)
    · rw [hfalse] at hver; cases hver
  -- Algebraic proof: `H_mat = M * B_mat`, `det(M) = ∏ M[i,i]`, `det(G(H)) = det(M)^2 * det(G(bS))`!
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => (((matM[i.1]!)[j.1]!) : ℝ)
  let bS : Fin r → Fin a → ℤ := fun i c => ((bSat[i.1]!)[c.1]!)
  let Hmat : Matrix (Fin r) (Fin a) ℝ := Matrix.of fun i c => vecR ((C.brows i).vecFin a) c
  let Bmat : Matrix (Fin r) (Fin a) ℝ := Matrix.of fun i c => vecR (bS i) c
  have hM_tri : M.IsLowerTriangular := fun i j hij => by
    simp only [M, Matrix.of_apply]
    have hlt : i.1 < j.1 := hij
    have hz := htri_ok i.1 i.2 j.1 (by omega) j.2
    simp [hz]
  have hM_det : M.det = ∏ i : Fin r, (((matM[i.1]!)[i.1]!) : ℝ) := by
    rw [Matrix.det_of_isLowerTriangular M hM_tri]; rfl
  have hM_det_sq : M.det ^ 2 = (detM : ℝ) ^ 2 := by
    rw [hM_det, hdetM_eq, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (((matM[i.1]!)[i.1]!).natAbs : ℝ) = |(((matM[i.1]!)[i.1]!) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [this, sq_abs]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0; rw [h0] at hM_det_sq
    have hpos : (0 : ℝ) < (detM : ℝ) ^ 2 := by positivity
    linarith
  have hH_eq_MB : Hmat = M * Bmat := by
    ext i c
    simp only [Hmat, M, Bmat, Matrix.mul_apply, Matrix.of_apply, vecR, BitRow.vecFin, bS]
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) (hmat_eq i c)
    push_cast at hcast; exact hcast.symm
  -- `M` is invertible over `ℝ`, so `Bmat = M⁻¹ * Hmat`, hence `bS` spans `span_ℝ brows` and is `LinearIndependent ℝ`!
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
  let Minv : Matrix (Fin r) (Fin r) ℝ := M⁻¹
  have hMinv_mul : Minv * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  have hB_eq : Bmat = Minv * Hmat := by rw [hH_eq_MB, ← Matrix.mul_assoc, hMinv_mul, Matrix.one_mul]
  have hb_span : Submodule.span ℝ (Set.range fun k : Fin r => vecR (bS k)) =
      Submodule.span ℝ (Set.range fun k : Fin r => vecR ((C.brows k).vecFin a)) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have heq : vecR (bS k) = ∑ m : Fin r, Minv k m • vecR ((C.brows m).vecFin a) := by
        funext c
        have hc := congrFun (congrFun hB_eq k) c
        simpa [Bmat, Hmat, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
      change vecR (bS k) ∈ _; rw [heq]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have heq : vecR ((C.brows k).vecFin a) = ∑ m : Fin r, M k m • vecR (bS m) := by
        funext c
        have hc := congrFun (congrFun hH_eq_MB k) c
        simpa [Bmat, Hmat, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
      change vecR ((C.brows k).vecFin a) ∈ _; rw [heq]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have hb_li : LinearIndependent ℝ (fun k : Fin r => vecR (bS k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hMc : ∑ m : Fin r, (∑ k : Fin r, c k * Minv k m) • vecR ((C.brows m).vecFin a) = 0 := by
      have heq : ∀ k : Fin r, vecR (bS k) = ∑ m : Fin r, Minv k m • vecR ((C.brows m).vecFin a) := fun k => by
        funext j; have hj := congrFun (congrFun hB_eq k) j
        simpa [Bmat, Hmat, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      rw [← hc]
      calc ∑ m : Fin r, (∑ k : Fin r, c k * Minv k m) • vecR ((C.brows m).vecFin a)
          = ∑ m : Fin r, ∑ k : Fin r, (c k * Minv k m) • vecR ((C.brows m).vecFin a) :=
            Finset.sum_congr rfl fun m _ => Finset.sum_smul ..
        _ = ∑ k : Fin r, ∑ m : Fin r, c k • (Minv k m • vecR ((C.brows m).vecFin a)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by rw [mul_smul]
        _ = ∑ k : Fin r, c k • vecR (bS k) := Finset.sum_congr rfl fun k _ => by rw [← Finset.smul_sum, heq k]
    have hcoeff0 := Fintype.linearIndependent_iff.mp C.hliR _ hMc
    -- `(c * Minv) = 0` ⇒ `c = (c * Minv) * M = 0`!
    intro k
    have hvec : (Minvᵀ.mulVec c) = 0 := funext fun m => by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hcoeff0 m
    have hmulM := congrArg (Mᵀ.mulVec) hvec
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMinv_mul, Matrix.transpose_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmulM
    exact congrFun hmulM k
  -- Gram determinant identity: `gramMat(H) = M * gramMat(bS) * Mᵀ`, so `det(G(H)) = det(M)^2 * det(G(bS))`!
  have hgram_mul : gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a)) =
      M * gramMat (fun k : Fin r => vecR (bS k)) * Mᵀ := by
    have hGH : gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a)) = Hmat * Hmatᵀ := by
      ext i j; simp [gramMat, Hmat, Matrix.mul_apply, dotVec]
    have hGB : gramMat (fun k : Fin r => vecR (bS k)) = Bmat * Bmatᵀ := by
      ext i j; simp [gramMat, Bmat, Matrix.mul_apply, dotVec]
    rw [hGH, hGB, hH_eq_MB, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Bmat]
  have hdet_mul : (detH : ℝ) = (detM : ℝ) ^ 2 * (gramMat (fun k : Fin r => vecR (bS k))).det := by
    rw [← hdet_eq, hgram_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rw [← hM_det_sq]; ring
  -- `det(G(bS))` is an exact integer `dB`, and `dB * detM^2 = detH < (maxg + 1) * detM^2`, so `dB ≤ maxg`!
  let GBZ : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => ∑ c : Fin a, bS i c * bS j c
  have hGB_eq : gramMat (fun k : Fin r => vecR (bS k)) = GBZ.map (Int.castRingHom ℝ) := by
    ext i j; simp [gramMat, GBZ, dotVec, vecR]
  have hdB_eq : (gramMat (fun k : Fin r => vecR (bS k))).det = (GBZ.det : ℝ) := by
    rw [hGB_eq]; change ((Int.castRingHom ℝ).mapMatrix GBZ).det = _; rw [← RingHom.map_det]; rfl
  have hdB_le : (gramMat (fun k : Fin r => vecR (bS k))).det ≤ (maxg : ℝ) := by
    rw [hdB_eq] at hdet_mul ⊢
    have hZ : (detH : ℤ) = (detM : ℤ) ^ 2 * GBZ.det := by exact_mod_cast hdet_mul
    have hltZ : (detH : ℤ) < ((maxg + 1 : ℕ) : ℤ) * (detM : ℤ) * (detM : ℤ) := by exact_mod_cast hdetH_lt
    have hdB_lt : GBZ.det < (maxg : ℤ) + 1 := by
      have hposM : (0 : ℤ) < (detM : ℤ) ^ 2 := by positivity
      nlinarith
    have : GBZ.det ≤ (maxg : ℤ) := by omega
    exact_mod_cast this
  obtain ⟨b, hb_li_n, hb_orth, hb_span_n, hb_det⟩ := C.liftBasisBack hb_li hb_span
  exact ⟨hmaxg_ne0, b, hb_li_n, hb_orth, hb_span_n, hb_det ▸ hdB_le⟩

theorem checkSaturationLt_spec {n r a maxg detH : ℕ}
    (ha20 : a ≤ 20)
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {rows : Array BitRow} (hrows_eq : ∀ k : Fin r, rows[k.1]! = C.brows k)
    (hdet_eq : (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det = (detH : ℝ))
    (hchk : checkSaturationLt rows r a detH (maxg + 1) = true) :
    maxg ≠ 0 ∧
    ∃ b : Fin r → Fin n → ℤ,
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (maxg : ℝ) := by
  unfold checkSaturationLt at hchk
  by_cases h1 : maxg + 1 ≤ 1
  · simp [h1] at hchk
  simp only [h1, ↓reduceIte] at hchk
  cases hw : computeSaturationWitness rows r a with
  | none => rw [hw] at hchk; cases hchk
  | some p =>
    rcases p with ⟨matM, bSat⟩
    rw [hw] at hchk
    exact verifySaturationWitness_spec ha20 C hrows_eq hdet_eq hchk

/-! ## §5E. Signed Orbit-SOS Leaf Refutation & `evalLeaf_sound` -/

/-- Signed version of `FastGenumSOS.not_hasLR_of_matchesAnyOrbit` accepting `CanonicalDFSBasis`
(whose column signs `C.sg c ∈ {-1, 1}` compose cleanly with `verifyOrbitMatch`'s `signs`). -/
theorem not_hasLR_of_matchesAnyOrbit_signed {n r a : ℕ}
    (ha20 : a ≤ 20)
    {entries : Array (OrbitMatchKey × String)} {rows : Array BitRow}
    (hcerts : checkEncodedSOSCerts n r a entries = true)
    (hmatch : matchesAnyOrbit rows r a (entries.map Prod.fst) = true)
    {v : Fin n → ℕ} (hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hrows_eq : ∀ k : Fin r, rows[k.1]! = C.brows k) :
    False := by
  obtain ⟨i, hi, hfv⟩ := matchesAnyOrbit_spec hmatch
  have hi_ent : i < entries.size := by simpa using hi
  have hker_eq : (entries.map Prod.fst)[i]!.ker = entries[i]!.1.ker := by
    rw [getElem!_pos _ i hi, Array.getElem_map, getElem!_pos _ i hi_ent]
  rw [hker_eq] at hfv
  obtain ⟨perm, signs, hvm⟩ := findAndVerifyOrbitMatch_spec hfv
  unfold checkEncodedSOSCerts at hcerts
  rw [Array.all_eq_true] at hcerts
  have hcert_i : checkEncodedSOSCert n r a entries[i]!.1.ker entries[i]!.2 = true := by
    have h := hcerts i hi_ent; rw [getElem!_pos entries i hi_ent]; exact h
  obtain ⟨σ, sg0, hσ, hsg0, hker_pos, horth_ker0⟩ := verifyOrbitMatch_spec hvm
  -- Compose `C.S` with `σ.symm` and `C.sg` with `sg0`!
  let S : Fin a ↪ Fin n := σ.symm.toEmbedding.trans C.S
  let sg' : Fin a → ℤ := fun c' => sg0 (σ.symm c') * C.sg (σ.symm c')
  have hsg' : ∀ c', sg' c' = 1 ∨ sg' c' = -1 := fun c' => by
    rcases (hsg0 (σ.symm c')).2 with h1 | h1 <;> rcases C.hsg (σ.symm c') with h2 | h2 <;> simp [sg', h1, h2]
  let H : Fin r → Fin a → ℚ := fun k c' =>
    (sg0 (σ.symm c') : ℚ) * ((C.brows k).vec (σ.symm c').1 : ℚ)
  have hrows_entry : ∀ (k : Fin r) (c : Fin a), (rows[k.1]!.entry c.1).toInt = (C.brows k).vec c.1 := fun k c => by
    rw [hrows_eq k]; exact FastGenumCore.BitRow.entry_toInt _ (by omega)
  have hH_li : LinearIndependent ℚ H := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    refine Fintype.linearIndependent_iff.mp C.hliQ α (funext fun c => ?_)
    have hc := congrFun hα (σ c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, H, Equiv.symm_apply_apply, Pi.zero_apply] at hc
    have hfact : (sg0 c : ℚ) * ∑ k : Fin r, α k * vecQ ((C.brows k).vecFin a) c = 0 := by
      rw [Finset.mul_sum, ← hc]; refine Finset.sum_congr rfl fun k _ => by simp [vecQ, BitRow.vecFin]; ring
    have hsne : (sg0 c : ℚ) ≠ 0 := by rcases (hsg0 c).2 with hs | hs <;> simp [hs]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (mul_eq_zero.mp hfact).resolve_left hsne
  have hker_sz : entries[i]!.1.ker.size = a - r := by
    unfold checkEncodedSOSCert at hcert_i
    cases hdec : decodeSOSCert entries[i]!.2 with
    | none => simp [hdec] at hcert_i
    | some cert =>
      simp only [hdec, Bool.and_eq_true, beq_iff_eq] at hcert_i
      rw [← hcert_i.1]
      have hchk := hcert_i.2
      have hfr : checkKerFullRank a (a - r) cert.ker cert.kPivots cert.kAInv cert.kDet = true := by
        unfold checkTernaryRieszSOSCert at hchk
        simp at hchk
        exact hchk.2.1
      unfold checkKerFullRank at hfr
      by_contra hne
      have hbad : (cert.ker.size != a - r || cert.kPivots.size != a - r || cert.kAInv.size != a - r || cert.kDet ≤ 0) = true := by
        simp [bne_iff_ne, hne]
      simp [hbad] at hfr
  have hH_orth_ker : ∀ k : Fin r, ∀ d : Fin (a - r),
      ∑ c' : Fin a, H k c' * ((entries[i]!.1.ker[d.1]!)[c'.1]! : ℚ) = 0 := by
    intro k d
    have h0 := horth_ker0 k ⟨d.1, by omega⟩
    rw [← h0, ← Equiv.sum_comp σ (fun c' => H k c' * ((entries[i]!.1.ker[d.1]!)[c'.1]! : ℚ))]
    refine Finset.sum_congr rfl fun c _ => by
      simp only [H, Equiv.symm_apply_apply, hrows_entry k c]; ring
  have hH_orth_v : ∀ k : Fin r, ∑ c' : Fin a, H k c' * ((sg' c' * (v (S c') : ℤ) : ℤ) : ℚ) = 0 := by
    intro k
    have horthQ : ∑ c : Fin a, ((C.brows k).vec c.1 : ℚ) * ((C.sg c : ℚ) * (v (C.S c) : ℚ)) = 0 := by
      have := congrArg (fun z : ℤ => (z : ℚ)) (C.horth k); push_cast at this; exact this
    rw [← horthQ, ← Equiv.sum_comp σ (fun c' => H k c' * ((sg' c' * (v (S c') : ℤ) : ℤ) : ℚ))]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [H, sg', S, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    push_cast
    rcases (hsg0 c).2 with hs | hs <;> simp [hs]
  have hH_odd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
      (fun c' : Fin a => ((sg' c' * z (S c') : ℤ) : ℚ)) ∈ Submodule.span ℚ (Set.range H) := by
    intro z hz hodd_z
    obtain ⟨hsupp0, hspan0⟩ := C.hodd_transfer z (Finset.mem_filter.mpr ⟨hz, hodd_z⟩)
    refine ⟨fun j hj => hsupp0 j (fun ⟨c, hc⟩ => hj ⟨σ c, by simp [S, hc]⟩), ?_⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hspan0 ⊢
    rcases hspan0 with ⟨α, hα⟩
    refine ⟨α, ?_⟩
    funext c'
    have hc := congrFun hα (σ.symm c')
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, BitRow.vecFin, H, sg', S,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hc ⊢
    push_cast at hc ⊢
    rw [show (sg0 (σ.symm c') : ℚ) * (C.sg (σ.symm c') : ℚ) * (z (C.S (σ.symm c')) : ℚ) =
        (sg0 (σ.symm c') : ℚ) * ((C.sg (σ.symm c') : ℚ) * (z (C.S (σ.symm c')) : ℚ)) by ring, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact not_hasLR_of_checkEncodedSOSCert hcert_i hv_pos hce S sg' hsg' H hH_li hH_orth_ker hH_orth_v hH_odd

/-- **Master Leaf-Evaluation Soundness (`evalLeaf_sound`):**
If `evalLeaf sh brows detH = true` at a leaf matching `C : CanonicalDFSBasis v h` with exact
Gram determinant `detH`, then the cell cap `(maxg, b)` of `HasRelationCellCaps` holds! -/
theorem evalLeaf_sound {n r a maxg : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {sh : ProfileShared} {entries : Array (OrbitMatchKey × String)}
    (hsh_r : sh.r = r) (hsh_a : sh.a = a)
    (hsh_gMin : sh.gMin = maxg + 1) (hsh_gMinI64 : sh.gMinI64.toInt = (maxg + 1 : ℤ))
    (hsh_prof : ∀ k : Fin r, sh.profile[k.1]! = l1Weight (h k))
    (hsh_d : 0 ≤ sh.dNum.toInt → 0 < sh.dDen.toInt → (sh.dNum.toInt : ℝ) / (sh.dDen.toInt : ℝ) ≤ rieszDelta n)
    (hsh_certs : sh.certs = entries.map Prod.fst)
    (hcerts_ok : checkEncodedSOSCerts n r a entries = true)
    {brows : Array BitRow} (hbrows_sz : r ≤ brows.size)
    (hbrows_eq : ∀ k : Fin r, brows[k.1]! = C.brows k)
    {detH : Int64} (hdet_pos : 0 < detH.toInt)
    (hdet_eq : (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det = (detH.toInt : ℝ))
    (heval : evalLeaf sh brows detH = true) :
    maxg ≠ 0 ∧
    ∃ b : Fin r → Fin n → ℤ,
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (maxg : ℝ) := by
  unfold evalLeaf at heval
  by_cases hlt : detH < sh.gMinI64
  · -- Branch 1: `detH < maxg + 1`, so `1 ≤ detH ≤ maxg`, hence `maxg ≠ 0` and `C.brows` itself is the witness!
    have hltZ : detH.toInt < (maxg + 1 : ℤ) := by rw [← hsh_gMinI64]; exact Int64.lt_iff_toInt_lt.mp hlt
    have hmaxg_ne0 : maxg ≠ 0 := by omega
    have hle : (detH.toInt : ℝ) ≤ (maxg : ℝ) := by exact_mod_cast (by omega : detH.toInt ≤ (maxg : ℤ))
    obtain ⟨b, hb_li, hb_orth, hb_span, hb_det⟩ := C.liftBasisBack C.hliR rfl
    exact ⟨hmaxg_ne0, b, hb_li, hb_orth, hb_span, by rw [hb_det, hdet_eq]; exact hle⟩
  · simp only [hlt, ↓reduceIte] at heval
    by_cases hts : (!checkTernarySpanFast brows sh.profile sh.r sh.a true sh.dNum sh.dDen) = true
    · exfalso
      have htrue := checkTernarySpanFast_necessary hn hr7 hra ha20 hr1 le_rfl le_rfl hv_pos hv_inj C
        (fun k c hc => (C.hvalid k).1.vec_eq_zero_of_ge hc)
        hbrows_sz hbrows_eq hsh_prof true (fun _ => ⟨rfl, rfl⟩) sh.dNum sh.dDen (fun _ => hsh_d)
      rw [hsh_r, hsh_a, htrue] at hts; simp at hts
    · simp only [hts, Bool.false_eq_true, ↓reduceIte] at heval
      have hdet_nat : (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det = (detH.toInt.toNat : ℝ) := by
        rw [hdet_eq]; have : (detH.toInt.toNat : ℤ) = detH.toInt := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this.symm
      by_cases hsat : checkSaturationLt brows sh.r sh.a detH.toInt.toNat sh.gMin = true
      · rw [hsh_r, hsh_a, hsh_gMin] at hsat
        exact checkSaturationLt_spec ha20 C hbrows_eq hdet_nat hsat
      · simp only [hsat, Bool.false_eq_true, ↓reduceIte] at heval
        exfalso
        by_cases horb : (decide (sh.certs.size > 0) && matchesAnyOrbit brows sh.r sh.a sh.certs) = true
        · rw [Bool.and_eq_true] at horb
          have hmatch := horb.2
          rw [hsh_r, hsh_a, hsh_certs] at hmatch
          exact not_hasLR_of_matchesAnyOrbit_signed ha20 hcerts_ok hmatch hv_pos hce C hbrows_eq
        · simp [horb] at heval

end LonelyRunner.FastGenumSound

