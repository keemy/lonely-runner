module

public import LonelyRunner.Sieve.SpecConeV5Shards.Gram3

@[expose] public section

/-!
# Pure-Kernel `SpecConeV5` `Vec4` Primitives & `[3,3,3,3]` `4×4` Gram Checker (`exactGram4_3333_v5`)

Formalizes:
1. Shared `Vec4` primitives (`isLexPos4`, `canon4`, `parMask4`, `vec4ToFn`, `linComb4`, `quad4`,
   `dotRow4`, `dotQuad4`, `enumBox4`, `safeIdx4`, `d0For4`, `minMask4`, `countMasks4`) and their
   complete specifications (`enumBox4_spec`, `minMask4_le`, `exists_mem_of_minMask4_le`), reused by
   both `exactGram4_3333_v5` and `exactGram4_v5`.
2. `exactGram4_3333_v5`: specialized `4×4` Gram certifier for `[3, 3, 3, 3, ...]` profiles using
   `orth3_supp_inter_zero_or_two`, `orth3_at_least_two_disjoint_pairs`, `orth3_pm1_overlap_nonternary`,
   `orth4_disj_pair_hit_of_overlap`, and 100%-sound 3D-subspan `riesz_T3_se_agg_lower` (`has3_8`).
3. Master refutation theorem `gram4_3333_refuted` connecting `exactGram4_3333_v5` to `ProfileRefuted`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone LonelyRunner.RelationCapsSpecConeV2
open LonelyRunner.RelationCapsSpecConeV3

/-! ## §1. Shared `Vec4` Primitives, `enumBox4`, and `minMask4` -/

section Vec4Primitives

abbrev Vec4 := ℤ × ℤ × ℤ × ℤ

@[inline] def isLexPos4 (v : Vec4) : Bool :=
  (v.1 > 0) || (v.1 == 0 && (v.2.1 > 0 || (v.2.1 == 0 && (v.2.2.1 > 0 || (v.2.2.1 == 0 && v.2.2.2 > 0)))))

@[inline] def canon4 (v : Vec4) : Vec4 :=
  if isLexPos4 v then v else (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)

@[inline] def parMask4 (v : Vec4) : ℕ :=
  (v.1.natAbs % 2) + 2 * (v.2.1.natAbs % 2) + 4 * (v.2.2.1.natAbs % 2) + 8 * (v.2.2.2.natAbs % 2)

@[inline] def vec4ToFn (v : Vec4) : Fin 4 → ℤ := ![v.1, v.2.1, v.2.2.1, v.2.2.2]

def linComb4 {a : ℕ} (h : Fin 4 → Fin a → ℤ) (v : Vec4) : Fin a → ℤ :=
  ∑ i : Fin 4, vec4ToFn v i • h i

@[inline] def quad4 (d0 d1 d2 d3 : ℕ) (g01 g02 g03 g12 g13 g23 : ℤ) (v : Vec4) : ℤ :=
  (d0 : ℤ) * v.1 * v.1 + (d1 : ℤ) * v.2.1 * v.2.1 + (d2 : ℤ) * v.2.2.1 * v.2.2.1 + (d3 : ℤ) * v.2.2.2 * v.2.2.2 +
    2 * (g01 * v.1 * v.2.1 + g02 * v.1 * v.2.2.1 + g03 * v.1 * v.2.2.2 +
         g12 * v.2.1 * v.2.2.1 + g13 * v.2.1 * v.2.2.2 + g23 * v.2.2.1 * v.2.2.2)

@[inline] def dotRow4 (d0 d1 d2 d3 : ℕ) (g01 g02 g03 g12 g13 g23 : ℤ) (i : Fin 4) (v : Vec4) : ℤ :=
  match i with
  | ⟨0, _⟩ => (d0 : ℤ) * v.1 + g01 * v.2.1 + g02 * v.2.2.1 + g03 * v.2.2.2
  | ⟨1, _⟩ => g01 * v.1 + (d1 : ℤ) * v.2.1 + g12 * v.2.2.1 + g13 * v.2.2.2
  | ⟨2, _⟩ => g02 * v.1 + g12 * v.2.1 + (d2 : ℤ) * v.2.2.1 + g23 * v.2.2.2
  | ⟨3, _⟩ => g03 * v.1 + g13 * v.2.1 + g23 * v.2.2.1 + (d3 : ℤ) * v.2.2.2

@[inline] def dotQuad4 (d0 d1 d2 d3 : ℕ) (g01 g02 g03 g12 g13 g23 : ℤ) (u v : Vec4) : ℤ :=
  u.1 * dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 0 v +
  u.2.1 * dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 1 v +
  u.2.2.1 * dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 2 v +
  u.2.2.2 * dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 3 v

lemma vec4ToFn_inj : Function.Injective vec4ToFn := fun u w h => by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  rcases u with ⟨u0, u1, u2, u3⟩; rcases w with ⟨w0, w1, w2, w3⟩
  simp [vec4ToFn] at h0 h1 h2 h3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

lemma isLexPos4_iff (v : Vec4) : isLexPos4 v = true ↔ isLexPos (vec4ToFn v) := by
  rcases v with ⟨x0, x1, x2, x3⟩
  unfold isLexPos4 isLexPos vec4ToFn
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h0 | ⟨rfl, h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩⟩
    · exact ⟨0, fun j hj => by fin_cases j <;> simp at hj, by simpa using h0⟩
    · exact ⟨1, fun j hj => by fin_cases j <;> simp_all, by simpa using h1⟩
    · exact ⟨2, fun j hj => by fin_cases j <;> simp_all, by simpa using h2⟩
    · exact ⟨3, fun j hj => by fin_cases j <;> simp_all, by simpa using h3⟩
  · rintro ⟨i, hlt, hi⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    fin_cases i
    · left; exact hi
    · right; exact ⟨by simpa using hlt 0 (by decide), Or.inl hi⟩
    · right; exact ⟨by simpa using hlt 0 (by decide), Or.inr ⟨by simpa using hlt 1 (by decide), Or.inl hi⟩⟩
    · right; exact ⟨by simpa using hlt 0 (by decide), Or.inr ⟨by simpa using hlt 1 (by decide), Or.inr ⟨by simpa using hlt 2 (by decide), hi⟩⟩⟩

lemma canon4_isLexPos4 {v : Vec4} (hv : v ≠ (0, 0, 0, 0)) : isLexPos4 (canon4 v) = true := by
  rcases v with ⟨x0, x1, x2, x3⟩
  unfold canon4 isLexPos4
  by_cases h : ((x0 > 0) || (x0 == 0 && (x1 > 0 || (x1 == 0 && (x2 > 0 || (x2 == 0 && x3 > 0)))))) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    have hnot : ¬ (x0 > 0 ∨ (x0 = 0 ∧ (x1 > 0 ∨ (x1 = 0 ∧ (x2 > 0 ∨ (x2 = 0 ∧ x3 > 0)))))) := by
      intro hp; exact h (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hp)
    by_cases hx0 : x0 = 0
    · subst hx0
      by_cases hx1 : x1 = 0
      · subst hx1
        by_cases hx2 : x2 = 0
        · subst hx2
          have hne3 : x3 ≠ 0 := fun h' => hv (by simp [h'])
          right; exact ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩⟩
        · right; exact ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
      · right; exact ⟨by omega, Or.inl (by omega)⟩
    · left; omega

lemma linComb4_neg {a : ℕ} (h : Fin 4 → Fin a → ℤ) (v : Vec4) :
    linComb4 h (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2) = -linComb4 h v := by
  ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring

lemma linComb4_canon4 {a : ℕ} (h : Fin 4 → Fin a → ℤ) (v : Vec4) :
    linComb4 h (canon4 v) = linComb4 h v ∨ linComb4 h (canon4 v) = -linComb4 h v := by
  unfold canon4; split_ifs
  · exact Or.inl rfl
  · exact Or.inr (linComb4_neg h v)

lemma parMask4_eq (v : Vec4) : parMask4 v = parMask (vec4ToFn v) := by
  unfold parMask4 parMask vec4ToFn
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  rcases Nat.mod_two_eq_zero_or_one v.1.natAbs with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one v.2.1.natAbs with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one v.2.2.1.natAbs with h2 | h2 <;>
  rcases Nat.mod_two_eq_zero_or_one v.2.2.2.natAbs with h3 | h3 <;>
  simp [h0, h1, h2, h3]

lemma intNormSq_linComb4 {a d0 d1 d2 d3 : ℕ} {g01 g02 g03 g12 g13 g23 : ℤ} {h : Fin 4 → Fin a → ℤ}
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (v : Vec4) :
    (intNormSq (linComb4 h v) : ℤ) = quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 v := by
  unfold linComb4 quad4
  rw [intNormSq_linComb_eq h (vec4ToFn v), Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, vec4ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hd0 : dotZ (h 0) (h 0) = (d0 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1]
  have hd1 : dotZ (h 1) (h 1) = (d1 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1]
  have hd2 : dotZ (h 2) (h 2) = (d2 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2.1]
  have hd3 : dotZ (h 3) (h 3) = (d3 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 3), hd.2.2.2]
  have hsym : ∀ i j : Fin 4, dotZ (h j) (h i) = dotZ (h i) (h j) := fun i j => by
    unfold dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [hd0, hd1, hd2, hd3, hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
  ring

lemma dotZ_basis_linComb4 {a d0 d1 d2 d3 : ℕ} {g01 g02 g03 g12 g13 g23 : ℤ} {h : Fin 4 → Fin a → ℤ}
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (i : Fin 4) (v : Vec4) :
    dotZ (h i) (linComb4 h v) = dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 i v := by
  unfold linComb4
  rw [dotZ_basis_linComb h (vec4ToFn v) i, Fin.sum_univ_four]
  simp only [vec4ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hd0 : dotZ (h 0) (h 0) = (d0 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1]
  have hd1 : dotZ (h 1) (h 1) = (d1 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1]
  have hd2 : dotZ (h 2) (h 2) = (d2 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2.1]
  have hd3 : dotZ (h 3) (h 3) = (d3 : ℤ) := by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 3), hd.2.2.2]
  have hsym : ∀ u w : Fin 4, dotZ (h w) (h u) = dotZ (h u) (h w) := fun u w => by
    unfold dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  fin_cases i
  · change dotZ (h 0) (h 0) * v.1 + dotZ (h 0) (h 1) * v.2.1 + dotZ (h 0) (h 2) * v.2.2.1 + dotZ (h 0) (h 3) * v.2.2.2 =
      (d0 : ℤ) * v.1 + g01 * v.2.1 + g02 * v.2.2.1 + g03 * v.2.2.2
    rw [hd0, hg.1, hg.2.1, hg.2.2.1]
  · change dotZ (h 1) (h 0) * v.1 + dotZ (h 1) (h 1) * v.2.1 + dotZ (h 1) (h 2) * v.2.2.1 + dotZ (h 1) (h 3) * v.2.2.2 =
      g01 * v.1 + (d1 : ℤ) * v.2.1 + g12 * v.2.2.1 + g13 * v.2.2.2
    rw [hsym 0 1, hd1, hg.1, hg.2.2.2.1, hg.2.2.2.2.1]
  · change dotZ (h 2) (h 0) * v.1 + dotZ (h 2) (h 1) * v.2.1 + dotZ (h 2) (h 2) * v.2.2.1 + dotZ (h 2) (h 3) * v.2.2.2 =
      g02 * v.1 + g12 * v.2.1 + (d2 : ℤ) * v.2.2.1 + g23 * v.2.2.2
    rw [hsym 0 2, hsym 1 2, hd2, hg.2.1, hg.2.2.2.1, hg.2.2.2.2.2]
  · change dotZ (h 3) (h 0) * v.1 + dotZ (h 3) (h 1) * v.2.1 + dotZ (h 3) (h 2) * v.2.2.1 + dotZ (h 3) (h 3) * v.2.2.2 =
      g03 * v.1 + g13 * v.2.1 + g23 * v.2.2.1 + (d3 : ℤ) * v.2.2.2
    rw [hsym 0 3, hsym 1 3, hsym 2 3, hd3, hg.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]

lemma dotZ_linComb4_linComb4 {a d0 d1 d2 d3 : ℕ} {g01 g02 g03 g12 g13 g23 : ℤ} {h : Fin 4 → Fin a → ℤ}
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (u v : Vec4) :
    dotZ (linComb4 h u) (linComb4 h v) = dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 u v := by
  have h1 : dotZ (linComb4 h u) (linComb4 h v) = ∑ i : Fin 4, vec4ToFn u i * dotZ (h i) (linComb4 h v) := by
    unfold dotZ linComb4
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [h1, Fin.sum_univ_four]
  simp only [dotZ_basis_linComb4 hd ht hg, vec4ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rfl

/-- Pure-kernel `4×4` Gram box enumerator returning `(e4Vecs, e6Vecs, oddVecs)`. -/
def enumBox4 (d0 d1 d2 d3 : ℕ) (g01 g02 g03 g12 g13 g23 : ℤ) (wEvalMax b0 b1 b2 b3 : ℕ) :
    Option (List Vec4 × List Vec4 × List (ℕ × Vec4)) :=
  let rec go3 (x0 x1 x2 x3 : ℤ) (n3 : ℕ) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)) :
      Option (List Vec4 × List Vec4 × List (ℕ × Vec4)) :=
    match n3 with
    | 0 => some (e4, e6, ov)
    | n3' + 1 =>
      let v : Vec4 := (x0, x1, x2, x3)
      if !isLexPos4 v then go3 x0 x1 x2 (x3 + 1) n3' e4 e6 ov
      else
        let qz := quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 v
        if qz ≤ 2 then none
        else
          let q := qz.toNat
          if q == 4 then go3 x0 x1 x2 (x3 + 1) n3' (v :: e4) e6 ov
          else if (x0 + x1 + x2 + x3) % 2 == 0 then
            if q == 6 then go3 x0 x1 x2 (x3 + 1) n3' e4 (v :: e6) ov
            else go3 x0 x1 x2 (x3 + 1) n3' e4 e6 ov
          else if q > wEvalMax then go3 x0 x1 x2 (x3 + 1) n3' e4 e6 ov
          else if q == 3 && ((x3 != 0 && d3 > 3) || (x2 != 0 && d2 > 3) || (x1 != 0 && d1 > 3) || d0 > 3) then none
          else go3 x0 x1 x2 (x3 + 1) n3' e4 e6 ((q, v) :: ov)
  let rec go2 (x0 x1 x2 : ℤ) (n2 : ℕ) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)) :
      Option (List Vec4 × List Vec4 × List (ℕ × Vec4)) :=
    match n2 with
    | 0 => some (e4, e6, ov)
    | n2' + 1 =>
      match go3 x0 x1 x2 (-(b3 : ℤ)) (2 * b3 + 1) e4 e6 ov with
      | none => none
      | some (e4', e6', ov') => go2 x0 x1 (x2 + 1) n2' e4' e6' ov'
  let rec go1 (x0 x1 : ℤ) (n1 : ℕ) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)) :
      Option (List Vec4 × List Vec4 × List (ℕ × Vec4)) :=
    match n1 with
    | 0 => some (e4, e6, ov)
    | n1' + 1 =>
      match go2 x0 x1 (-(b2 : ℤ)) (2 * b2 + 1) e4 e6 ov with
      | none => none
      | some (e4', e6', ov') => go1 x0 (x1 + 1) n1' e4' e6' ov'
  let rec go0 (x0 : ℤ) (n0 : ℕ) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)) :
      Option (List Vec4 × List Vec4 × List (ℕ × Vec4)) :=
    match n0 with
    | 0 => some (e4, e6, ov)
    | n0' + 1 =>
      match go1 x0 (-(b1 : ℤ)) (2 * b1 + 1) e4 e6 ov with
      | none => none
      | some (e4', e6', ov') => go0 (x0 + 1) n0' e4' e6' ov'
  go0 (-(b0 : ℤ)) (2 * b0 + 1) [] [] []

def safeIdx4 (d0 d1 d2 d3 : ℕ) (i : Fin 4) : Bool :=
  match i with
  | ⟨0, _⟩ => decide (d0 ≤ 5) || decide (d0 ≠ d1 && d0 ≠ d2 && d0 ≠ d3)
  | ⟨1, _⟩ => decide (d1 ≤ 5) || decide (d1 ≠ d0 && d1 ≠ d2 && d1 ≠ d3)
  | ⟨2, _⟩ => decide (d2 ≤ 5) || decide (d2 ≠ d0 && d2 ≠ d1 && d2 ≠ d3)
  | ⟨3, _⟩ => decide (d3 ≤ 5) || decide (d3 ≠ d0 && d3 ≠ d1 && d3 ≠ d2)

def d0For4 (nOdd dNum dDen w_e d0 d1 d2 d3 : ℕ) (g01 g02 g03 g12 g13 g23 : ℤ) (ev : Vec4) : ℕ :=
  (if safeIdx4 d0 d1 d2 d3 0 && decide (dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 0 ev ≠ 0) then d0Unit nOdd dNum dDen w_e d0 else 0) +
  (if safeIdx4 d0 d1 d2 d3 1 && decide (dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 1 ev ≠ 0) then d0Unit nOdd dNum dDen w_e d1 else 0) +
  (if safeIdx4 d0 d1 d2 d3 2 && decide (dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 2 ev ≠ 0) then d0Unit nOdd dNum dDen w_e d2 else 0) +
  (if safeIdx4 d0 d1 d2 d3 3 && decide (dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 3 ev ≠ 0) then d0Unit nOdd dNum dDen w_e d3 else 0)

def minMask4 (oddVecs : List (ℕ × Vec4)) (fvecs : List Vec4) (jw k : ℕ) : ℕ :=
  oddVecs.foldl (fun best qv =>
    if parMask4 qv.2 != k || qv.2 ∈ fvecs then best
    else if jw < 4 && qv.2.2.2.2 != 0 then best
    else if jw < 3 && qv.2.2.2.1 != 0 then best
    else if jw < 2 && qv.2.2.1 != 0 then best
    else if qv.1 < best then qv.1 else best) 999

def countMasks4 (oddVecs : List (ℕ × Vec4)) (fvecs : List Vec4) (jw w : ℕ) : ℕ :=
  (if minMask4 oddVecs fvecs jw 1 ≤ w then 1 else 0) +
  (if jw ≥ 2 && minMask4 oddVecs fvecs jw 2 ≤ w then 1 else 0) +
  (if jw ≥ 3 && minMask4 oddVecs fvecs jw 4 ≤ w then 1 else 0) +
  (if jw ≥ 3 && minMask4 oddVecs fvecs jw 7 ≤ w then 1 else 0) +
  (if jw ≥ 4 && minMask4 oddVecs fvecs jw 8 ≤ w then 1 else 0) +
  (if jw ≥ 4 && minMask4 oddVecs fvecs jw 11 ≤ w then 1 else 0) +
  (if jw ≥ 4 && minMask4 oddVecs fvecs jw 13 ≤ w then 1 else 0) +
  (if jw ≥ 4 && minMask4 oddVecs fvecs jw 14 ≤ w then 1 else 0)

set_option maxHeartbeats 800000 in
/-- Complete specification of `enumBox4`. -/
lemma enumBox4_spec {a d0 d1 d2 d3 wEvalMax b0 b1 b2 b3 : ℕ} {g01 g02 g03 g12 g13 g23 : ℤ}
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin 4 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 4, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (hgreedy4 : ∀ c : Vec4, linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      l1Weight (linComb4 h c) = 3 →
        (c.2.2.2 ≠ 0 → d3 ≤ 3) ∧ (c.2.2.1 ≠ 0 → d2 ≤ 3) ∧ (c.2.1 ≠ 0 → d1 ≤ 3) ∧ d0 ≤ 3) :
    match enumBox4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b0 b1 b2 b3 with
    | none => False
    | some (e4Vecs, e6Vecs, oddVecs) =>
      e4Vecs.Nodup ∧
      (∀ c ∈ e4Vecs, isLexPos4 c = true ∧
        linComb4 h c ∈ ternaryRels v ∧ l1Weight (linComb4 h c) = 4) ∧
      (∀ c ∈ e6Vecs, isLexPos4 c = true ∧ intNormSq (linComb4 h c) = 6) ∧
      (∀ qv ∈ oddVecs, isLexPos4 qv.2 = true ∧
        (qv.1 : ℤ) = quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 qv.2 ∧ qv.1 ≤ wEvalMax) ∧
      (∀ c : Vec4, isLexPos4 c = true →
        c.1.natAbs ≤ b0 → c.2.1.natAbs ≤ b1 → c.2.2.1.natAbs ≤ b2 → c.2.2.2.natAbs ≤ b3 →
        linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
        l1Weight (linComb4 h c) ≤ wEvalMax →
        (l1Weight (linComb4 h c), c) ∈ oddVecs) := by
  have ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  have horth_c : ∀ c : Vec4, ∑ t : Fin a, linComb4 h c t * (v t : ℤ) = 0 := fun c =>
    linComb_orth_v (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2) (vec4ToFn c)
  have hne_c : ∀ c : Vec4, isLexPos4 c = true → linComb4 h c ≠ 0 := fun c hc h0 => by
    obtain ⟨i0, _, hi0⟩ := (isLexPos4_iff c).mp hc
    have hcomb : ∑ i : Fin 4, (vec4ToFn c i : ℚ) • vecQ (h i) = 0 := by
      funext t; have ht0 := congrFun h0 t
      simp only [linComb4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
      exact_mod_cast ht0
    have hz : vec4ToFn c i0 = 0 := Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hh_li _ hcomb i0)
    omega
  let Inv (P : Vec4 → Prop) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)) : Prop :=
    e4.Nodup ∧
    (∀ c ∈ e4, P c ∧ isLexPos4 c = true ∧ linComb4 h c ∈ ternaryRels v ∧ l1Weight (linComb4 h c) = 4) ∧
    (∀ c ∈ e6, isLexPos4 c = true ∧ intNormSq (linComb4 h c) = 6) ∧
    (∀ qv ∈ ov, isLexPos4 qv.2 = true ∧ (qv.1 : ℤ) = quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 qv.2 ∧ qv.1 ≤ wEvalMax)
  have hgo3 : ∀ (x0 x1 x2 x3 : ℤ) (n3 : ℕ) (P : Vec4 → Prop) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)),
      Inv P e4 e6 ov →
      (∀ u, P u → u.1 < x0 ∨ (u.1 = x0 ∧ u.2.1 < x1) ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 < x2) ∨
        (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 = x2 ∧ u.2.2.2 < x3)) →
      match enumBox4.go3 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax x0 x1 x2 x3 n3 e4 e6 ov with
      | none => False
      | some (e4', e6', ov') =>
        Inv (fun u => P u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 = x2 ∧ x3 ≤ u.2.2.2 ∧ u.2.2.2 < x3 + n3)) e4' e6' ov' ∧
        (∀ qv ∈ ov, qv ∈ ov') ∧
        (∀ z3 : ℤ, x3 ≤ z3 → z3 < x3 + n3 →
          let c : Vec4 := (x0, x1, x2, z3)
          isLexPos4 c = true →
          linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          l1Weight (linComb4 h c) ≤ wEvalMax →
          (l1Weight (linComb4 h c), c) ∈ ov') := by
    intro x0 x1 x2 x3 n3
    induction n3 generalizing x3 with
    | zero =>
      intro P e4 e6 ov hInv _
      simp only [enumBox4.go3]
      refine ⟨⟨hInv.1, fun c hc => ⟨Or.inl (hInv.2.1 c hc).1, (hInv.2.1 c hc).2⟩, hInv.2.2⟩,
        fun _ h => h, fun z3 h1 h2 => by omega⟩
    | succ n3' ih =>
      intro P e4 e6 ov hInv hP_lt
      unfold enumBox4.go3
      set c : Vec4 := (x0, x1, x2, x3)
      have hnPc : ¬ P c := fun hpc => by
        rcases hP_lt c hpc with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, _, h4⟩ <;> simp [c] at *
      let P' : Vec4 → Prop := fun u => P u ∨ u = c
      have hP'_lt : ∀ u, P' u → u.1 < x0 ∨ (u.1 = x0 ∧ u.2.1 < x1) ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 < x2) ∨
          (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 = x2 ∧ u.2.2.2 < x3 + 1) := by
        intro u hu
        rcases hu with hp | rfl
        · rcases hP_lt u hp with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by dsimp only [c]; omega⟩))
      have hP'_sub : ∀ u, (P' u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 = x2 ∧ x3 + 1 ≤ u.2.2.2 ∧ u.2.2.2 < x3 + 1 + n3')) →
          (P u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 = x2 ∧ x3 ≤ u.2.2.2 ∧ u.2.2.2 < x3 + (n3' + 1 : ℕ))) := by
        intro u hu
        rcases hu with (hp | rfl) | ⟨h1, h2, h3, h4, h5⟩
        · exact Or.inl hp
        · exact Or.inr ⟨rfl, rfl, rfl, le_rfl, by dsimp only [c]; omega⟩
        · exact Or.inr ⟨h1, h2, h3, by omega, by omega⟩
      have hInv_pass : Inv P' e4 e6 ov := ⟨hInv.1, fun u hu => ⟨Or.inl (hInv.2.1 u hu).1, (hInv.2.1 u hu).2⟩, hInv.2.2⟩
      by_cases hlp : isLexPos4 c = true
      · simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hq_eq : (intNormSq (linComb4 h c) : ℤ) = quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c :=
          intNormSq_linComb4 hd ht hg c
        have hgt2 : quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c > 2 := by
          by_contra hle; exact normSq_two_false hv_pos hv_inj (horth_c c) (hne_c c hlp) (by omega)
        have hnotle : ¬ (quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c ≤ 2) := by omega
        simp only [hnotle, ↓reduceIte]
        set q := (quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c).toNat
        have hq_cast : (q : ℤ) = quad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c := by omega
        have hq_norm : q = intNormSq (linComb4 h c) := by omega
        by_cases hq4 : q = 4
        · simp only [hq4, beq_self_eq_true, ↓reduceIte]
          obtain ⟨hr, hw⟩ := normSq_four_imp_ternary_even hv_pos (horth_c c) (by omega)
          have hInv4 : Inv P' (c :: e4) e6 ov :=
            ⟨List.nodup_cons.mpr ⟨fun hm => hnPc (hInv.2.1 c hm).1, hInv.1⟩,
              fun u hu => (List.mem_cons.mp hu).elim (fun h' => h' ▸ ⟨Or.inr rfl, hlp, hr, hw⟩)
                (fun hm => ⟨Or.inl (hInv.2.1 u hm).1, (hInv.2.1 u hm).2⟩), hInv.2.2⟩
          have hrec := ih (x3 + 1) P' (c :: e4) e6 ov hInv4 hP'_lt
          cases hm : enumBox4.go3 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax x0 x1 x2 (x3 + 1) n3' (c :: e4) e6 ov with
          | none => rw [hm] at hrec; exact hrec
          | some res =>
            rw [hm] at hrec
            refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
              hrec.2.1, fun z3 hz1 hz2 hlpz hOz hwz => ?_⟩
            by_cases hz_eq : z3 = x3
            · subst hz_eq
              have hwt4 : l1Weight (linComb4 h c) = 4 := by
                rw [← intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hOz).1).1, ← hq_norm, hq4]
              obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp hOz).2; rw [hwt4] at hm'; omega
            · exact hrec.2.2 z3 (by omega) (by omega) hlpz hOz hwz
        · simp only [hq4, beq_iff_eq, ↓reduceIte]
          by_cases hev : (x0 + x1 + x2 + x3) % 2 = 0
          · simp only [hev, ↓reduceIte]
            have hnotO : ∀ z3 : ℤ, z3 = x3 → linComb4 h (x0, x1, x2, z3) ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
              rintro z3 rfl hOz
              have hodd_s := linComb_odd_coords (c := vec4ToFn c) ht (fun i => (Finset.mem_filter.mp (hh_O i)).2)
                (mem_ternaryRels.mp (Finset.mem_filter.mp hOz).1).1 (Finset.mem_filter.mp hOz).2
              rw [Fin.sum_univ_four] at hodd_s
              simp only [vec4ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c] at hodd_s
              omega
            by_cases hq6 : q = 6
            · simp only [hq6, ↓reduceIte]
              have hInv6 : Inv P' e4 (c :: e6) ov :=
                ⟨hInv_pass.1, hInv_pass.2.1,
                  fun u hu => (List.mem_cons.mp hu).elim (fun h' => h' ▸ ⟨hlp, by omega⟩) (hInv.2.2.1 u),
                  hInv.2.2.2⟩
              have hrec := ih (x3 + 1) P' e4 (c :: e6) ov hInv6 hP'_lt
              cases hm : enumBox4.go3 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax x0 x1 x2 (x3 + 1) n3' e4 (c :: e6) ov with
              | none => rw [hm] at hrec; exact hrec
              | some res =>
                rw [hm] at hrec
                refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
                  hrec.2.1, fun z3 hz1 hz2 hlpz hOz hwz => ?_⟩
                by_cases hz_eq : z3 = x3
                · exact absurd hOz (hnotO z3 hz_eq)
                · exact hrec.2.2 z3 (by omega) (by omega) hlpz hOz hwz
            · simp only [hq6, ↓reduceIte]
              have hrec := ih (x3 + 1) P' e4 e6 ov hInv_pass hP'_lt
              cases hm : enumBox4.go3 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax x0 x1 x2 (x3 + 1) n3' e4 e6 ov with
              | none => rw [hm] at hrec; exact hrec
              | some res =>
                rw [hm] at hrec
                refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
                  hrec.2.1, fun z3 hz1 hz2 hlpz hOz hwz => ?_⟩
                by_cases hz_eq : z3 = x3
                · exact absurd hOz (hnotO z3 hz_eq)
                · exact hrec.2.2 z3 (by omega) (by omega) hlpz hOz hwz
          · simp only [hev, ↓reduceIte]
            by_cases hbig : q > wEvalMax
            · simp only [hbig, ↓reduceIte]
              have hrec := ih (x3 + 1) P' e4 e6 ov hInv_pass hP'_lt
              cases hm : enumBox4.go3 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax x0 x1 x2 (x3 + 1) n3' e4 e6 ov with
              | none => rw [hm] at hrec; exact hrec
              | some res =>
                rw [hm] at hrec
                refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
                  hrec.2.1, fun z3 hz1 hz2 hlpz hOz hwz => ?_⟩
                by_cases hz_eq : z3 = x3
                · subst hz_eq
                  have hwt_eq : l1Weight (linComb4 h c) = q := by
                    rw [← intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hOz).1).1, ← hq_norm]
                  dsimp only [c] at hwt_eq; omega
                · exact hrec.2.2 z3 (by omega) (by omega) hlpz hOz hwz
            · simp only [hbig, ↓reduceIte]
              have hnotbad : ((q == 3) && ((x3 != 0 && decide (d3 > 3)) || (x2 != 0 && decide (d2 > 3)) ||
                  (x1 != 0 && decide (d1 > 3)) || decide (d0 > 3))) = false := by
                by_contra hneF
                have ht' := Bool.eq_true_of_not_eq_false hneF
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ht'
                obtain ⟨hter, hwt⟩ := intNormSq_three_imp_ternary (by omega : intNormSq (linComb4 h c) = 3)
                have hO : linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) :=
                  Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨hter, horth_c c⟩, by rw [hwt]; exact ⟨1, rfl⟩⟩
                have hg4 := hgreedy4 c hO hwt
                dsimp only [c] at hg4
                rcases ht'.2 with ((⟨a1, a2⟩ | ⟨a1, a2⟩) | ⟨a1, a2⟩) | a2 <;> omega
              simp only [hnotbad, Bool.false_eq_true, ↓reduceIte]
              have hInv' : Inv P' e4 e6 ((q, c) :: ov) :=
                ⟨hInv_pass.1, hInv_pass.2.1, hInv.2.2.1,
                  fun qv hqv => (List.mem_cons.mp hqv).elim (fun h' => h' ▸ ⟨hlp, hq_cast, by omega⟩) (hInv.2.2.2 qv)⟩
              have hrec := ih (x3 + 1) P' e4 e6 ((q, c) :: ov) hInv' hP'_lt
              cases hm : enumBox4.go3 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax x0 x1 x2 (x3 + 1) n3' e4 e6 ((q, c) :: ov) with
              | none => rw [hm] at hrec; exact hrec
              | some res =>
                rw [hm] at hrec
                refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
                  fun qv hqv => hrec.2.1 qv (List.mem_cons_of_mem _ hqv), fun z3 hz1 hz2 hlpz hOz hwz => ?_⟩
                by_cases hz_eq : z3 = x3
                · subst hz_eq
                  have hwt_eq : l1Weight (linComb4 h c) = q := by
                    rw [← intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hOz).1).1, ← hq_norm]
                  dsimp only [c] at hwt_eq; rw [hwt_eq]; exact hrec.2.1 (q, c) (List.mem_cons_self ..)
                · exact hrec.2.2 z3 (by omega) (by omega) hlpz hOz hwz
      · have hlpf : isLexPos4 c = false := Bool.eq_false_iff.mpr hlp
        simp only [hlpf, Bool.not_false, ↓reduceIte]
        have hrec := ih (x3 + 1) P' e4 e6 ov hInv_pass hP'_lt
        cases hm : enumBox4.go3 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax x0 x1 x2 (x3 + 1) n3' e4 e6 ov with
        | none => rw [hm] at hrec; exact hrec
        | some res =>
          rw [hm] at hrec
          refine ⟨⟨hrec.1.1, fun u hu => ⟨hP'_sub u (hrec.1.2.1 u hu).1, (hrec.1.2.1 u hu).2⟩, hrec.1.2.2⟩,
            hrec.2.1, fun z3 hz1 hz2 hlpz hOz hwz => ?_⟩
          by_cases hz_eq : z3 = x3
          · subst hz_eq; exact absurd hlpz hlp
          · exact hrec.2.2 z3 (by omega) (by omega) hlpz hOz hwz
  have hgo2 : ∀ (x0 x1 x2 : ℤ) (n2 : ℕ) (P : Vec4 → Prop) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)),
      Inv P e4 e6 ov → (∀ u, P u → u.1 < x0 ∨ (u.1 = x0 ∧ u.2.1 < x1) ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 < x2)) →
      match enumBox4.go2 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b3 x0 x1 x2 n2 e4 e6 ov with
      | none => False
      | some (e4', e6', ov') =>
        Inv (fun u => P u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ x2 ≤ u.2.2.1 ∧ u.2.2.1 < x2 + n2)) e4' e6' ov' ∧
        (∀ qv ∈ ov, qv ∈ ov') ∧
        (∀ z2 z3 : ℤ, x2 ≤ z2 → z2 < x2 + n2 → z3.natAbs ≤ b3 →
          let c : Vec4 := (x0, x1, z2, z3)
          isLexPos4 c = true →
          linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          l1Weight (linComb4 h c) ≤ wEvalMax →
          (l1Weight (linComb4 h c), c) ∈ ov') := by
    intro x0 x1 x2 n2
    induction n2 generalizing x2 with
    | zero =>
      intro P e4 e6 ov hInv _
      simp only [enumBox4.go2]
      refine ⟨⟨hInv.1, fun c hc => ⟨Or.inl (hInv.2.1 c hc).1, (hInv.2.1 c hc).2⟩, hInv.2.2⟩,
        fun _ h => h, fun z2 _ h1 h2 => by omega⟩
    | succ n2' ih =>
      intro P e4 e6 ov hInv hP_lt
      unfold enumBox4.go2
      have h3 := hgo3 x0 x1 x2 (-(b3 : ℤ)) (2 * b3 + 1) P e4 e6 ov hInv
        (fun u hu => by rcases hP_lt u hu with a | a | a; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr (Or.inl a)))
      cases hm3 : enumBox4.go3 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax x0 x1 x2 (-(b3 : ℤ)) (2 * b3 + 1) e4 e6 ov with
      | none => rw [hm3] at h3; exact h3
      | some res3 =>
        rw [hm3] at h3; dsimp only at h3 ⊢
        rcases res3 with ⟨e4_3, e6_3, ov_3⟩
        let P' : Vec4 → Prop := fun u => P u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ u.2.2.1 = x2 ∧ -(b3 : ℤ) ≤ u.2.2.2 ∧ u.2.2.2 < -(b3 : ℤ) + (2 * b3 + 1 : ℕ))
        have hrec := ih (x2 + 1) P' e4_3 e6_3 ov_3 h3.1 (fun u hu => by
          rcases hu with hp | ⟨a1, a2, a3, _, _⟩
          · rcases hP_lt u hp with b | b | ⟨b1, b2, b3⟩; exact Or.inl b; exact Or.inr (Or.inl b); exact Or.inr (Or.inr ⟨b1, b2, by omega⟩)
          · exact Or.inr (Or.inr ⟨a1, a2, by omega⟩))
        cases hm2 : enumBox4.go2 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b3 x0 x1 (x2 + 1) n2' e4_3 e6_3 ov_3 with
        | none => rw [hm2] at hrec; exact hrec
        | some res2 =>
          rw [hm2] at hrec; dsimp only at hrec ⊢
          refine ⟨⟨hrec.1.1, fun u hu => ?_, hrec.1.2.2⟩,
            fun qv hqv => hrec.2.1 qv (h3.2.1 qv hqv), fun z2 z3 hz2 hz2' hz3b hlpz hOz hwz => ?_⟩
          · refine ⟨?_, (hrec.1.2.1 u hu).2⟩
            rcases (hrec.1.2.1 u hu).1 with (hp | ⟨a1, a2, a3, _, _⟩) | ⟨a1, a2, a3, a4⟩
            · exact Or.inl hp
            · exact Or.inr ⟨a1, a2, by omega, by omega⟩
            · exact Or.inr ⟨a1, a2, by omega, by omega⟩
          · by_cases hz_eq : z2 = x2
            · subst hz_eq; exact hrec.2.1 _ (h3.2.2 z3 (by omega) (by omega) hlpz hOz hwz)
            · exact hrec.2.2 z2 z3 (by omega) (by omega) hz3b hlpz hOz hwz
  have hgo1 : ∀ (x0 x1 : ℤ) (n1 : ℕ) (P : Vec4 → Prop) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)),
      Inv P e4 e6 ov → (∀ u, P u → u.1 < x0 ∨ (u.1 = x0 ∧ u.2.1 < x1)) →
      match enumBox4.go1 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b2 b3 x0 x1 n1 e4 e6 ov with
      | none => False
      | some (e4', e6', ov') =>
        Inv (fun u => P u ∨ (u.1 = x0 ∧ x1 ≤ u.2.1 ∧ u.2.1 < x1 + n1)) e4' e6' ov' ∧
        (∀ qv ∈ ov, qv ∈ ov') ∧
        (∀ z1 z2 z3 : ℤ, x1 ≤ z1 → z1 < x1 + n1 → z2.natAbs ≤ b2 → z3.natAbs ≤ b3 →
          let c : Vec4 := (x0, z1, z2, z3)
          isLexPos4 c = true →
          linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          l1Weight (linComb4 h c) ≤ wEvalMax →
          (l1Weight (linComb4 h c), c) ∈ ov') := by
    intro x0 x1 n1
    induction n1 generalizing x1 with
    | zero =>
      intro P e4 e6 ov hInv _
      simp only [enumBox4.go1]
      refine ⟨⟨hInv.1, fun c hc => ⟨Or.inl (hInv.2.1 c hc).1, (hInv.2.1 c hc).2⟩, hInv.2.2⟩,
        fun _ h => h, fun z1 _ _ h1 h2 => by omega⟩
    | succ n1' ih =>
      intro P e4 e6 ov hInv hP_lt
      unfold enumBox4.go1
      have h2 := hgo2 x0 x1 (-(b2 : ℤ)) (2 * b2 + 1) P e4 e6 ov hInv
        (fun u hu => by rcases hP_lt u hu with a | a; exact Or.inl a; exact Or.inr (Or.inl a))
      cases hm2 : enumBox4.go2 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b3 x0 x1 (-(b2 : ℤ)) (2 * b2 + 1) e4 e6 ov with
      | none => rw [hm2] at h2; exact h2
      | some res2 =>
        rw [hm2] at h2; dsimp only at h2 ⊢
        rcases res2 with ⟨e4_2, e6_2, ov_2⟩
        let P' : Vec4 → Prop := fun u => P u ∨ (u.1 = x0 ∧ u.2.1 = x1 ∧ -(b2 : ℤ) ≤ u.2.2.1 ∧ u.2.2.1 < -(b2 : ℤ) + (2 * b2 + 1 : ℕ))
        have hrec := ih (x1 + 1) P' e4_2 e6_2 ov_2 h2.1 (fun u hu => by
          rcases hu with hp | ⟨a1, a2, _, _⟩
          · rcases hP_lt u hp with b | ⟨b1, b2⟩; exact Or.inl b; exact Or.inr ⟨b1, by omega⟩
          · exact Or.inr ⟨a1, by omega⟩)
        cases hm1 : enumBox4.go1 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b2 b3 x0 (x1 + 1) n1' e4_2 e6_2 ov_2 with
        | none => rw [hm1] at hrec; exact hrec
        | some res1 =>
          rw [hm1] at hrec; dsimp only at hrec ⊢
          refine ⟨⟨hrec.1.1, fun u hu => ?_, hrec.1.2.2⟩,
            fun qv hqv => hrec.2.1 qv (h2.2.1 qv hqv), fun z1 z2 z3 hz1 hz1' hz2b hz3b hlpz hOz hwz => ?_⟩
          · refine ⟨?_, (hrec.1.2.1 u hu).2⟩
            rcases (hrec.1.2.1 u hu).1 with (hp | ⟨a1, a2, _, _⟩) | ⟨a1, a2, a3⟩
            · exact Or.inl hp
            · exact Or.inr ⟨a1, by omega, by omega⟩
            · exact Or.inr ⟨a1, by omega, by omega⟩
          · by_cases hz_eq : z1 = x1
            · subst hz_eq; exact hrec.2.1 _ (h2.2.2 z2 z3 (by omega) (by omega) hz3b hlpz hOz hwz)
            · exact hrec.2.2 z1 z2 z3 (by omega) (by omega) hz2b hz3b hlpz hOz hwz
  have hgo0 : ∀ (x0 : ℤ) (n0 : ℕ) (P : Vec4 → Prop) (e4 e6 : List Vec4) (ov : List (ℕ × Vec4)),
      Inv P e4 e6 ov → (∀ u, P u → u.1 < x0) →
      match enumBox4.go0 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b1 b2 b3 x0 n0 e4 e6 ov with
      | none => False
      | some (e4', e6', ov') =>
        Inv (fun u => P u ∨ (x0 ≤ u.1 ∧ u.1 < x0 + n0)) e4' e6' ov' ∧
        (∀ qv ∈ ov, qv ∈ ov') ∧
        (∀ z0 z1 z2 z3 : ℤ, x0 ≤ z0 → z0 < x0 + n0 → z1.natAbs ≤ b1 → z2.natAbs ≤ b2 → z3.natAbs ≤ b3 →
          let c : Vec4 := (z0, z1, z2, z3)
          isLexPos4 c = true →
          linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          l1Weight (linComb4 h c) ≤ wEvalMax →
          (l1Weight (linComb4 h c), c) ∈ ov') := by
    intro x0 n0
    induction n0 generalizing x0 with
    | zero =>
      intro P e4 e6 ov hInv _
      simp only [enumBox4.go0]
      refine ⟨⟨hInv.1, fun c hc => ⟨Or.inl (hInv.2.1 c hc).1, (hInv.2.1 c hc).2⟩, hInv.2.2⟩,
        fun _ h => h, fun z0 _ _ _ h1 h2 => by omega⟩
    | succ n0' ih =>
      intro P e4 e6 ov hInv hP_lt
      unfold enumBox4.go0
      have h1 := hgo1 x0 (-(b1 : ℤ)) (2 * b1 + 1) P e4 e6 ov hInv (fun u hu => Or.inl (hP_lt u hu))
      cases hm1 : enumBox4.go1 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b2 b3 x0 (-(b1 : ℤ)) (2 * b1 + 1) e4 e6 ov with
      | none => rw [hm1] at h1; exact h1
      | some res1 =>
        rw [hm1] at h1; dsimp only at h1 ⊢
        rcases res1 with ⟨e4_1, e6_1, ov_1⟩
        let P' : Vec4 → Prop := fun u => P u ∨ (u.1 = x0 ∧ -(b1 : ℤ) ≤ u.2.1 ∧ u.2.1 < -(b1 : ℤ) + (2 * b1 + 1 : ℕ))
        have hrec := ih (x0 + 1) P' e4_1 e6_1 ov_1 h1.1 (fun u hu => by
          rcases hu with hp | ⟨a1, _, _⟩
          · have := hP_lt u hp; omega
          · omega)
        cases hm0 : enumBox4.go0 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b1 b2 b3 (x0 + 1) n0' e4_1 e6_1 ov_1 with
        | none => rw [hm0] at hrec; exact hrec
        | some res0 =>
          rw [hm0] at hrec; dsimp only at hrec ⊢
          refine ⟨⟨hrec.1.1, fun u hu => ?_, hrec.1.2.2⟩,
            fun qv hqv => hrec.2.1 qv (h1.2.1 qv hqv), fun z0 z1 z2 z3 hz0 hz0' hz1b hz2b hz3b hlpz hOz hwz => ?_⟩
          · refine ⟨?_, (hrec.1.2.1 u hu).2⟩
            rcases (hrec.1.2.1 u hu).1 with (hp | ⟨a1, _, _⟩) | ⟨a1, a2⟩
            · exact Or.inl hp
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
          · by_cases hz_eq : z0 = x0
            · subst hz_eq; exact hrec.2.1 _ (h1.2.2 z1 z2 z3 (by omega) (by omega) hz2b hz3b hlpz hOz hwz)
            · exact hrec.2.2 z0 z1 z2 z3 (by omega) (by omega) hz1b hz2b hz3b hlpz hOz hwz
  unfold enumBox4
  have h0 := hgo0 (-(b0 : ℤ)) (2 * b0 + 1) (fun _ => False) [] [] []
    ⟨List.nodup_nil, by simp, by simp, by simp⟩ (fun _ h => False.elim h)
  cases hm : enumBox4.go0 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b1 b2 b3 (-(b0 : ℤ)) (2 * b0 + 1) [] [] [] with
  | none => rw [hm] at h0; exact h0
  | some res =>
    rw [hm] at h0
    refine ⟨h0.1.1, fun c hc => (h0.1.2.1 c hc).2, h0.1.2.2.1, h0.1.2.2.2,
      fun c hlp hb0 hb1 hb2 hb3 hOc hwc => ?_⟩
    exact h0.2.2 c.1 c.2.1 c.2.2.1 c.2.2.2 (by omega) (by omega) hb1 hb2 hb3 hlp hOc hwc

lemma minMask4_le {oddVecs : List (ℕ × Vec4)} {fvecs : List Vec4} {jw k q : ℕ} {v : Vec4}
    (hmem : (q, v) ∈ oddVecs) (hmk : parMask4 v = k) (hnf : v ∉ fvecs)
    (hjw3 : jw < 4 → v.2.2.2 = 0) (hjw2 : jw < 3 → v.2.2.1 = 0) (hjw1 : jw < 2 → v.2.1 = 0) :
    minMask4 oddVecs fvecs jw k ≤ q := by
  unfold minMask4
  let stepFn : ℕ → ℕ × Vec4 → ℕ := fun best qv =>
    if parMask4 qv.2 != k || qv.2 ∈ fvecs then best
    else if jw < 4 && qv.2.2.2.2 != 0 then best
    else if jw < 3 && qv.2.2.2.1 != 0 then best
    else if jw < 2 && qv.2.2.1 != 0 then best
    else if qv.1 < best then qv.1 else best
  have hfold : ∀ (l : List (ℕ × Vec4)) (init : ℕ),
      l.foldl stepFn init ≤ init ∧
      ∀ qv ∈ l, parMask4 qv.2 = k → qv.2 ∉ fvecs →
        (jw < 4 → qv.2.2.2.2 = 0) → (jw < 3 → qv.2.2.2.1 = 0) → (jw < 2 → qv.2.2.1 = 0) →
        l.foldl stepFn init ≤ qv.1 := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, by simp⟩
    | cons hd tl ih =>
      intro init; rw [List.foldl_cons]
      have hstep_le : stepFn init hd ≤ init := by dsimp only [stepFn]; split_ifs <;> omega
      have hrec := ih (stepFn init hd)
      refine ⟨le_trans hrec.1 hstep_le, fun qv hqv hm' hn' h4' h3' h2' => ?_⟩
      rcases List.mem_cons.mp hqv with rfl | htl
      · refine le_trans hrec.1 ?_
        dsimp only [stepFn]
        have h1 : (parMask4 qv.2 != k || decide (qv.2 ∈ fvecs)) = false := by simp [hm', hn']
        have h4 : (decide (jw < 4) && (qv.2.2.2.2 != 0)) = false := by
          by_cases hlt : jw < 4
          · simp [hlt, h4' hlt]
          · simp [hlt]
        have h3 : (decide (jw < 3) && (qv.2.2.2.1 != 0)) = false := by
          by_cases hlt : jw < 3
          · simp [hlt, h3' hlt]
          · simp [hlt]
        have h2 : (decide (jw < 2) && (qv.2.2.1 != 0)) = false := by
          by_cases hlt : jw < 2
          · simp [hlt, h2' hlt]
          · simp [hlt]
        simp only [h1, h4, h3, h2, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · exact hrec.2 qv htl hm' hn' h4' h3' h2'
  exact (hfold oddVecs 999).2 (q, v) hmem hmk hnf hjw3 hjw2 hjw1

lemma exists_mem_of_minMask4_le {oddVecs : List (ℕ × Vec4)} {fvecs : List Vec4} {jw k bound : ℕ}
    (hb : bound < 999) (hle : minMask4 oddVecs fvecs jw k ≤ bound) :
    ∃ qv ∈ oddVecs, qv.1 ≤ bound ∧ parMask4 qv.2 = k ∧ qv.2 ∉ fvecs ∧
      (jw < 4 → qv.2.2.2.2 = 0) ∧ (jw < 3 → qv.2.2.2.1 = 0) ∧ (jw < 2 → qv.2.2.1 = 0) := by
  unfold minMask4 at hle
  let stepFn : ℕ → ℕ × Vec4 → ℕ := fun best qv =>
    if parMask4 qv.2 != k || qv.2 ∈ fvecs then best
    else if jw < 4 && qv.2.2.2.2 != 0 then best
    else if jw < 3 && qv.2.2.2.1 != 0 then best
    else if jw < 2 && qv.2.2.1 != 0 then best
    else if qv.1 < best then qv.1 else best
  have hfold : ∀ (l : List (ℕ × Vec4)) (init : ℕ),
      l.foldl stepFn init < init →
      ∃ qv ∈ l, qv.1 ≤ l.foldl stepFn init ∧ parMask4 qv.2 = k ∧ qv.2 ∉ fvecs ∧
        (jw < 4 → qv.2.2.2.2 = 0) ∧ (jw < 3 → qv.2.2.2.1 = 0) ∧ (jw < 2 → qv.2.2.1 = 0) := by
    intro l
    induction l with
    | nil => intro init hlt; rw [List.foldl_nil] at hlt; omega
    | cons hd tl ih =>
      intro init hlt; rw [List.foldl_cons] at hlt ⊢
      by_cases hlt_tl : tl.foldl stepFn (stepFn init hd) < stepFn init hd
      · obtain ⟨qv, hmem, hrest⟩ := ih (stepFn init hd) hlt_tl
        exact ⟨qv, List.mem_cons_of_mem _ hmem, hrest⟩
      · have hstep_lt : stepFn init hd < init := by omega
        have hstep_eq : stepFn init hd = hd.1 ∧ parMask4 hd.2 = k ∧ hd.2 ∉ fvecs ∧
            (jw < 4 → hd.2.2.2.2 = 0) ∧ (jw < 3 → hd.2.2.2.1 = 0) ∧ (jw < 2 → hd.2.2.1 = 0) := by
          dsimp only [stepFn] at hstep_lt ⊢
          split_ifs at hstep_lt ⊢ with h1 h4 h3 h2 hq
          · omega
          · omega
          · omega
          · omega
          · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h1; push Not at h1; exact h1.1
            · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h1; push Not at h1; exact h1.2
            · intro hlt4; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h4; push Not at h4; exact h4 hlt4
            · intro hlt3; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h3; push Not at h3; exact h3 hlt3
            · intro hlt2; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h2; push Not at h2; exact h2 hlt2
          · omega
        exact ⟨hd, List.mem_cons_self .., by omega, hstep_eq.2⟩
  obtain ⟨qv, hm, hq, hrest⟩ := hfold oddVecs 999 (lt_of_le_of_lt hle hb)
  exact ⟨qv, hm, le_trans hq hle, hrest⟩

/-- Shared `countMasks4` cardinality bound on `K.filter (l1Weight · ≤ w)` for both `G4_3333` and `G4`. -/
lemma card_K_le_two_mul_countMasks4 {a wEvalMax : ℕ} {v : Fin a → ℕ} {h : Fin 4 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 4, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    {K : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y)
    {oddVecs : List (ℕ × Vec4)} {fvecs : List Vec4}
    (hfv : ∀ c ∈ fvecs, linComb4 h c ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    {jw w : ℕ} (hjw1 : 1 ≤ jw) (hjw4 : jw ≤ 4) (_hw : w ≤ wEvalMax)
    (hspan : ∀ x ∈ K, l1Weight x ≤ w →
      ∃ c : Vec4, isLexPos4 c = true ∧ (x = linComb4 h c ∨ x = -linComb4 h c) ∧
        (l1Weight x, c) ∈ oddVecs ∧
        (jw < 4 → c.2.2.2 = 0) ∧ (jw < 3 → c.2.2.1 = 0) ∧ (jw < 2 → c.2.1 = 0)) :
    (K.filter fun x => l1Weight x ≤ w).card ≤ 2 * countMasks4 oddVecs fvecs jw w := by
  classical
  have ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  let masks8 : Finset ℕ := {1, 2, 4, 7, 8, 11, 13, 14}
  let P : ℕ → Prop := fun k =>
    (k = 1 ∧ minMask4 oddVecs fvecs jw 1 ≤ w) ∨
    (k = 2 ∧ jw ≥ 2 ∧ minMask4 oddVecs fvecs jw 2 ≤ w) ∨
    (k = 4 ∧ jw ≥ 3 ∧ minMask4 oddVecs fvecs jw 4 ≤ w) ∨
    (k = 7 ∧ jw ≥ 3 ∧ minMask4 oddVecs fvecs jw 7 ≤ w) ∨
    (k = 8 ∧ jw ≥ 4 ∧ minMask4 oddVecs fvecs jw 8 ≤ w) ∨
    (k = 11 ∧ jw ≥ 4 ∧ minMask4 oddVecs fvecs jw 11 ≤ w) ∨
    (k = 13 ∧ jw ≥ 4 ∧ minMask4 oddVecs fvecs jw 13 ≤ w) ∨
    (k = 14 ∧ jw ≥ 4 ∧ minMask4 oddVecs fvecs jw 14 ≤ w)
  let S : Finset ℕ := masks8.filter P
  have hS_card : S.card ≤ countMasks4 oddVecs fvecs jw w := by
    unfold countMasks4
    rw [Finset.card_filter]
    have hsum : ∑ k ∈ masks8, (if P k then 1 else 0) =
        (if P 1 then 1 else 0) + (if P 2 then 1 else 0) + (if P 4 then 1 else 0) + (if P 7 then 1 else 0) +
        (if P 8 then 1 else 0) + (if P 11 then 1 else 0) + (if P 13 then 1 else 0) + (if P 14 then 1 else 0) := by
      simp only [masks8,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 7, 8, 11, 13, 14} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 7, 8, 11, 13, 14} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({7, 8, 11, 13, 14} : Finset ℕ)),
        Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 11, 13, 14} : Finset ℕ)),
        Finset.sum_insert (by decide : (8 : ℕ) ∉ ({11, 13, 14} : Finset ℕ)),
        Finset.sum_insert (by decide : (11 : ℕ) ∉ ({13, 14} : Finset ℕ)),
        Finset.sum_insert (by decide : (13 : ℕ) ∉ ({14} : Finset ℕ)),
        Finset.sum_singleton]; ring
    rw [hsum]
    have hp1 : (if P 1 then 1 else 0) = (if minMask4 oddVecs fvecs jw 1 ≤ w then 1 else 0) := by
      congr 1; simp [P]
    have hp2 : (if P 2 then 1 else 0) = (if (decide (jw ≥ 2) && decide (minMask4 oddVecs fvecs jw 2 ≤ w)) = true then 1 else 0) := by
      congr 1; simp [P]
    have hp4 : (if P 4 then 1 else 0) = (if (decide (jw ≥ 3) && decide (minMask4 oddVecs fvecs jw 4 ≤ w)) = true then 1 else 0) := by
      congr 1; simp [P]
    have hp7 : (if P 7 then 1 else 0) = (if (decide (jw ≥ 3) && decide (minMask4 oddVecs fvecs jw 7 ≤ w)) = true then 1 else 0) := by
      congr 1; simp [P]
    have hp8 : (if P 8 then 1 else 0) = (if (decide (jw ≥ 4) && decide (minMask4 oddVecs fvecs jw 8 ≤ w)) = true then 1 else 0) := by
      congr 1; simp [P]
    have hp11 : (if P 11 then 1 else 0) = (if (decide (jw ≥ 4) && decide (minMask4 oddVecs fvecs jw 11 ≤ w)) = true then 1 else 0) := by
      congr 1; simp [P]
    have hp13 : (if P 13 then 1 else 0) = (if (decide (jw ≥ 4) && decide (minMask4 oddVecs fvecs jw 13 ≤ w)) = true then 1 else 0) := by
      congr 1; simp [P]
    have hp14 : (if P 14 then 1 else 0) = (if (decide (jw ≥ 4) && decide (minMask4 oddVecs fvecs jw 14 ≤ w)) = true then 1 else 0) := by
      congr 1; simp [P]
    rw [hp1, hp2, hp4, hp7, hp8, hp11, hp13, hp14]
  have hK_le := card_K_le_two_mul_masks hh_li (S := K.filter fun x => l1Weight x ≤ w)
    (fun x hx y hy hsv => by
      apply hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      ext t; have ht' := congrFun hsv t
      have hxt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx).1)).1).1 t
      have hyt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hy).1)).1).1 t
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [suppVec] at ht'
      rcases hxt with a|a|a <;> rcases hyt with b|b|b <;> simp_all)
    (Mset := S) (by
      intro x hxF
      have hxK := (Finset.mem_filter.mp hxF).1
      have hxw := (Finset.mem_filter.mp hxF).2
      obtain ⟨c, _, hpm, hmem, hc3, hc2, hc1⟩ := hspan x hxK hxw
      have hlcO : linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
        have hxO := hK_sub hxK
        rcases hpm with rfl | rfl
        · exact hxO
        · rw [Finset.mem_filter] at hxO ⊢
          refine ⟨mem_ternaryRels.mpr ⟨fun i => by
            have := (mem_ternaryRels.mp hxO.1).1 i; simp only [Pi.neg_apply] at this; omega, ?_⟩, ?_⟩
          · have ho := (mem_ternaryRels.mp hxO.1).2
            have : ∑ i : Fin a, (-linComb4 h c) i * (v i : ℤ) = -(∑ i : Fin a, linComb4 h c i * (v i : ℤ)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
            linarith
          · simpa [l1Weight, Int.natAbs_neg] using hxO.2
      have hcf : c ∉ fvecs := fun hcf => hfv c hcf hlcO
      have hle_m := minMask4_le hmem rfl hcf hc3 hc2 hc1
      refine ⟨if x = linComb4 h c then vec4ToFn c else -vec4ToFn c, ?_, ?_⟩
      · by_cases h1' : x = linComb4 h c
        · simp only [h1', ↓reduceIte]; rfl
        · simp only [h1', ↓reduceIte]
          have hneg_x : x = -linComb4 h c := hpm.resolve_left h1'
          rw [hneg_x]; ext t; simp [linComb4, Fin.sum_univ_four]
      · have hpm_eq : parMask (if x = linComb4 h c then vec4ToFn c else -vec4ToFn c) = parMask4 c := by
          split_ifs
          · exact (parMask4_eq c).symm
          · rw [parMask_neg]; exact (parMask4_eq c).symm
        rw [hpm_eq]
        have hodd_c := linComb_odd_coords (c := vec4ToFn c) ht (fun i => (Finset.mem_filter.mp (hh_O i)).2)
          (mem_ternaryRels.mp (Finset.mem_filter.mp hlcO).1).1 (Finset.mem_filter.mp hlcO).2
        rw [Fin.sum_univ_four] at hodd_c
        simp only [vec4ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hodd_c
        have hle_w : minMask4 oddVecs fvecs jw (parMask4 c) ≤ w := le_trans hle_m hxw
        have hge2_of : c.2.1.natAbs % 2 = 1 → jw ≥ 2 := fun h1 => by
          by_contra hlt; have := hc1 (by omega); simp [this] at h1
        have hge3_of : c.2.2.1.natAbs % 2 = 1 → jw ≥ 3 := fun h1 => by
          by_contra hlt; have := hc2 (by omega); simp [this] at h1
        have hge4_of : c.2.2.2.natAbs % 2 = 1 → jw ≥ 4 := fun h1 => by
          by_contra hlt; have := hc3 (by omega); simp [this] at h1
        rcases Nat.mod_two_eq_zero_or_one c.1.natAbs with m0 | m0 <;>
        rcases Nat.mod_two_eq_zero_or_one c.2.1.natAbs with m1 | m1 <;>
        rcases Nat.mod_two_eq_zero_or_one c.2.2.1.natAbs with m2 | m2 <;>
        rcases Nat.mod_two_eq_zero_or_one c.2.2.2.natAbs with m3 | m3
        all_goals
          try (omega)
        all_goals
          unfold parMask4 at hle_w ⊢; rw [m0, m1, m2, m3] at hle_w ⊢; norm_num at hle_w ⊢
          simp only [S, masks8, P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hle_w ⊢
        · exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, hge4_of m3, hle_w⟩))))⟩
        · exact ⟨by decide, Or.inr (Or.inr (Or.inl ⟨trivial, hge3_of m2, hle_w⟩))⟩
        · exact ⟨by decide, Or.inr (Or.inl ⟨trivial, hge2_of m1, hle_w⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, hge4_of m3, hle_w⟩))))))⟩
        · exact ⟨by decide, Or.inl ⟨trivial, hle_w⟩⟩
        · exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, hge4_of m3, hle_w⟩))))))⟩
        · exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, hge4_of m3, hle_w⟩)))))⟩
        · exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, hge3_of m2, hle_w⟩)))⟩)
  exact le_trans hK_le (Nat.mul_le_mul_left 2 hS_card)

/-- Shared Cramer `4×4` box bound on `Fin 4`: if `intNormSq (linComb4 h c) ≤ wEvalMax`, then `|c_i| ≤ b_i`. -/
lemma cramer_box4 {a d0 d1 d2 d3 wEvalMax : ℕ} {g01 g02 g03 g12 g13 g23 : ℤ} {h : Fin 4 → Fin a → ℤ}
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (hdet_pos : 0 < (adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1)
    (hc00_nn : 0 ≤ detSym3 d1 d2 d3 g12 g13 g23)
    (hc11_nn : 0 ≤ detSym3 d0 d2 d3 g02 g03 g23)
    (hc22_nn : 0 ≤ detSym3 d0 d1 d3 g01 g03 g13)
    (hc33_nn : 0 ≤ detSym3 d0 d1 d2 g01 g02 g12)
    (c : Vec4) (hle : intNormSq (linComb4 h c) ≤ wEvalMax) :
    let det := (adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1
    c.1.natAbs ≤ Nat.sqrt (wEvalMax * (detSym3 d1 d2 d3 g12 g13 g23).toNat / det.toNat) ∧
    c.2.1.natAbs ≤ Nat.sqrt (wEvalMax * (detSym3 d0 d2 d3 g02 g03 g23).toNat / det.toNat) ∧
    c.2.2.1.natAbs ≤ Nat.sqrt (wEvalMax * (detSym3 d0 d1 d3 g01 g03 g13).toNat / det.toNat) ∧
    c.2.2.2.natAbs ≤ Nat.sqrt (wEvalMax * (detSym3 d0 d1 d2 g01 g02 g12).toNat / det.toNat) := by
  have hd_dot : dotZ (h 0) (h 0) = d0 ∧ dotZ (h 1) (h 1) = d1 ∧ dotZ (h 2) (h 2) = d2 ∧ dotZ (h 3) (h 3) = d3 :=
    ⟨by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 3), hd.2.2.2]⟩
  have hdet_eq : (gramMatZ h).det = (adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1 := by
    rw [gramMatZ_det_fin4, hd_dot.1, hd_dot.2.1, hd_dot.2.2.1, hd_dot.2.2.2,
        hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
  have hcof_eq : ∀ i : Fin 4,
      (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det =
        match i with
        | ⟨0, _⟩ => detSym3 d1 d2 d3 g12 g13 g23
        | ⟨1, _⟩ => detSym3 d0 d2 d3 g02 g03 g23
        | ⟨2, _⟩ => detSym3 d0 d1 d3 g01 g03 g13
        | ⟨3, _⟩ => detSym3 d0 d1 d2 g01 g02 g12 := fun i => by
    fin_cases i
    · rw [gramMatZ_det_fin3]; simp [skipFin, hd_dot.2.1, hd_dot.2.2.1, hd_dot.2.2.2, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
    · rw [gramMatZ_det_fin3]; simp [skipFin, hd_dot.1, hd_dot.2.2.1, hd_dot.2.2.2, hg.2.1, hg.2.2.1, hg.2.2.2.2.2]
    · rw [gramMatZ_det_fin3]; simp [skipFin, hd_dot.1, hd_dot.2.1, hd_dot.2.2.2, hg.1, hg.2.2.1, hg.2.2.2.2.1]
    · rw [gramMatZ_det_fin3]; simp [skipFin, hd_dot.1, hd_dot.2.1, hd_dot.2.2.1, hg.1, hg.2.1, hg.2.2.2.1]
  set det := (adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1
  have hbd : ∀ i : Fin 4, (vec4ToFn c i).natAbs ≤
      Nat.sqrt (wEvalMax * (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det.toNat / det.toNat) := fun i => by
    have hcr := gramMat_cramer_cofactor_bound h (vec4ToFn c) i
    rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast, hdet_eq] at hcr
    have hcrZ : det * (vec4ToFn c i : ℤ) ^ 2 ≤
        (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det * (intNormSq (linComb4 h c) : ℤ) := by
      exact_mod_cast hcr
    have hcof_nn : 0 ≤ (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det := by
      rw [hcof_eq i]; fin_cases i <;> assumption
    have h1 : det * ((vec4ToFn c i).natAbs : ℤ) ^ 2 ≤
        (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det * (wEvalMax : ℤ) := by
      rw [Int.natAbs_sq]
      exact le_trans hcrZ (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) hcof_nn)
    have h2 : (det.toNat : ℤ) = det := Int.toNat_of_nonneg (by omega)
    have h3 : ((gramMatZ (fun j : Fin 3 => h (skipFin i j))).det.toNat : ℤ) =
        (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det := Int.toNat_of_nonneg hcof_nn
    have hsqN : det.toNat * (vec4ToFn c i).natAbs ^ 2 ≤
        (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det.toNat * wEvalMax := by
      have h4 : (((det.toNat * (vec4ToFn c i).natAbs ^ 2 : ℕ) : ℤ)) ≤
          (((gramMatZ (fun j : Fin 3 => h (skipFin i j))).det.toNat * wEvalMax : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, h2, h3]; exact h1
      exact_mod_cast h4
    exact natAbs_le_sqrt_of_sq_mul_le (by omega) (by simpa [mul_comm] using hsqN)
  exact ⟨by simpa [vec4ToFn, hcof_eq 0] using hbd 0,
         by simpa [vec4ToFn, hcof_eq 1] using hbd 1,
         by simpa [vec4ToFn, hcof_eq 2] using hbd 2,
         by simpa [vec4ToFn, hcof_eq 3] using hbd 3⟩

/-- Shared `3×3` cofactor positivity & Fischer bound for any `4×4` Gram matrix. -/
lemma cofactors4_props {a d0 d1 d2 d3 detMin : ℕ} {g01 g02 g03 g12 g13 g23 : ℤ}
    {v : Fin a → ℕ} {h : Fin 4 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 4, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (hdet_ge : (detMin : ℤ) ≤ (gramMatZ h).det) (hdet_pos : 0 < detMin) :
    (0 < detSym3 d1 d2 d3 g12 g13 g23 ∧ (detMin : ℤ) ≤ detSym3 d1 d2 d3 g12 g13 g23 * d0) ∧
    (0 < detSym3 d0 d2 d3 g02 g03 g23 ∧ (detMin : ℤ) ≤ detSym3 d0 d2 d3 g02 g03 g23 * d1) ∧
    (0 < detSym3 d0 d1 d3 g01 g03 g13 ∧ (detMin : ℤ) ≤ detSym3 d0 d1 d3 g01 g03 g13 * d2) ∧
    (0 < detSym3 d0 d1 d2 g01 g02 g12 ∧ (detMin : ℤ) ≤ detSym3 d0 d1 d2 g01 g02 g12 * d3) ∧
    (detMin : ℤ) ≤ (adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1 := by
  have ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  have hd_dot : dotZ (h 0) (h 0) = d0 ∧ dotZ (h 1) (h 1) = d1 ∧ dotZ (h 2) (h 2) = d2 ∧ dotZ (h 3) (h 3) = d3 :=
    ⟨by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 3), hd.2.2.2]⟩
  have hdet_eq : (gramMatZ h).det = (adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1 := by
    rw [gramMatZ_det_fin4, hd_dot.1, hd_dot.2.1, hd_dot.2.2.1, hd_dot.2.2.2,
        hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
  have h1i : ∀ i : Fin 4, (detMin : ℤ) ≤ (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det * (l1Weight (h i) : ℤ) ∧
      0 < (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det := fun i => by
    have h1 := gramMat_det_le_cofactor_mul_diag h i
    rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast, intNormSq_eq_l1Weight_of_ternary (ht i)] at h1
    have h1Z : (gramMatZ h).det ≤ (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det * (l1Weight (h i) : ℤ) := by
      exact_mod_cast h1
    have hge := le_trans hdet_ge h1Z
    have hdi : 0 < (l1Weight (h i) : ℤ) := by obtain ⟨m, hm⟩ := (Finset.mem_filter.mp (hh_O i)).2; omega
    exact ⟨hge, by nlinarith⟩
  have hc0 := h1i 0; rw [gramMatZ_det_fin3, hd.1] at hc0
  simp [skipFin, hd_dot.2.1, hd_dot.2.2.1, hd_dot.2.2.2,
    hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2] at hc0
  have hc1 := h1i 1; rw [gramMatZ_det_fin3, hd.2.1] at hc1
  simp [skipFin, hd_dot.1, hd_dot.2.2.1, hd_dot.2.2.2,
    hg.2.1, hg.2.2.1, hg.2.2.2.2.2] at hc1
  have hc2 := h1i 2; rw [gramMatZ_det_fin3, hd.2.2.1] at hc2
  simp [skipFin, hd_dot.1, hd_dot.2.1, hd_dot.2.2.2,
    hg.1, hg.2.2.1, hg.2.2.2.2.1] at hc2
  have hc3 := h1i 3; rw [gramMatZ_det_fin3, hd.2.2.2] at hc3
  simp [skipFin, hd_dot.1, hd_dot.2.1, hd_dot.2.2.1,
    hg.1, hg.2.1, hg.2.2.2.1] at hc3
  exact ⟨⟨hc0.2, hc0.1⟩, ⟨hc1.2, hc1.1⟩, ⟨hc2.2, hc2.1⟩, ⟨hc3.2, hc3.1⟩, hdet_eq ▸ hdet_ge⟩

end Vec4Primitives

/-! ## §2. `exactGram4_3333_v5` Checker & Soundness Proof -/

section ExactGram4333

@[inline] def gEntry4 (d0 d1 d2 d3 : ℕ) (g01 g02 g03 g12 g13 g23 : ℤ) (i j : Fin 4) : ℤ :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => d0 | ⟨0, _⟩, ⟨1, _⟩ => g01 | ⟨0, _⟩, ⟨2, _⟩ => g02 | ⟨0, _⟩, ⟨3, _⟩ => g03
  | ⟨1, _⟩, ⟨0, _⟩ => g01 | ⟨1, _⟩, ⟨1, _⟩ => d1 | ⟨1, _⟩, ⟨2, _⟩ => g12 | ⟨1, _⟩, ⟨3, _⟩ => g13
  | ⟨2, _⟩, ⟨0, _⟩ => g02 | ⟨2, _⟩, ⟨1, _⟩ => g12 | ⟨2, _⟩, ⟨2, _⟩ => d2 | ⟨2, _⟩, ⟨3, _⟩ => g23
  | ⟨3, _⟩, ⟨0, _⟩ => g03 | ⟨3, _⟩, ⟨1, _⟩ => g13 | ⟨3, _⟩, ⟨2, _⟩ => g23 | ⟨3, _⟩, ⟨3, _⟩ => d3

@[inline] def ordPair4 (i j : Fin 4) : Fin 4 × Fin 4 :=
  if i.1 < j.1 then (i, j) else (j, i)

@[inline] def pairVec4 (i j : Fin 4) (s : ℤ) : Vec4 :=
  (if i == 0 then 1 else if j == 0 then s else 0,
   if i == 1 then 1 else if j == 1 then s else 0,
   if i == 2 then 1 else if j == 2 then s else 0,
   if i == 3 then 1 else if j == 3 then s else 0)

def checkAssign3333 (nOdd dNum dDen wEvalMax : ℕ) (g01 g02 g03 g12 g13 g23 : ℤ)
    (jwFn mBase : ℕ → ℕ) (m4 d0_e4_tot : ℕ) (oddVecs : List (ℕ × Vec4))
    (orthEdges : List (Fin 4 × Fin 4)) (assign : ℕ) : Bool :=
  let gE := gEntry4 3 3 3 3 g01 g02 g03 g12 g13 g23
  let pairsIdx := orthEdges.zip (List.range orthEdges.length)
  let ovSet := pairsIdx.filterMap fun pb => if (assign >>> pb.2) &&& 1 == 1 then some pb.1 else none
  let disjSet := pairsIdx.filterMap fun pb => if (assign >>> pb.2) &&& 1 == 0 then some pb.1 else none
  let triples : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) := [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 3, 1), (1, 2, 3, 0)]
  let impossible := triples.any fun (a0, b0, c0, _) =>
    let es := [(a0, b0), (a0, c0), (b0, c0)]
    let zs := es.filter fun e => gE e.1 e.2 == 0
    zs.length == 3 && (zs.filter fun e => e ∈ ovSet).length ≥ 2
  if impossible then true
  else
    let forbidVecs : List Vec4 := triples.flatMap fun (a0, b0, c0, tOut) =>
      let es := [(a0, b0), (a0, c0), (b0, c0)]
      let zs := es.filter fun e => gE e.1 e.2 == 0
      if zs.length == 2 && zs.all (fun e => e ∈ ovSet) then
        let mskT := (1 <<< a0.1) + (1 <<< b0.1) + (1 <<< c0.1)
        oddVecs.filterMap fun qv =>
          let v := qv.2
          if parMask4 v == mskT &&
              (vec4ToFn v tOut == 0) &&
              (vec4ToFn v a0).natAbs == 1 && (vec4ToFn v b0).natAbs == 1 && (vec4ToFn v c0).natAbs == 1
          then some v else none
      else []
    let d0_e6 := d0Unit nOdd dNum dDen 6 3
    let d0_e6_tot := (disjSet.map fun (i, j) =>
      let hits := ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
        ki == i || ki == j ||
        gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
        gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length
      2 * hits * d0_e6).sum
    let n_e6 := 2 * disjSet.length
    let mA : ℕ → ℕ := fun w =>
      let jw := jwFn w
      if jw == 0 then 0
      else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs forbidVecs jw w)
      else mBase w
    let ab := r6AbelSum nOdd dNum dDen mA
    let mk := abelMInt nOdd mA
    -- 100%-sound 3D-subspan `has3_8`: some 3D subspan `{a0,b0,c0}` omitting `tOut` has a 4th weight-3 vector!
    let has3_8 : Bool := ([(7, (3 : Fin 4)), (11, 2), (13, 1), (14, 0)] : List (ℕ × Fin 4)).any fun (km, tOut) =>
      oddVecs.any fun qv =>
        parMask4 qv.2 == km && qv.1 ≤ 3 && vec4ToFn qv.2 tOut == 0 && !(qv.2 ∈ forbidVecs)
    let (seN, seC) := if has3_8 then (3, 10) else (1, 4)
    dedupExactMkOk ab mk nOdd dNum dDen m4 n_e6 (d0_e4_tot + d0_e6_tot) seN seC

def checkMat4_3333 (nOdd dNum dDen detMin wEvalMax : ℕ)
    (jwFn mBase : ℕ → ℕ) (g01 g02 g03 g12 g13 g23 : ℤ) : Bool :=
  let c33 := detSym3 3 3 3 g01 g02 g12
  let c22 := detSym3 3 3 3 g01 g03 g13
  let c11 := detSym3 3 3 3 g02 g03 g23
  let c00 := detSym3 3 3 3 g12 g13 g23
  if c33 ≤ 0 || c33 * 3 < (detMin : ℤ) then true
  else if c22 ≤ 0 || c22 * 3 < (detMin : ℤ) then true
  else if c11 ≤ 0 || c11 * 3 < (detMin : ℤ) then true
  else if c00 ≤ 0 || c00 * 3 < (detMin : ℤ) then true
  else
    let det := (adjSym4 3 3 3 3 g01 g02 g03 g12 g13 g23).1
    if det < (detMin : ℤ) then true
    else
      let b0 := Nat.sqrt (wEvalMax * c00.toNat / det.toNat)
      let b1 := Nat.sqrt (wEvalMax * c11.toNat / det.toNat)
      let b2 := Nat.sqrt (wEvalMax * c22.toNat / det.toNat)
      let b3 := Nat.sqrt (wEvalMax * c33.toNat / det.toNat)
      match enumBox4 3 3 3 3 g01 g02 g03 g12 g13 g23 wEvalMax b0 b1 b2 b3 with
      | none => true
      | some (e4Vecs, _, oddVecs) =>
        let m4 := e4Vecs.length
        let d0_e4_tot := (e4Vecs.map (d0For4 nOdd dNum dDen 4 3 3 3 3 g01 g02 g03 g12 g13 g23)).sum
        let gE := gEntry4 3 3 3 3 g01 g02 g03 g12 g13 g23
        let orthEdges := ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)).filter
          fun e => gE e.1 e.2 == 0
        allNatRange 0 (2 ^ orthEdges.length) fun assign =>
          checkAssign3333 nOdd dNum dDen wEvalMax g01 g02 g03 g12 g13 g23 jwFn mBase m4 d0_e4_tot oddVecs orthEdges assign

/-- Pure-kernel specialized `[3, 3, 3, 3, ...]` `4×4` Gram certifier (`exactGram4_3333_v5`). -/
def exactGram4_3333_v5 (a T dNum dDen : ℕ) (s : List ℕ) : Bool :=
  let p := s.foldl (· * ·) 1
  if decide (4 * T < p) || decide (s.length < 4) then false
  else if s.take 4 != [3, 3, 3, 3] then false
  else
    let nOdd := a - 1 + a % 2
    if decide (nOdd < 7) || decide (nOdd > 21) then false
    else
      let pTail := (s.drop 4).prod
      if pTail == 0 then false
      else
        let detMin := T / pTail + 1
        if detMin > 81 then true
        else
          let jwFn : ℕ → ℕ := fun w => (s.filter (· ≤ w)).length
          let wEvalMax : ℕ :=
            if jwFn 9 == 4 && 9 ≤ nOdd then 9
            else if jwFn 7 == 4 && 7 ≤ nOdd then 7
            else if jwFn 5 == 4 && 5 ≤ nOdd then 5
            else if jwFn 3 == 4 then 3
            else 0
          if wEvalMax == 0 then false
          else
            let mBase := cumKBound a s
            allNatRange 0 2 fun g01 =>
              allNatRange 0 2 fun g02 =>
                let lo12 : ℤ := if g01 == 0 then 0 else -1
                let len12 : ℕ := if g01 == 0 then 2 else 3
                allIntRange lo12 len12 fun g12 =>
                  let c33 := detSym3 3 3 3 g01 g02 g12
                  if c33 ≤ 0 || c33 * 3 < (detMin : ℤ) then true
                  else
                    allNatRange g02 (2 - g02) fun g03 =>
                      allIntRange (-1) 3 fun g13 =>
                        let c22 := detSym3 3 3 3 g01 g03 g13
                        if c22 ≤ 0 || c22 * 3 < (detMin : ℤ) then true
                        else
                          allIntRange (-1) 3 fun g23 =>
                            checkMat4_3333 nOdd dNum dDen detMin wEvalMax jwFn mBase
                              (g01 : ℤ) (g02 : ℤ) (g03 : ℤ) g12 g13 g23

/-! ### Soundness Proof for `exactGram4_3333_v5` -/

private lemma gEntry4_eq {a d0 d1 d2 d3 : ℕ} {g01 g02 g03 g12 g13 g23 : ℤ} {h : Fin 4 → Fin a → ℤ}
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (i j : Fin 4) :
    gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 i j = dotZ (h i) (h j) := by
  have hd_dot : dotZ (h 0) (h 0) = d0 ∧ dotZ (h 1) (h 1) = d1 ∧ dotZ (h 2) (h 2) = d2 ∧ dotZ (h 3) (h 3) = d3 :=
    ⟨by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2.1],
     by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 3), hd.2.2.2]⟩
  have hsym : ∀ u w : Fin 4, dotZ (h w) (h u) = dotZ (h u) (h w) := fun u w => by
    unfold dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have h10 : dotZ (h 1) (h 0) = g01 := (hsym 0 1).trans hg.1
  have h20 : dotZ (h 2) (h 0) = g02 := (hsym 0 2).trans hg.2.1
  have h30 : dotZ (h 3) (h 0) = g03 := (hsym 0 3).trans hg.2.2.1
  have h21 : dotZ (h 2) (h 1) = g12 := (hsym 1 2).trans hg.2.2.2.1
  have h31 : dotZ (h 3) (h 1) = g13 := (hsym 1 3).trans hg.2.2.2.2.1
  have h32 : dotZ (h 3) (h 2) = g23 := (hsym 2 3).trans hg.2.2.2.2.2
  fin_cases i <;> fin_cases j <;>
    simp [gEntry4, hd_dot.1, hd_dot.2.1, hd_dot.2.2.1, hd_dot.2.2.2,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2,
      h10, h20, h30, h21, h31, h32]

private lemma bit_sum_pow2_test {n : ℕ} (P : ℕ → Bool) :
    let m := ∑ b ∈ Finset.range n, if P b then 2 ^ b else 0
    m < 2 ^ n ∧ ∀ b < n, ((m >>> b) &&& 1 = 1 ↔ P b = true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ]
    set m0 := ∑ b ∈ Finset.range n, if P b then 2 ^ b else 0
    have hm0_lt : m0 < 2 ^ n := ih.1
    refine ⟨by split_ifs <;> simp [Nat.pow_succ] <;> omega, fun b hb => ?_⟩
    have hdiv_add : ∀ k : ℕ, (m0 + if P n then 2 ^ n else 0) >>> k =
        (m0 + if P n then 2 ^ n else 0) / 2 ^ k := fun k => Nat.shiftRight_eq_div_pow _ k
    rw [hdiv_add, Nat.and_one_is_mod]
    by_cases hbn : b = n
    · subst hbn
      by_cases hPn : P b = true
      · simp only [hPn, ↓reduceIte]
        have hq : (m0 + 2 ^ b) / 2 ^ b = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hm0_lt]
        simp [hq]
      · have hPf : P b = false := Bool.eq_false_iff.mpr hPn
        simp only [hPf, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.div_eq_of_lt hm0_lt]
        simp
    · have hblt : b < n := by omega
      have hpow : 2 ^ n = 2 ^ b * (2 * 2 ^ (n - b - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hmod : ((m0 + if P n then 2 ^ n else 0) / 2 ^ b) % 2 = (m0 / 2 ^ b) % 2 := by
        split_ifs
        · rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]; omega
        · simp
      rw [hmod, ← Nat.and_one_is_mod, ← Nat.shiftRight_eq_div_pow]
      exact ih.2 b hblt

set_option maxHeartbeats 1000000 in
lemma checkMat4_3333_sound {a nOdd dNum dDen detMin wEvalMax : ℕ} {g01 g02 g03 g12 g13 g23 : ℤ}
    {jwFn mBase : ℕ → ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : δ < (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    (hO_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {h : Fin 4 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 4, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hd : l1Weight (h 0) = 3 ∧ l1Weight (h 1) = 3 ∧ l1Weight (h 2) = 3 ∧ l1Weight (h 3) = 3)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (hdet_ge : (detMin : ℤ) ≤ (gramMatZ h).det) (hdet_pos : 0 < detMin)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y)
    (hK_h : ∀ i : Fin 4, ∃ y ∈ K, supp y = supp (h i))
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), e ∈ Epos ∨ -e ∈ Epos)
    (hEpos_anti : ∀ e ∈ Epos, -e ∉ Epos)
    (hE_sum : ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e =
      ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e)
    (hdedup :
      let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
      let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
      let S_K := ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x
      let M_K := ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x
      let D0 : (Fin a → ℤ) → ℝ := fun e =>
        ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
          2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
      (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤
      S_K + ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e))
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mBase w)
    (hjw_zero : ∀ w, jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0)
    (hspan_jw4 : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 4 → w ≤ wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec4, x = linComb4 h c ∧
          (jwFn w < 4 → c.2.2.2 = 0) ∧ (jwFn w < 3 → c.2.2.1 = 0) ∧ (jwFn w < 2 → c.2.1 = 0))
    (hchk : checkMat4_3333 nOdd dNum dDen detMin wEvalMax jwFn mBase g01 g02 g03 g12 g13 g23 = true) :
    False := by
  classical
  have ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  have hw3 : ∀ i : Fin 4, l1Weight (h i) = 3 := fun i => by fin_cases i <;> simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  obtain ⟨hc00, hc11, hc22, hc33, hdet_ge'⟩ := cofactors4_props hh_O hd hg hdet_ge hdet_pos
  norm_cast at hc00 hc11 hc22 hc33 hdet_ge'
  unfold checkMat4_3333 at hchk; dsimp only at hchk
  have hf33 : (decide (detSym3 3 3 3 g01 g02 g12 ≤ 0) || decide (detSym3 3 3 3 g01 g02 g12 * 3 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hf22 : (decide (detSym3 3 3 3 g01 g03 g13 ≤ 0) || decide (detSym3 3 3 3 g01 g03 g13 * 3 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hf11 : (decide (detSym3 3 3 3 g02 g03 g23 ≤ 0) || decide (detSym3 3 3 3 g02 g03 g23 * 3 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hf00 : (decide (detSym3 3 3 3 g12 g13 g23 ≤ 0) || decide (detSym3 3 3 3 g12 g13 g23 * 3 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hfdet : ¬ ((adjSym4 3 3 3 3 g01 g02 g03 g12 g13 g23).1 < (detMin : ℤ)) := by omega
  simp only [hf33, hf22, hf11, hf00, hfdet, Bool.false_eq_true, ↓reduceIte] at hchk
  set det := (adjSym4 3 3 3 3 g01 g02 g03 g12 g13 g23).1
  set b0 := Nat.sqrt (wEvalMax * (detSym3 3 3 3 g12 g13 g23).toNat / det.toNat)
  set b1 := Nat.sqrt (wEvalMax * (detSym3 3 3 3 g02 g03 g23).toNat / det.toNat)
  set b2 := Nat.sqrt (wEvalMax * (detSym3 3 3 3 g01 g03 g13).toNat / det.toNat)
  set b3 := Nat.sqrt (wEvalMax * (detSym3 3 3 3 g01 g02 g12).toNat / det.toNat)
  have henum := enumBox4_spec (wEvalMax := wEvalMax) (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
    hv_pos hv_inj hh_O hh_li hd hg (fun _ _ _ => ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, le_rfl⟩)
  cases hm : enumBox4 3 3 3 3 g01 g02 g03 g12 g13 g23 wEvalMax b0 b1 b2 b3 with
  | none => rw [hm] at henum; exact henum
  | some res =>
    rw [hm] at henum hchk
    rcases res with ⟨e4Vecs, _, oddVecs⟩
    obtain ⟨he4_nd, he4_ok, _, hov_ok, hov_cov⟩ := henum
    set gE := gEntry4 3 3 3 3 g01 g02 g03 g12 g13 g23
    have hgE_eq : ∀ i j : Fin 4, gE i j = dotZ (h i) (h j) := gEntry4_eq hd ht hg
    set orthEdges := ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)).filter
      fun e => gE e.1 e.2 == 0
    have horth_nd : orthEdges.Nodup := (by decide : ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)).Nodup).filter _
    have horth_mem : ∀ e : Fin 4 × Fin 4, e ∈ orthEdges ↔ e.1.1 < e.2.1 ∧ dotZ (h e.1) (h e.2) = 0 := fun ⟨i, j⟩ => by
      simp only [orthEdges, List.mem_filter, beq_iff_eq, hgE_eq]
      fin_cases i <;> fin_cases j <;> simp
    -- Pick the ACTUAL `assign` encoding `(supp (h i) ∩ supp (h j)).card = 2` for each `orthEdges[b]`!
    let P_ov : ℕ → Bool := fun b =>
      match orthEdges[b]? with
      | some e => decide ((supp (h e.1) ∩ supp (h e.2)).card = 2)
      | none => false
    let assign := ∑ b ∈ Finset.range orthEdges.length, if P_ov b then 2 ^ b else 0
    have ⟨hassign_lt, hassign_bit⟩ := bit_sum_pow2_test (n := orthEdges.length) P_ov
    have hchkA := allNatRange_spec hchk assign (Nat.zero_le _) (by simpa using hassign_lt)
    unfold checkAssign3333 at hchkA
    dsimp only at hchkA
    set pairsIdx := orthEdges.zip (List.range orthEdges.length)
    set ovSet := pairsIdx.filterMap fun pb => if (assign >>> pb.2) &&& 1 == 1 then some pb.1 else none
    set disjSet := pairsIdx.filterMap fun pb => if (assign >>> pb.2) &&& 1 == 0 then some pb.1 else none
    have hpairs_iff : ∀ e b, (e, b) ∈ pairsIdx ↔ ∃ hb : b < orthEdges.length, orthEdges[b] = e := fun e b => by
      simp only [pairsIdx, List.mem_iff_getElem, List.length_zip, List.length_range, min_self, List.getElem_zip,
        List.getElem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨i, hi, he1, rfl⟩; exact ⟨hi, he1⟩
      · rintro ⟨hb, rfl⟩; exact ⟨b, hb, rfl, rfl⟩
    have hov_iff : ∀ e : Fin 4 × Fin 4, e ∈ ovSet ↔ e ∈ orthEdges ∧ (supp (h e.1) ∩ supp (h e.2)).card = 2 := fun e => by
      simp only [ovSet, List.mem_filterMap]
      constructor
      · rintro ⟨⟨e', b⟩, hmem, hsome⟩
        obtain ⟨hb, rfl⟩ := (hpairs_iff e' b).mp hmem
        split_ifs at hsome with hbit
        injection hsome with heq; subst heq
        have hP := (hassign_bit b hb).mp (by simpa using hbit)
        simp only [P_ov, List.getElem?_eq_getElem hb, decide_eq_true_eq] at hP
        exact ⟨List.getElem_mem hb, hP⟩
      · rintro ⟨he, hcard2⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp he
        have hP : P_ov b = true := by simp [P_ov, List.getElem?_eq_getElem hb, hcard2]
        have hbit : ((assign >>> b) &&& 1 == 1) = true := by simpa using (hassign_bit b hb).mpr hP
        exact ⟨(orthEdges[b], b), (hpairs_iff _ _).mpr ⟨hb, rfl⟩, by simp only [hbit, ↓reduceIte]⟩
    have hdisj_iff : ∀ e : Fin 4 × Fin 4, e ∈ disjSet ↔ e ∈ orthEdges ∧ Disjoint (supp (h e.1)) (supp (h e.2)) := fun e => by
      simp only [disjSet, List.mem_filterMap]
      constructor
      · rintro ⟨⟨e', b⟩, hmem, hsome⟩
        obtain ⟨hb, rfl⟩ := (hpairs_iff e' b).mp hmem
        split_ifs at hsome with hbit
        injection hsome with heq; subst heq
        have hbit0 : (assign >>> b) &&& 1 ≠ 1 := by simp only [beq_iff_eq] at hbit; omega
        have hP : P_ov b ≠ true := fun hp => hbit0 ((hassign_bit b hb).mpr hp)
        have hne2 : (supp (h orthEdges[b].1) ∩ supp (h orthEdges[b].2)).card ≠ 2 := by
          intro h2; exact hP (by simp [P_ov, List.getElem?_eq_getElem hb, h2])
        have hdot := ((horth_mem _).mp (List.getElem_mem hb)).2
        rcases orth3_supp_inter_zero_or_two (ht _) (hw3 _) (ht _) hdot with hdj | hov2
        · exact ⟨List.getElem_mem hb, hdj⟩
        · exact absurd hov2 hne2
      · rintro ⟨he, hdj⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp he
        have hcard0 : (supp (h orthEdges[b].1) ∩ supp (h orthEdges[b].2)).card ≠ 2 := by
          rw [Finset.disjoint_iff_inter_eq_empty.mp hdj]; simp
        have hP : P_ov b ≠ true := by simp [P_ov, List.getElem?_eq_getElem hb, hcard0]
        have hbit1 : (assign >>> b) &&& 1 ≠ 1 := fun h1 => hP ((hassign_bit b hb).mp h1)
        have hbit0 : ((assign >>> b) &&& 1 == 0) = true := by
          have : (assign >>> b) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
          simp only [beq_iff_eq]; omega
        exact ⟨(orthEdges[b], b), (hpairs_iff _ _).mpr ⟨hb, rfl⟩, by simp only [hbit0, ↓reduceIte]⟩
    have hdisj_nd : disjSet.Nodup := by
      have hsub : disjSet.Sublist orthEdges := by
        have : disjSet = (pairsIdx.filter fun pb => (assign >>> pb.2) &&& 1 == 0).map Prod.fst := by
          dsimp only [disjSet]; clear * -
          induction pairsIdx with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.filterMap_cons, List.filter_cons]
            split_ifs with h
            · simp only [List.map_cons, ih]
            · exact ih
        rw [this]
        have hfst : pairsIdx.map Prod.fst = orthEdges := by
          dsimp only [pairsIdx]; rw [List.map_fst_zip]; simp
        rw [← hfst]
        exact (List.filter_sublist).map Prod.fst
      exact horth_nd.sublist hsub
    -- 1. Prove `impossible = false` via `orth3_at_least_two_disjoint_pairs`!
    have himpF : (([(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 3, 1), (1, 2, 3, 0)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).any
        fun (a0, b0, c0, _) =>
          let es := [(a0, b0), (a0, c0), (b0, c0)]
          let zs := es.filter fun e => gE e.1 e.2 == 0
          zs.length == 3 && (zs.filter fun e => e ∈ ovSet).length ≥ 2) = false := by
      rw [Bool.eq_false_iff]; intro hany
      obtain ⟨⟨a0, b0, c0, tOut⟩, htmem, hcond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨hz3, hov2⟩ := hcond
      have hlt : a0.1 < b0.1 ∧ a0.1 < c0.1 ∧ b0.1 < c0.1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htmem
        rcases htmem with h' | h' | h' | h' <;> cases h' <;> decide
      have hzs_eq : ([(a0, b0), (a0, c0), (b0, c0)].filter fun e => gE e.1 e.2 == 0) = [(a0, b0), (a0, c0), (b0, c0)] := by
        exact List.filter_eq_self.mpr fun e he => by
          by_contra hnf
          have hlt3 := (List.length_filter_lt_length_iff_exists (p := fun e : Fin 4 × Fin 4 => gE e.1 e.2 == 0)).mpr ⟨e, he, hnf⟩
          simp at hlt3; omega
      have hz_all : dotZ (h a0) (h b0) = 0 ∧ dotZ (h a0) (h c0) = 0 ∧ dotZ (h b0) (h c0) = 0 := by
        have h1 := List.filter_eq_self.mp hzs_eq
        exact ⟨by simpa [hgE_eq] using h1 (a0, b0) (by simp),
               by simpa [hgE_eq] using h1 (a0, c0) (by simp),
               by simpa [hgE_eq] using h1 (b0, c0) (by simp)⟩
      have h2d := orth3_at_least_two_disjoint_pairs hv_pos
        (Finset.mem_filter.mp (hh_O a0)).1 (hw3 a0)
        (Finset.mem_filter.mp (hh_O b0)).1 (hw3 b0)
        (Finset.mem_filter.mp (hh_O c0)).1 (hw3 c0) hz_all.1 hz_all.2.1 hz_all.2.2
      rw [hzs_eq] at hov2
      have hnov : ∀ p q : Fin 4, Disjoint (supp (h p)) (supp (h q)) → (p, q) ∉ ovSet := fun p q hdj hov => by
        have h2 := (hov_iff (p, q)).mp hov |>.2
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdj] at h2; simp at h2
      rcases h2d with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
      · have h1 := hnov _ _ d1; have h2 := hnov _ _ d2
        simp [List.filter_cons, h1, h2] at hov2; split_ifs at hov2 <;> simp at hov2
      · have h1 := hnov _ _ d1; have h2 := hnov _ _ d2
        simp [List.filter_cons, h1, h2] at hov2; split_ifs at hov2 <;> simp at hov2
      · have h1 := hnov _ _ d1; have h2 := hnov _ _ d2
        simp [List.filter_cons, h1, h2] at hov2; split_ifs at hov2 <;> simp at hov2
    have himp_not : ¬ (([(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 3, 1), (1, 2, 3, 0)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).any
        fun (a0, b0, c0, _) =>
          let es := [(a0, b0), (a0, c0), (b0, c0)]
          let zs := es.filter fun e => gE e.1 e.2 == 0
          zs.length == 3 && (zs.filter fun e => e ∈ ovSet).length ≥ 2) = true := by
      intro h; exact Bool.false_ne_true (himpF.symm.trans h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false himp_not)] at hchkA
    -- 2. Prove every `vec ∈ forbidVecs` is NOT in `O` via `orth3_pm1_overlap_nonternary`!
    set forbidVecs : List Vec4 :=
      ([(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 3, 1), (1, 2, 3, 0)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).flatMap
        fun (a0, b0, c0, tOut) =>
          let es := [(a0, b0), (a0, c0), (b0, c0)]
          let zs := es.filter fun e => gE e.1 e.2 == 0
          if zs.length == 2 && zs.all (fun e => e ∈ ovSet) then
            let mskT := (1 <<< a0.1) + (1 <<< b0.1) + (1 <<< c0.1)
            oddVecs.filterMap fun qv =>
              let v := qv.2
              if parMask4 v == mskT &&
                  (vec4ToFn v tOut == 0) &&
                  (vec4ToFn v a0).natAbs == 1 && (vec4ToFn v b0).natAbs == 1 && (vec4ToFn v c0).natAbs == 1
              then some v else none
          else []
    have hfv_notO : ∀ c ∈ forbidVecs, linComb4 h c ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
      intro c hc hcO
      obtain ⟨⟨a0, b0, c0, tOut⟩, htmem, hcmem⟩ := List.mem_flatMap.mp hc
      dsimp only at hcmem
      split_ifs at hcmem with hzs_cond
      swap; · simp at hcmem
      obtain ⟨qv, _, hsome⟩ := List.mem_filterMap.mp hcmem
      split_ifs at hsome with hvc
      injection hsome with hceq; subst hceq
      simp only [Bool.and_eq_true, beq_iff_eq] at hzs_cond hvc
      obtain ⟨⟨⟨⟨_, ht0⟩, ha1⟩, hb1⟩, hc1⟩ := hvc
      obtain ⟨hzlen, hzall⟩ := hzs_cond
      have hdist : a0 ≠ b0 ∧ a0 ≠ c0 ∧ b0 ≠ c0 ∧ tOut ≠ a0 ∧ tOut ≠ b0 ∧ tOut ≠ c0 ∧
          ({a0, b0, c0, tOut} : Finset (Fin 4)) = Finset.univ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htmem
        rcases htmem with h' | h' | h' | h' <;> cases h' <;> decide
      have hpm_triple : ∀ p0 p1 p2 : Fin 4,
          p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 → tOut ≠ p0 → tOut ≠ p1 → tOut ≠ p2 →
          ({p0, p1, p2, tOut} : Finset (Fin 4)) = Finset.univ →
          (vec4ToFn qv.2 p0).natAbs = 1 → (vec4ToFn qv.2 p1).natAbs = 1 → (vec4ToFn qv.2 p2).natAbs = 1 →
          dotZ (h p0) (h p1) = 0 → dotZ (h p0) (h p2) = 0 → (dotZ (h p1) (h p2)).natAbs = 1 →
          (supp (h p0) ∩ supp (h p1)).card = 2 → (supp (h p0) ∩ supp (h p2)).card = 2 → False := by
        intro p0 p1 p2 h01 h02 h12 ht0' ht1' ht2' huniv ha' hb' hc' hd01 hd02 hpm12 hov1 hov2
        have hs0 : vec4ToFn qv.2 p0 = 1 ∨ vec4ToFn qv.2 p0 = -1 := by omega
        have hs1 : vec4ToFn qv.2 p1 = 1 ∨ vec4ToFn qv.2 p1 = -1 := by omega
        have hs2 : vec4ToFn qv.2 p2 = 1 ∨ vec4ToFn qv.2 p2 = -1 := by omega
        have hter_c := (mem_ternaryRels.mp (Finset.mem_filter.mp hcO).1).1
        have hter_s : ∀ t, (h p0 + (vec4ToFn qv.2 p0 * vec4ToFn qv.2 p1) • h p1 +
            (vec4ToFn qv.2 p0 * vec4ToFn qv.2 p2) • h p2) t = -1 ∨
            (h p0 + (vec4ToFn qv.2 p0 * vec4ToFn qv.2 p1) • h p1 +
            (vec4ToFn qv.2 p0 * vec4ToFn qv.2 p2) • h p2) t = 0 ∨
            (h p0 + (vec4ToFn qv.2 p0 * vec4ToFn qv.2 p1) • h p1 +
            (vec4ToFn qv.2 p0 * vec4ToFn qv.2 p2) • h p2) t = 1 := fun t => by
          have hlin : (h p0 + (vec4ToFn qv.2 p0 * vec4ToFn qv.2 p1) • h p1 +
              (vec4ToFn qv.2 p0 * vec4ToFn qv.2 p2) • h p2) t = vec4ToFn qv.2 p0 * linComb4 h qv.2 t := by
            unfold linComb4; rw [← huniv]
            simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_insert (by simp [h01, h02, ht0'.symm] : p0 ∉ ({p1, p2, tOut} : Finset (Fin 4))),
              Finset.sum_insert (by simp [h12, ht1'.symm] : p1 ∉ ({p2, tOut} : Finset (Fin 4))),
              Finset.sum_insert (by simp [ht2'.symm] : p2 ∉ ({tOut} : Finset (Fin 4))),
              Finset.sum_singleton, ht0, zero_mul, add_zero]
            rcases hs0 with h0' | h0' <;> rw [h0'] <;> ring
          rw [hlin]
          rcases hs0 with h0' | h0' <;> rcases hter_c t with h'|h'|h' <;> simp [h0', h']
        exact orth3_pm1_overlap_nonternary (ht p0) (hw3 p0) (ht p1) (hw3 p1) (ht p2) (hw3 p2)
          hd01 hd02 hpm12 hov1 hov2
          (by rcases hs0 with h0'|h0' <;> rcases hs1 with h1'|h1' <;> simp [h0', h1'])
          (by rcases hs0 with h0'|h0' <;> rcases hs2 with h2'|h2' <;> simp [h0', h2']) hter_s
      have hsym : ∀ u w : Fin 4, dotZ (h w) (h u) = dotZ (h u) (h w) := fun u w => by
        unfold dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      -- Any nonzero off-diagonal `dotZ (h p) (h q)` among weight-3 vectors has `.natAbs = 1`!
      have hpm_ne : ∀ p q : Fin 4, p ≠ q → dotZ (h p) (h q) ≠ 0 → (dotZ (h p) (h q)).natAbs = 1 := fun p q hpq hne => by
        have hb := offdiag_dotZ_bound hv_pos hv_inj
          (Finset.mem_filter.mp (hh_O p)).1 (Finset.mem_filter.mp (hh_O p)).2
          (Finset.mem_filter.mp (hh_O q)).1 (Finset.mem_filter.mp (hh_O q)).2 (fun heq => by
          have hcomb : ∑ k : Fin 4, ((if k = p then (1 : ℚ) else 0) + if k = q then 1 else 0) • vecQ (h k) = 0 := by
            funext t
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, add_mul, Finset.sum_add_distrib]
            rw [Finset.sum_eq_single p (fun k _ hn => by simp [hn]) (fun h => absurd (Finset.mem_univ _) h),
                Finset.sum_eq_single q (fun k _ hn => by simp [hn]) (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, one_mul]
            exact_mod_cast (show h p t + h q t = 0 from congrFun heq t)
          have hi0 := Fintype.linearIndependent_iff.mp hh_li _ hcomb p; simp [hpq] at hi0) (fun heq => by
          have hcomb : ∑ k : Fin 4, ((if k = p then (1 : ℚ) else 0) - if k = q then 1 else 0) • vecQ (h k) = 0 := by
            funext t
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single p (fun k _ hn => by simp [hn]) (fun h => absurd (Finset.mem_univ _) h),
                Finset.sum_eq_single q (fun k _ hn => by simp [hn]) (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, one_mul]
            exact_mod_cast (show h p t - h q t = 0 from congrFun heq t)
          have hi0 := Fintype.linearIndependent_iff.mp hh_li _ hcomb p; simp [hpq] at hi0)
        rw [hw3 p, hw3 q] at hb; omega
      have hmem_ov : ∀ e, e ∈ ([(a0, b0), (a0, c0), (b0, c0)].filter fun e => gE e.1 e.2 == 0) →
          (supp (h e.1) ∩ supp (h e.2)).card = 2 := fun e he => by
        have h1 := List.all_eq_true.mp hzall e he
        exact ((hov_iff e).mp (by simpa using h1)).2
      by_cases hab : gE a0 b0 = 0 <;> by_cases hac : gE a0 c0 = 0 <;> by_cases hbc : gE b0 c0 = 0
      all_goals
        simp only [List.filter_cons, List.filter_nil, hab, hac, hbc, beq_self_eq_true, beq_iff_eq,
          ↓reduceIte, List.length_cons, List.length_nil] at hzlen hmem_ov
        try omega
      · -- `hab = 0, hac = 0, hbc ≠ 0`: common vertex `a0`
        exact hpm_triple a0 b0 c0 hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2.1
          hdist.2.2.2.2.2.2 ha1 hb1 hc1 (hgE_eq a0 b0 ▸ hab) (hgE_eq a0 c0 ▸ hac)
          (hpm_ne b0 c0 hdist.2.2.1 (hgE_eq b0 c0 ▸ hbc))
          (hmem_ov (a0, b0) (by simp)) (hmem_ov (a0, c0) (by simp))
      · -- `hab = 0, hac ≠ 0, hbc = 0`: common vertex `b0`
        exact hpm_triple b0 a0 c0 hdist.1.symm hdist.2.2.1 hdist.2.1 hdist.2.2.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.2.1
          (by rw [← hdist.2.2.2.2.2.2]; ext x; simp; tauto)
          hb1 ha1 hc1 (by rw [hsym, ← hgE_eq, hab]) (hgE_eq b0 c0 ▸ hbc)
          (hpm_ne a0 c0 hdist.2.1 (hgE_eq a0 c0 ▸ hac))
          (by rw [Finset.inter_comm]; exact hmem_ov (a0, b0) (by simp)) (hmem_ov (b0, c0) (by simp))
      · -- `hab ≠ 0, hac = 0, hbc = 0`: common vertex `c0`
        exact hpm_triple c0 a0 b0 hdist.2.1.symm hdist.2.2.1.symm hdist.1 hdist.2.2.2.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.1
          (by rw [← hdist.2.2.2.2.2.2]; ext x; simp; tauto)
          hc1 ha1 hb1 (by rw [hsym, ← hgE_eq, hac]) (by rw [hsym, ← hgE_eq, hbc])
          (hpm_ne a0 b0 hdist.1 (hgE_eq a0 b0 ▸ hab))
          (by rw [Finset.inter_comm]; exact hmem_ov (a0, c0) (by simp))
          (by rw [Finset.inter_comm]; exact hmem_ov (b0, c0) (by simp))
    -- 3. Cumulative `K`-count bound `mA`
    set mA : ℕ → ℕ := fun w =>
      let jw := jwFn w
      if jw == 0 then 0
      else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs forbidVecs jw w)
      else mBase w
    have hcap_mA : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mA w := by
      intro w hw1 hw2 hw3; dsimp only [mA]
      by_cases hj0 : jwFn w = 0
      · simp only [hj0, beq_self_eq_true, ↓reduceIte]; rw [hjw_zero w hj0]
      simp only [hj0, beq_iff_eq, ↓reduceIte]
      by_cases hjw_ev : jwFn w ≤ 4 ∧ w ≤ wEvalMax
      · simp only [hjw_ev.1, hjw_ev.2, decide_true, Bool.and_self, ↓reduceIte]
        refine le_min (hcap_base w hw1 hw2 hw3) ?_
        refine card_K_le_two_mul_countMasks4 hh_O hh_li hK_sub hK_uniq hfv_notO (by omega) hjw_ev.1 hjw_ev.2 ?_
        intro x hxK hxw
        obtain ⟨c0, hx_eq, h3, h2, h1⟩ := hspan_jw4 w (by omega) hjw_ev.1 hjw_ev.2 x hxK hxw
        have hxO := hK_sub hxK
        have hc0_ne : c0 ≠ (0, 0, 0, 0) := fun heq => by
          subst heq
          have hx0 : x = 0 := by rw [hx_eq]; ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]
          have ho := (Finset.mem_filter.mp hxO).2; rw [hx0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
        let c := canon4 c0
        have hlp := canon4_isLexPos4 hc0_ne
        have hpm : x = linComb4 h c ∨ x = -linComb4 h c := by
          rcases linComb4_canon4 h c0 with h'|h'
          · left; rw [hx_eq, h']
          · right; rw [hx_eq, h', neg_neg]
        have hlcO : linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
          rcases hpm with h'|h'
          · exact h' ▸ hxO
          · have : linComb4 h c = -x := by rw [h', neg_neg]
            rw [this, Finset.mem_filter]
            refine ⟨mem_ternaryRels.mpr ⟨fun i => by rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1 i with a|a|a <;> simp [a], ?_⟩, ?_⟩
            · have : ∑ i : Fin a, (-x) i * (v i : ℤ) = -(∑ i : Fin a, x i * (v i : ℤ)) := by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
              rw [this, (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).2, neg_zero]
            · simpa [l1Weight, Int.natAbs_neg] using (Finset.mem_filter.mp hxO).2
        have hwt_eq : l1Weight (linComb4 h c) = l1Weight x := by
          rcases hpm with h'|h'
          · rw [h']
          · rw [h']; unfold l1Weight; simp [Int.natAbs_neg]
        have hns_le : intNormSq (linComb4 h c) ≤ wEvalMax := by
          rw [intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hlcO).1).1, hwt_eq]; omega
        obtain ⟨hb0, hb1, hb2, hb3⟩ := cramer_box4 hd ht hg
          (by norm_cast; omega) (by norm_cast; omega) (by norm_cast; omega) (by norm_cast; omega) (by norm_cast; omega) c hns_le
        have hmem := hov_cov c hlp hb0 hb1 hb2 hb3 hlcO (by omega)
        rw [hwt_eq] at hmem
        exact ⟨c, hlp, hpm, hmem,
          fun hlt => by dsimp only [c, canon4]; split_ifs <;> simp [h3 hlt],
          fun hlt => by dsimp only [c, canon4]; split_ifs <;> simp [h2 hlt],
          fun hlt => by dsimp only [c, canon4]; split_ifs <;> simp [h1 hlt]⟩
      · have hfalse : (decide (jwFn w ≤ 4) && decide (w ≤ wEvalMax)) = false := by
          by_cases h1 : jwFn w ≤ 4
          · simp [h1] at hjw_ev ⊢; omega
          · simp [h1]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact hcap_base w hw1 hw2 hw3
    -- 4. `E0_4` and `E0_6` (from `disjSet`) + overlap-propagated `D_0` (`orth4_disj_pair_hit_of_overlap`)!
    have hE4 : e4Vecs.length ≤ (Epos.filter fun e => l1Weight e = 4).card ∧
        ((e4Vecs.map (d0For4 nOdd dNum dDen 4 3 3 3 3 g01 g02 g03 g12 g13 g23)).sum : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
          ∑ e ∈ Epos.filter (fun e => l1Weight e = 4),
            (∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
              2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card) / (2 : ℝ) ^ 4 := by
      have hd0_hit4 : ∀ c : Vec4,
          ∃ hitS : Finset (Finset (Fin a)),
            (∀ S ∈ hitS, S ∈ K.image supp ∧ ¬ Disjoint (supp (linComb4 h c)) S) ∧
            d0For4 nOdd dNum dDen 4 3 3 3 3 g01 g02 g03 g12 g13 g23 c ≤
              ∑ S ∈ hitS, d0Unit nOdd dNum dDen 4 S.card := fun c => by
        obtain ⟨hitS, hok, hle⟩ := d0_safe_basis_le (nOdd := nOdd) (dNum := dNum) (dDen := dDen) (w_e := 4)
          hv_pos hv_inj hh_O hh_li hK_h (safeIdx4 3 3 3 3) (fun i _ => Or.inl (by rw [hw3 i]; omega))
          (fun i => decide (dotRow4 3 3 3 3 g01 g02 g03 g12 g13 g23 i c ≠ 0))
          (fun i _ hhit => by
            simp only [decide_eq_true_eq] at hhit
            rw [← dotZ_basis_linComb4 hd ht hg i c] at hhit
            exact fun hd' => dotZ_ne_zero_imp_not_disjoint hhit hd'.symm)
        refine ⟨hitS, hok, ?_⟩
        unfold d0For4; rw [Fin.sum_univ_four] at hle
        simpa only [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, add_assoc] using hle
      let hit4 : (Fin 4 → ℤ) → Finset (Finset (Fin a)) := fun cf =>
        Classical.choose (hd0_hit4 (cf 0, cf 1, cf 2, cf 3))
      have h4 := eVecs_to_Epos_bound (k := 4) (w_e := 4) hdDen (by omega) ⟨2, rfl⟩ hδ_lo hh_li hEpos_anti hEpos_cover
        (L := e4Vecs.map vec4ToFn) (he4_nd.map vec4ToFn_inj)
        (fun cf hcf => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf; obtain ⟨hlp, hr, hw⟩ := he4_ok c hc; exact ⟨(isLexPos4_iff c).mp hlp, hr, hw⟩)
        hit4
        (fun cf hcf S hS => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf; exact (Classical.choose_spec (hd0_hit4 c)).1 S (by simpa [hit4, vec4ToFn] using hS))
        (fun cf => d0For4 nOdd dNum dDen 4 3 3 3 3 g01 g02 g03 g12 g13 g23 (cf 0, cf 1, cf 2, cf 3))
        (fun cf hcf => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf; simpa [hit4, vec4ToFn] using (Classical.choose_spec (hd0_hit4 c)).2)
      have hmap4 : ((e4Vecs.map vec4ToFn).map fun cf => d0For4 nOdd dNum dDen 4 3 3 3 3 g01 g02 g03 g12 g13 g23 (cf 0, cf 1, cf 2, cf 3)) =
          e4Vecs.map (d0For4 nOdd dNum dDen 4 3 3 3 3 g01 g02 g03 g12 g13 g23) := by
        rw [List.map_map]; exact List.map_congr_left fun ⟨_, _, _, _⟩ _ => rfl
      rw [List.length_map, hmap4] at h4; exact h4
    -- Build the `2 * disjSet.length` distinct `E_6` vectors `pairVec4 i j (±1)` from `disjSet`!
    let e6Pairs : List (Fin 4 × Fin 4 × ℤ) := disjSet.flatMap fun (i, j) => [(i, j, 1), (i, j, -1)]
    let e6Vecs : List (Fin 4 → ℤ) := e6Pairs.map fun (i, j, s) => vec4ToFn (pairVec4 i j s)
    have hpv_eq : ∀ (i j : Fin 4) (s : ℤ), i.1 < j.1 →
        linComb4 h (pairVec4 i j s) = h i + s • h j ∧ isLexPos4 (pairVec4 i j s) = true := fun i j s hij => by
      fin_cases i <;> fin_cases j <;> simp at hij
      all_goals
        refine ⟨by ext t; simp [linComb4, vec4ToFn, pairVec4, Fin.sum_univ_four],
                by unfold isLexPos4 pairVec4; simp⟩
    have he6_nd : e6Vecs.Nodup := by
      have hpairs_nd : e6Pairs.Nodup := by
        have hgen : ∀ l : List (Fin 4 × Fin 4), l.Nodup →
            (l.flatMap fun (i, j) => [(i, j, (1 : ℤ)), (i, j, -1)]).Nodup := fun l => by
          induction l with
          | nil => intro _; simp
          | cons e es ih =>
            intro hnd
            rcases e with ⟨i, j⟩
            rw [List.nodup_cons] at hnd
            rw [List.flatMap_cons]
            simp only [List.cons_append, List.nil_append, List.nodup_cons]
            refine ⟨fun h => ?_, fun h => ?_, ih hnd.2⟩
            · rcases List.mem_cons.mp h with heq | hfm
              · simp at heq
              · obtain ⟨⟨i', j'⟩, he', hm⟩ := List.mem_flatMap.mp hfm
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> exact hnd.1 he'
            · obtain ⟨⟨i', j'⟩, he', hm⟩ := List.mem_flatMap.mp h
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> exact hnd.1 he'
        exact hgen disjSet hdisj_nd
      have hmap_nd : ∀ l : List (Fin 4 × Fin 4 × ℤ), l.Nodup →
          (∀ x ∈ l, x.1.1 < x.2.1.1 ∧ (x.2.2 = 1 ∨ x.2.2 = -1)) →
          (l.map fun (i, j, s) => vec4ToFn (pairVec4 i j s)).Nodup := by
        intro l hnd hok
        refine List.nodup_map_iff_inj_on hnd |>.mpr ?_
        rintro ⟨i1, j1, s1⟩ h1 ⟨i2, j2, s2⟩ h2 heq
        have ⟨hij1, hs1⟩ := hok _ h1; have ⟨hij2, hs2⟩ := hok _ h2
        have hveq : pairVec4 i1 j1 s1 = pairVec4 i2 j2 s2 := vec4ToFn_inj heq
        fin_cases i1 <;> fin_cases j1 <;> simp at hij1 <;>
        fin_cases i2 <;> fin_cases j2 <;> simp at hij2 <;>
        (rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp [pairVec4] at hveq ⊢)
      exact hmap_nd e6Pairs hpairs_nd (fun x hx => by
        obtain ⟨⟨i, j⟩, he, hmem⟩ := List.mem_flatMap.mp hx
        have hlt := ((horth_mem (i, j)).mp ((hdisj_iff (i, j)).mp he).1).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> exact ⟨hlt, by simp⟩)
    have he6_len : e6Vecs.length = 2 * disjSet.length := by
      dsimp only [e6Vecs, e6Pairs]; rw [List.length_map, List.length_flatMap]
      have : ∀ l : List (Fin 4 × Fin 4), (l.map fun (i, j) => ([(i, j, (1 : ℤ)), (i, j, -1)]).length).sum = 2 * l.length := fun l => by
        induction l with
        | nil => simp
        | cons e tl ih =>
          rcases e with ⟨i, j⟩
          rw [List.map_cons, List.sum_cons, List.length_cons, ih]
          change 2 + 2 * tl.length = 2 * (tl.length + 1); omega
      exact this disjSet
    -- Each `(i, j, s)` in `e6Pairs` yields an `E_6` vector hitting every `ki` in the hit filter!
    have hdisj_e6_ok : ∀ i j : Fin 4, ∀ s : ℤ, (i, j) ∈ disjSet → (s = 1 ∨ s = -1) →
        let z := h i + s • h j
        z ∈ ternaryRels v ∧ l1Weight z = 6 ∧
        ∀ ki : Fin 4,
          (ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
            gE j ki != 0 || (ordPair4 j ki ∈ ovSet)) = true →
          ¬ Disjoint (supp z) (supp (h ki)) := by
      intro i j s he hs z
      have hdj : Disjoint (supp (h i)) (supp (h j)) := ((hdisj_iff (i, j)).mp he).2
      have h3_pair : z ∈ ternaryRels v ∧ l1Weight z = 6 := by
        -- Same 10-line disjoint-support sum proof as `disj_orth3_e6_pair`
        have hi_r := (Finset.mem_filter.mp (hh_O i)).1; have hj_r := (Finset.mem_filter.mp (hh_O j)).1
        have hter : ∀ t, z t = -1 ∨ z t = 0 ∨ z t = 1 := fun t => by
          have h1 := (mem_ternaryRels.mp hi_r).1 t; have h2 := (mem_ternaryRels.mp hj_r).1 t
          by_cases hti : h i t = 0
          · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hti, zero_add]
            rcases hs with rfl | rfl <;> rcases h2 with a|a|a <;> simp [a]
          · have htj : h j t = 0 := by
              by_contra hne; exact Finset.disjoint_left.mp hdj
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, htj, mul_zero, add_zero]; exact h1
        have horth : ∑ t : Fin a, z t * (v t : ℤ) = 0 := by
          calc ∑ t : Fin a, z t * (v t : ℤ)
              = (∑ t : Fin a, h i t * (v t : ℤ)) + s * (∑ t : Fin a, h j t * (v t : ℤ)) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun t _ => by simp [z, Pi.add_apply]; ring
            _ = 0 + s * 0 := by rw [(mem_ternaryRels.mp hi_r).2, (mem_ternaryRels.mp hj_r).2]
            _ = 0 := by ring
        have hsupp_eq : supp z = supp (h i) ∪ supp (h j) := by
          ext t; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, z,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          constructor
          · intro hne; by_contra hb; push Not at hb; simp [hb.1, hb.2] at hne
          · rintro (hti | htj)
            · have htj0 : h j t = 0 := by
                by_contra hne; exact Finset.disjoint_left.mp hdj
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simpa [htj0] using hti
            · have hti0 : h i t = 0 := by
                by_contra hne; exact Finset.disjoint_left.mp hdj
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩)
              rcases hs with rfl | rfl <;> simpa [hti0] using htj
        refine ⟨mem_ternaryRels.mpr ⟨hter, horth⟩, ?_⟩
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hter), hsupp_eq, Finset.card_union_of_disjoint hdj,
          supp_card_eq_l1Weight (mem_ternaryBox.mpr (ht i)), supp_card_eq_l1Weight (mem_ternaryBox.mpr (ht j)), hw3 i, hw3 j]
      refine ⟨h3_pair.1, h3_pair.2, fun ki hki => ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hki
      have hne_self : ∀ p : Fin 4, ¬ Disjoint (supp (h p)) (supp (h p)) := fun p hdp => by
        have hc := Finset.disjoint_iff_inter_eq_empty.mp hdp
        rw [Finset.inter_self] at hc
        have := supp_card_eq_l1Weight (mem_ternaryBox.mpr (ht p)); rw [hc, hw3 p] at this; simp at this
      have hhit_or : ¬ Disjoint (supp (h i)) (supp (h ki)) ∨ ¬ Disjoint (supp (h j)) (supp (h ki)) := by
        rcases hki with ((((rfl | rfl) | hgi) | hovi) | hgj) | hovj
        · exact Or.inl (hne_self ki)
        · exact Or.inr (hne_self ki)
        · exact Or.inl (dotZ_ne_zero_imp_not_disjoint (hgE_eq i ki ▸ hgi))
        · left; intro hdp
          have h2 := ((hov_iff (ordPair4 i ki)).mp hovi).2
          unfold ordPair4 at h2; split_ifs at h2
          · rw [Finset.disjoint_iff_inter_eq_empty.mp hdp] at h2; simp at h2
          · rw [Finset.inter_comm, Finset.disjoint_iff_inter_eq_empty.mp hdp] at h2; simp at h2
        · exact Or.inr (dotZ_ne_zero_imp_not_disjoint (hgE_eq j ki ▸ hgj))
        · right; intro hdp
          have h2 := ((hov_iff (ordPair4 j ki)).mp hovj).2
          unfold ordPair4 at h2; split_ifs at h2
          · rw [Finset.disjoint_iff_inter_eq_empty.mp hdp] at h2; simp at h2
          · rw [Finset.inter_comm, Finset.disjoint_iff_inter_eq_empty.mp hdp] at h2; simp at h2
      exact orth4_disj_pair_hit_of_overlap hdj hs hhit_or
    -- Apply `eVecs_to_Epos_bound` to `e6Vecs`!
    let hit6Fn : (Fin 4 → ℤ) → Finset (Finset (Fin a)) := fun cf =>
      (Finset.univ.filter fun ki : Fin 4 => ¬ Disjoint (supp (∑ k : Fin 4, cf k • h k)) (supp (h ki))).image (fun ki => supp (h ki))
    let d0_6_fn : (Fin 4 → ℤ) → ℕ := fun cf =>
      (Finset.univ.filter fun ki : Fin 4 => ¬ Disjoint (supp (∑ k : Fin 4, cf k • h k)) (supp (h ki))).card * d0Unit nOdd dNum dDen 6 3
    have hE6_raw := eVecs_to_Epos_bound (k := 4) (nOdd := nOdd) (w_e := 6) hdDen (by omega) ⟨3, rfl⟩ hδ_lo hh_li hEpos_anti hEpos_cover
      (L := e6Vecs) he6_nd
      (fun cf hcf => by
        obtain ⟨⟨i, j, s⟩, hmem, rfl⟩ := List.mem_map.mp hcf
        obtain ⟨⟨i', j'⟩, he, hpair⟩ := List.mem_flatMap.mp hmem
        have hlt := ((horth_mem (i', j')).mp ((hdisj_iff (i', j')).mp he).1).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with h' | h' <;> cases h'
        · have ⟨hlc, hlp⟩ := hpv_eq i j 1 hlt
          have ⟨hr, hw, _⟩ := hdisj_e6_ok i j 1 he (Or.inl rfl)
          exact ⟨(isLexPos4_iff _).mp hlp,
            by change linComb4 h (pairVec4 i j 1) ∈ _; rw [hlc]; exact hr,
            by change l1Weight (linComb4 h (pairVec4 i j 1)) = 6; rw [hlc]; exact hw⟩
        · have ⟨hlc, hlp⟩ := hpv_eq i j (-1) hlt
          have ⟨hr, hw, _⟩ := hdisj_e6_ok i j (-1) he (Or.inr rfl)
          exact ⟨(isLexPos4_iff _).mp hlp,
            by change linComb4 h (pairVec4 i j (-1)) ∈ _; rw [hlc]; exact hr,
            by change l1Weight (linComb4 h (pairVec4 i j (-1))) = 6; rw [hlc]; exact hw⟩)
      hit6Fn
      (fun cf _ S hS => by
        obtain ⟨ki, hki, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨y, hyK, hys⟩ := hK_h ki
        exact ⟨Finset.mem_image.mpr ⟨y, hyK, hys⟩, (Finset.mem_filter.mp hki).2⟩)
      d0_6_fn
      (fun cf _ => by
        dsimp only [d0_6_fn, hit6Fn]
        rw [Finset.sum_image (fun p _ q _ heq =>
          safe_idx_supp_inj hv_pos hv_inj (fun m => (Finset.mem_filter.mp (hh_O m)).1) hh_li
            (Or.inl (by rw [hw3 p]; omega)) heq)]
        have hcard : ∀ ki : Fin 4, (supp (h ki)).card = 3 := fun ki => by
          rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (ht ki)), hw3 ki]
        simp only [hcard, Finset.sum_const, smul_eq_mul, le_refl])
    -- Show `d0_e6_tot ≤ (e6Vecs.map d0_6_fn).sum`!
    have hd0_6_le :
        (disjSet.map fun (i, j) =>
          2 * ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
            ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
            gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length * d0Unit nOdd dNum dDen 6 3).sum ≤
        (e6Vecs.map d0_6_fn).sum := by
      have hpair_le : ∀ (i j : Fin 4) (s : ℤ), (i, j) ∈ disjSet → (s = 1 ∨ s = -1) →
          ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
            ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
            gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length * d0Unit nOdd dNum dDen 6 3 ≤
          d0_6_fn (vec4ToFn (pairVec4 i j s)) := by
        intro i j s he hs
        have hlt := ((horth_mem (i, j)).mp ((hdisj_iff (i, j)).mp he).1).1
        have ⟨hlc, _⟩ := hpv_eq i j s hlt
        have ⟨_, _, hhit⟩ := hdisj_e6_ok i j s he hs
        refine Nat.mul_le_mul_right _ ?_
        have hnd4 : ([(0 : Fin 4), 1, 2, 3]).Nodup := by decide
        have hsub : (([(0 : Fin 4), 1, 2, 3].filter fun ki =>
            ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
            gE j ki != 0 || (ordPair4 j ki ∈ ovSet))).toFinset ⊆
            Finset.univ.filter (fun ki : Fin 4 => ¬ Disjoint (supp (linComb4 h (pairVec4 i j s))) (supp (h ki))) := by
          intro ki hki
          rw [List.mem_toFinset, List.mem_filter] at hki
          rw [Finset.mem_filter, hlc]; exact ⟨Finset.mem_univ _, hhit ki hki.2⟩
        calc _ = (([(0 : Fin 4), 1, 2, 3].filter _)).toFinset.card := (List.toFinset_card_of_nodup (hnd4.filter _)).symm
          _ ≤ _ := Finset.card_le_card hsub
      dsimp only [e6Vecs, e6Pairs]
      have hsum_le : ∀ l : List (Fin 4 × Fin 4), (∀ e ∈ l, e ∈ disjSet) →
          (l.map fun (i, j) =>
            2 * ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
              ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
              gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length * d0Unit nOdd dNum dDen 6 3).sum ≤
          (((l.flatMap fun (i, j) => [(i, j, (1 : ℤ)), (i, j, -1)]).map fun (i, j, s) =>
            vec4ToFn (pairVec4 i j s)).map d0_6_fn).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons e tl ih =>
          rcases e with ⟨i, j⟩
          rw [List.map_cons, List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
            List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons]
          dsimp only
          have h1 := hpair_le i j 1 (hl _ (List.mem_cons_self ..)) (Or.inl rfl)
          have h2 := hpair_le i j (-1) (hl _ (List.mem_cons_self ..)) (Or.inr rfl)
          have htl := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
          dsimp only at htl ⊢
          have hmul : 2 * ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
                ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
                gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length * d0Unit nOdd dNum dDen 6 3 =
              ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
                ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
                gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length * d0Unit nOdd dNum dDen 6 3 +
              ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
                ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
                gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length * d0Unit nOdd dNum dDen 6 3 := by ring
          omega
      exact hsum_le disjSet (fun _ h => h)
    -- Combine `E0_4 ∪ E0_6` `D_0` bound!
    let E0_4 := Epos.filter fun e => l1Weight e = 4
    let E0_6 := Epos.filter fun e => l1Weight e = 6
    have hdisj46 : Disjoint E0_4 E0_6 := Finset.disjoint_left.mpr fun e h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd0_comb :
        let D0 : (Fin a → ℤ) → ℝ := fun e =>
          ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
            2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
        (((e4Vecs.map (d0For4 nOdd dNum dDen 4 3 3 3 3 g01 g02 g03 g12 g13 g23)).sum +
          (disjSet.map fun (i, j) =>
            2 * ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
              ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
              gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length * d0Unit nOdd dNum dDen 6 3).sum : ℕ) : ℝ) /
            ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
          ∑ e ∈ E0_4 ∪ E0_6, D0 e / (2 : ℝ) ^ l1Weight e := by
      intro D0
      rw [Nat.cast_add, add_div, Finset.sum_union hdisj46]
      have hs4 : ∑ e ∈ E0_4, D0 e / (2 : ℝ) ^ l1Weight e = ∑ e ∈ E0_4, D0 e / (2 : ℝ) ^ 4 :=
        Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
      have hs6 : ∑ e ∈ E0_6, D0 e / (2 : ℝ) ^ l1Weight e = ∑ e ∈ E0_6, D0 e / (2 : ℝ) ^ 6 :=
        Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
      rw [hs4, hs6]
      have h6_cast : (((disjSet.map fun (i, j) =>
            2 * ([(0 : Fin 4), 1, 2, 3].filter fun ki =>
              ki == i || ki == j || gE i ki != 0 || (ordPair4 i ki ∈ ovSet) ||
              gE j ki != 0 || (ordPair4 j ki ∈ ovSet)).length * d0Unit nOdd dNum dDen 6 3).sum : ℕ) : ℝ) /
            ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
          ((e6Vecs.map d0_6_fn).sum : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hd0_6_le) (by positivity)
      linarith [hE4.2, hE6_raw.2, h6_cast]
    -- 5. Sound 3D-subspan `has3_8` aggregate `S_E` bound (`riesz_T3_se_agg_lower`)!
    set has3_8 : Bool := ([(7, (3 : Fin 4)), (11, 2), (13, 1), (14, 0)] : List (ℕ × Fin 4)).any fun (km, tOut) =>
      oddVecs.any fun qv =>
        parMask4 qv.2 == km && qv.1 ≤ 3 && vec4ToFn qv.2 tOut == 0 && !(qv.2 ∈ forbidVecs)
    set se : ℕ × ℕ := if has3_8 then (3, 10) else (1, 4)
    have ha3 : 3 ≤ a := by
      have h3 : (supp (h 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (ht 0)), hw3 0]
      exact le_trans (by omega) (h3 ▸ Finset.card_le_univ (supp (h 0))) |>.trans (by simp)
    have hse_agg : se.1 = 0 ∧ se.2 = 0 ∨
        ((se.1 : ℝ) * δ + (se.2 : ℝ)) / 8 ≤
          ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e := by
      dsimp only [se]
      by_cases h8 : has3_8 = true
      · simp only [h8, ↓reduceIte]; right
        obtain ⟨⟨km, tOut⟩, hkm_mem, hany_qv⟩ := List.any_eq_true.mp h8
        obtain ⟨qv, hqv_mem, hcond⟩ := List.any_eq_true.mp hany_qv
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨hpm_km, hq_le3⟩, htOut0⟩, _⟩ := hcond
        obtain ⟨hlp, hq_eq, _⟩ := hov_ok qv hqv_mem
        have hsq_eq : (intNormSq (linComb4 h qv.2) : ℤ) = (qv.1 : ℤ) := by
          rw [intNormSq_linComb4 hd ht hg qv.2, ← hq_eq]
        have horth_qv : ∑ t : Fin a, linComb4 h qv.2 t * (v t : ℤ) = 0 :=
          linComb_orth_v (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2) (vec4ToFn qv.2)
        have hne_qv : linComb4 h qv.2 ≠ 0 := fun h0 => by
          obtain ⟨i0, _, hi0⟩ := (isLexPos4_iff qv.2).mp hlp
          have hcomb : ∑ i : Fin 4, (vec4ToFn qv.2 i : ℚ) • vecQ (h i) = 0 := by
            funext t; have ht0 := congrFun h0 t
            simp only [linComb4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
            exact_mod_cast ht0
          have hz : vec4ToFn qv.2 i0 = 0 := Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hh_li _ hcomb i0)
          omega
        have hsq_gt2 : 2 < intNormSq (linComb4 h qv.2) := by
          by_contra hle; exact normSq_two_false hv_pos hv_inj horth_qv hne_qv (by omega)
        obtain ⟨hter_z, hwt3_z⟩ := intNormSq_three_imp_ternary (by omega : intNormSq (linComb4 h qv.2) = 3)
        have hz_r : linComb4 h qv.2 ∈ ternaryRels v := mem_ternaryRels.mpr ⟨hter_z, horth_qv⟩
        -- Apply `riesz_T3_se_agg_lower` to the 3D subspan `h3 := fun j : Fin 3 => h (skipFin tOut j)`!
        let h3 : Fin 3 → Fin a → ℤ := fun j => h (skipFin tOut j)
        have hh3_li : LinearIndependent ℚ (fun j : Fin 3 => vecQ (h3 j)) :=
          hh_li.comp (skipFin tOut) (skipFin tOut).injective
        have hT3 := riesz_T3_se_agg_lower ha3 hv_pos hv_inj
          (fun j => (Finset.mem_filter.mp (hh_O (skipFin tOut j))).1) (fun j => hw3 (skipFin tOut j))
          hh3_li (le_trans (by positivity) hδ_lo)
        -- Express `linComb4 h qv.2` in the 3D basis `h3` (since `vec4ToFn qv.2 tOut = 0`)!
        let c3 : Vec3 := (vec4ToFn qv.2 (skipFin tOut 0), vec4ToFn qv.2 (skipFin tOut 1), vec4ToFn qv.2 (skipFin tOut 2))
        have hlc3_eq : linComb3 h3 c3 = linComb4 h qv.2 := by
          ext t
          simp only [linComb3, linComb4, vec3ToFn, h3, c3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          fin_cases tOut <;> simp [skipFin] at htOut0 ⊢ <;> simp [htOut0]
        have hpm3_7 : parMask3 c3 = 7 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkm_mem
          rcases hkm_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals
            simp only [parMask4, parMask3, c3, skipFin, vec4ToFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpm_km htOut0 ⊢
            simp [htOut0] at hpm_km ⊢; omega
        let V3 := Submodule.span ℚ (Set.range fun k : Fin 3 => vecQ (h3 k))
        let O3 := ((ternaryRels v).filter fun x => vecQ x ∈ V3).filter fun x => Odd (l1Weight x)
        have hmem_O3 : ∀ c : Vec3, linComb3 h3 c ∈ ternaryRels v → l1Weight (linComb3 h3 c) = 3 →
            linComb3 h3 c ∈ O3.filter (fun x => l1Weight x = 3) := fun c hr hw => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, ?_⟩, by rw [hw]; exact ⟨1, rfl⟩⟩, hw⟩
          rw [Submodule.mem_span_range_iff_exists_fun]
          exact ⟨fun i => (vec3ToFn c i : ℚ), by funext t; simp [linComb3, vecQ, Finset.sum_apply]⟩
        let cs : Finset Vec3 := {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1), c3, (-c3.1, -c3.2.1, -c3.2.2)}
        have hcs_card : cs.card = 8 := by
          have hpm_ne : ∀ u : Vec3, parMask3 u ≠ 7 → u ≠ c3 ∧ u ≠ (-c3.1, -c3.2.1, -c3.2.2) := fun u hu =>
            ⟨fun heq => hu (heq ▸ hpm3_7), fun heq => hu (by rw [heq]; unfold parMask3; simp [Int.natAbs_neg]; exact hpm3_7)⟩
          have hqne : c3 ≠ (-c3.1, -c3.2.1, -c3.2.2) := fun heq => by
            rcases c3 with ⟨u0, u1, u2⟩; simp only [Prod.mk.injEq] at heq
            have h0 : u0 = 0 ∧ u1 = 0 ∧ u2 = 0 := by omega
            unfold parMask3 at hpm3_7; simp [h0.1, h0.2.1, h0.2.2] at hpm3_7
          have h0 := hpm_ne (1,0,0) (by decide); have h1 := hpm_ne (-1,0,0) (by decide)
          have h2 := hpm_ne (0,1,0) (by decide); have h3' := hpm_ne (0,-1,0) (by decide)
          have h4 := hpm_ne (0,0,1) (by decide); have h5 := hpm_ne (0,0,-1) (by decide)
          simp [cs, Finset.card_insert_of_notMem, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2, h4.1, h4.2, h5.1, h5.2, hqne]
        have hlc_inj : Set.InjOn (linComb3 h3) (cs : Set Vec3) := fun u1 _ u2 _ heq => by
          have hcomb : ∑ i : Fin 3, ((vec3ToFn u1 i : ℚ) - (vec3ToFn u2 i : ℚ)) • vecQ (h3 i) = 0 := by
            funext t; have ht0 := congrFun heq t
            simp only [linComb3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
            have htQ : (∑ i : Fin 3, (vec3ToFn u1 i : ℚ) * (h3 i t : ℚ)) = ∑ i : Fin 3, (vec3ToFn u2 i : ℚ) * (h3 i t : ℚ) := by
              exact_mod_cast ht0
            calc ∑ i : Fin 3, ((vec3ToFn u1 i : ℚ) - (vec3ToFn u2 i : ℚ)) * (h3 i t : ℚ)
                = (∑ i : Fin 3, (vec3ToFn u1 i : ℚ) * (h3 i t : ℚ)) - (∑ i : Fin 3, (vec3ToFn u2 i : ℚ) * (h3 i t : ℚ)) := by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = 0 := sub_eq_zero.mpr htQ
          have hfn : vec3ToFn u1 = vec3ToFn u2 := funext fun i =>
            Int.cast_injective (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hh3_li _ hcomb i))
          have h0 := congrFun hfn 0; have h1 := congrFun hfn 1; have h2 := congrFun hfn 2
          rcases u1 with ⟨_, _, _⟩; rcases u2 with ⟨_, _, _⟩
          simp [vec3ToFn] at h0 h1 h2; exact Prod.ext h0 (Prod.ext h1 h2)
        have hneg_r : ∀ y : Fin a → ℤ, y ∈ ternaryRels v → -y ∈ ternaryRels v ∧ l1Weight (-y) = l1Weight y := fun y hy =>
          ⟨mem_ternaryRels.mpr ⟨fun i => by rcases (mem_ternaryRels.mp hy).1 i with a|a|a <;> simp [a], by
            have : ∑ i : Fin a, (-y) i * (v i : ℤ) = -(∑ i : Fin a, y i * (v i : ℤ)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
            rw [this, (mem_ternaryRels.mp hy).2, neg_zero]⟩, by unfold l1Weight; simp [Int.natAbs_neg]⟩
        have hcs_sub : cs.image (linComb3 h3) ⊆ O3.filter (fun x => l1Weight x = 3) := by
          intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          simp only [cs, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O (skipFin tOut 0))).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hw3 (skipFin tOut 0))
          · have hnr := hneg_r (h3 0) (Finset.mem_filter.mp (hh_O (skipFin tOut 0))).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.2.trans (hw3 (skipFin tOut 0)))
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O (skipFin tOut 1))).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hw3 (skipFin tOut 1))
          · have hnr := hneg_r (h3 1) (Finset.mem_filter.mp (hh_O (skipFin tOut 1))).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.2.trans (hw3 (skipFin tOut 1)))
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O (skipFin tOut 2))).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hw3 (skipFin tOut 2))
          · have hnr := hneg_r (h3 2) (Finset.mem_filter.mp (hh_O (skipFin tOut 2))).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.2.trans (hw3 (skipFin tOut 2)))
          · exact hmem_O3 _ (hlc3_eq ▸ hz_r) (hlc3_eq ▸ hwt3_z)
          · have hnr := hneg_r (linComb3 h3 c3) (hlc3_eq ▸ hz_r)
            exact hmem_O3 (-c3.1, -c3.2.1, -c3.2.2) (by rw [linComb3_neg]; exact hnr.1) (by rw [linComb3_neg, hnr.2, hlc3_eq, hwt3_z])
        have h8_card : 8 ≤ (O3.filter fun x => l1Weight x = 3).card := by
          calc 8 = cs.card := hcs_card.symm
            _ = (cs.image (linComb3 h3)).card := (Finset.card_image_of_injOn hlc_inj).symm
            _ ≤ (O3.filter fun x => l1Weight x = 3).card := Finset.card_le_card hcs_sub
        simpa using hT3.2 h8_card
      · have h8f : has3_8 = false := Bool.eq_false_iff.mpr h8
        simp only [h8f, Bool.false_eq_true, ↓reduceIte]; right
        let h3 : Fin 3 → Fin a → ℤ := fun j => h ⟨j.1, by omega⟩
        have hh3_li : LinearIndependent ℚ (fun j : Fin 3 => vecQ (h3 j)) :=
          hh_li.comp (fun j : Fin 3 => (⟨j.1, by omega⟩ : Fin 4)) (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
        have hT3 := riesz_T3_se_agg_lower ha3 hv_pos hv_inj
          (fun j => (Finset.mem_filter.mp (hh_O ⟨j.1, by omega⟩)).1) (fun j => hw3 ⟨j.1, by omega⟩)
          hh3_li (le_trans (by positivity) hδ_lo)
        simpa using hT3.1
    have hsound := dedup_exact_mk_sound (seAggNum := se.1) (seAggConst := se.2) hnOdd_odd hnOdd_ge3 hdDen hδ_lo hδ_hi
      hv_pos hv_inj hO_le hK_sub hEpos_ge4 hE_sum hdedup hcap_mA
      (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2) hE4.1
      (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2) (he6_len ▸ hE6_raw.1)
      hd0_comb hse_agg hchkA
    linarith

set_option maxHeartbeats 800000 in
/-- Master `ProfileRefuted` bridge for `exactGram4_3333_v5`. -/
theorem gram4_3333_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {s : List ℕ}
    (hs : exactGram4_3333_v5 a T dNum dDen s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  unfold exactGram4_3333_v5 at hs
  dsimp only at hs
  have hprod_eq : s.foldl (· * ·) 1 = s.prod := by
    have : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· * ·) acc = acc * l.prod := fun l => by
      induction l with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp [List.foldl_cons, ih, mul_assoc]
    simpa using this s 1
  by_cases h4T : (decide (4 * T < s.foldl (· * ·) 1) || decide (s.length < 4)) = true
  · simp [h4T] at hs
  simp only [h4T, Bool.false_eq_true, ↓reduceIte] at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h4T; push Not at h4T
  obtain ⟨hp4', hlen4⟩ := h4T
  rw [hprod_eq] at hp4'
  refine ⟨hp4', ?_⟩
  intro r v δ h hδ hδhi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hs_eq hcoefZ hdetT _
  classical
  by_cases htake : (s.take 4 != [3, 3, 3, 3]) = true
  · simp [htake] at hs
  simp only [htake, Bool.false_eq_true, ↓reduceIte] at hs
  have htake_eq : s.take 4 = [3, 3, 3, 3] := by
    have := Bool.eq_false_iff.mpr htake; simpa [bne_iff_ne] using this
  set nOdd := a - 1 + a % 2
  by_cases hnchk : (decide (nOdd < 7) || decide (nOdd > 21)) = true
  · simp [hnchk] at hs
  simp only [hnchk, Bool.false_eq_true, ↓reduceIte] at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hnchk; push Not at hnchk
  set pTail := (s.drop 4).prod
  by_cases hpt0 : pTail = 0
  · simp [hpt0] at hs
  simp only [hpt0, beq_iff_eq, ↓reduceIte] at hs
  set detMin := T / pTail + 1
  subst hs_eq
  have hlenr : 4 ≤ r := by simpa using hlen4
  let h4 : Fin 4 → Fin a → ℤ := fun i => h ⟨i.1, by omega⟩
  have hh4_O : ∀ i : Fin 4, h4 i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := fun i => hh_O _
  have hh4_li : LinearIndependent ℚ (fun i => vecQ (h4 i)) :=
    hh_li.comp (fun i : Fin 4 => (⟨i.1, by omega⟩ : Fin r))
      (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
  have hh4_wt : l1Weight (h4 0) = 3 ∧ l1Weight (h4 1) = 3 ∧ l1Weight (h4 2) = 3 ∧ l1Weight (h4 3) = 3 := by
    have hgi : ∀ i : Fin 4, l1Weight (h4 i) = ([3, 3, 3, 3] : List ℕ)[i.1]'(by simp) := fun i => by
      have h1 : ((List.ofFn fun k : Fin r => l1Weight (h k)).take 4)[i.1]'(by simp; omega) = l1Weight (h4 i) := by
        simp [h4]
      rw [← h1]; simp only [htake_eq]
    exact ⟨hgi 0, hgi 1, hgi 2, hgi 3⟩
  have hdet_ge : (detMin : ℤ) ≤ (gramMatZ h4).det :=
    prefix_det_ge_of_div hlenr hh_O hdetT
  by_cases hdet_big : detMin > 81
  · have hhad := gramMat_det_le_prod_normSq (fun i : Fin 4 => vecR (h4 i))
    rw [gramMat_det_eq_int_cast h4, Fin.prod_univ_four] at hhad
    have hn : ∀ i : Fin 4, normSq (vecR (h4 i)) = (l1Weight (h4 i) : ℝ) := fun i => by
      rw [normSq_vecR_eq_intNormSq,
        intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh4_O i)).1).1]
    simp only [hn, hh4_wt.1, hh4_wt.2.1, hh4_wt.2.2.1, hh4_wt.2.2.2] at hhad
    have hhadZ : (gramMatZ h4).det ≤ 81 := by
      have : ((gramMatZ h4).det : ℝ) ≤ (81 : ℝ) := by norm_num at hhad ⊢; linarith
      exact_mod_cast this
    omega
  simp only [hdet_big, ↓reduceIte] at hs
  set jwFn : ℕ → ℕ := fun w => ((List.ofFn fun k : Fin r => l1Weight (h k)).filter (· ≤ w)).length
  set wEvalMax : ℕ :=
    if jwFn 9 == 4 && 9 ≤ nOdd then 9
    else if jwFn 7 == 4 && 7 ≤ nOdd then 7
    else if jwFn 5 == 4 && 5 ≤ nOdd then 5
    else if jwFn 3 == 4 then 3
    else 0
  have hwf : (if wEvalMax = 0 then false else
      allNatRange 0 2 fun g01 =>
        allNatRange 0 2 fun g02 =>
          allIntRange (if g01 = 0 then 0 else -1) (if g01 = 0 then 2 else 3) fun g12 =>
            if detSym3 3 3 3 g01 g02 g12 ≤ 0 || detSym3 3 3 3 g01 g02 g12 * 3 < detMin then true
            else
              allNatRange g02 (2 - g02) fun g03 =>
                allIntRange (-1) 3 fun g13 =>
                  if detSym3 3 3 3 g01 g03 g13 ≤ 0 || detSym3 3 3 3 g01 g03 g13 * 3 < detMin then true
                  else
                    allIntRange (-1) 3 fun g23 =>
                      checkMat4_3333 nOdd dNum dDen detMin wEvalMax jwFn
                        (cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)))
                        (g01 : ℤ) (g02 : ℤ) (g03 : ℤ) g12 g13 g23) = true := by
    simpa only [jwFn, wEvalMax, beq_iff_eq] using hs
  by_cases hw0 : wEvalMax = 0
  · simp [hw0] at hwf
  simp only [hw0, ↓reduceIte] at hwf
  -- Normalize `h4` via `exists_norm_fin4`!
  obtain ⟨sg, σ, hsg, hσ_wt, _, hg01, hg02, hg03, hg12_0, hg23_ord⟩ := exists_norm_fin4 h4
  let h' : Fin 4 → Fin a → ℤ := signPermBasis h4 sg σ
  obtain ⟨hh'_O, hh'_wt, hh'_li, hh'_det, _, _⟩ := signPermBasis_props hh4_O hh4_li sg hsg σ hσ_wt
  have hh'_wt4 : l1Weight (h' 0) = 3 ∧ l1Weight (h' 1) = 3 ∧ l1Weight (h' 2) = 3 ∧ l1Weight (h' 3) = 3 :=
    ⟨(hh'_wt 0).trans hh4_wt.1, (hh'_wt 1).trans hh4_wt.2.1, (hh'_wt 2).trans hh4_wt.2.2.1, (hh'_wt 3).trans hh4_wt.2.2.2⟩
  set g01 := dotZ (h' 0) (h' 1); set g02 := dotZ (h' 0) (h' 2); set g03 := dotZ (h' 0) (h' 3)
  set g12 := dotZ (h' 1) (h' 2); set g13 := dotZ (h' 1) (h' 3); set g23 := dotZ (h' 2) (h' 3)
  have hbnd : ∀ i j : Fin 4, i ≠ j → (dotZ (h' i) (h' j)).natAbs ≤ 1 := fun i j hij => by
    have hb := offdiag_dotZ_bound hv_pos hv_inj
      (Finset.mem_filter.mp (hh'_O i)).1 (Finset.mem_filter.mp (hh'_O i)).2
      (Finset.mem_filter.mp (hh'_O j)).1 (Finset.mem_filter.mp (hh'_O j)).2 (fun heq => by
      have hcomb : ∑ k : Fin 4, ((if k = i then (1 : ℚ) else 0) + if k = j then 1 else 0) • vecQ (h' k) = 0 := by
        funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single j (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]
        exact_mod_cast (show h' i t + h' j t = 0 from congrFun heq t)
      have hi0 := Fintype.linearIndependent_iff.mp hh'_li _ hcomb i; simp [hij] at hi0) (fun heq => by
      have hcomb : ∑ k : Fin 4, ((if k = i then (1 : ℚ) else 0) - if k = j then 1 else 0) • vecQ (h' k) = 0 := by
        funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single j (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]
        exact_mod_cast (show h' i t - h' j t = 0 from congrFun heq t)
      have hi0 := Fintype.linearIndependent_iff.mp hh'_li _ hcomb i; simp [hij] at hi0)
    have hwi : l1Weight (h' i) = 3 := by fin_cases i <;> simp [hh'_wt4.1, hh'_wt4.2.1, hh'_wt4.2.2.1, hh'_wt4.2.2.2]
    have hwj : l1Weight (h' j) = 3 := by fin_cases j <;> simp [hh'_wt4.1, hh'_wt4.2.1, hh'_wt4.2.2.1, hh'_wt4.2.2.2]
    change (dotZ (h' i) (h' j)).natAbs ≤ min (min (l1Weight (h' i)) (l1Weight (h' j))) ((l1Weight (h' i) + l1Weight (h' j)) / 2 - 2) at hb
    rw [hwi, hwj] at hb; omega
  have hb01 := hbnd 0 1 (by decide); have hb02 := hbnd 0 2 (by decide); have hb03 := hbnd 0 3 (by decide)
  have hb12 := hbnd 1 2 (by decide); have hb13 := hbnd 1 3 (by decide); have hb23 := hbnd 2 3 (by decide)
  have hord023 : g02 ≤ g03 := hg23_ord (by rw [hh4_wt.2.2.1, hh4_wt.2.2.2])
  obtain ⟨_, _, hc22, hc33, _⟩ := cofactors4_props hh'_O hh'_wt4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (hh'_det ▸ hdet_ge) (Nat.succ_pos _)
  norm_cast at hc22 hc33
  change 0 < detSym3 3 3 3 g01 g03 g13 ∧ (detMin : ℤ) ≤ detSym3 3 3 3 g01 g03 g13 * 3 at hc22
  change 0 < detSym3 3 3 3 g01 g02 g12 ∧ (detMin : ℤ) ≤ detSym3 3 3 3 g01 g02 g12 * 3 at hc33
  have hg01_eq : (g01.toNat : ℤ) = g01 := Int.toNat_of_nonneg hg01
  have hg02_eq : (g02.toNat : ℤ) = g02 := Int.toNat_of_nonneg hg02
  have hg03_eq : (g03.toNat : ℤ) = g03 := Int.toNat_of_nonneg hg03
  have h1 := allNatRange_spec hwf g01.toNat (Nat.zero_le _) (by omega)
  have h2 := allNatRange_spec h1 g02.toNat (Nat.zero_le _) (by omega)
  have h3 := allIntRange_spec h2 g12
    (by by_cases h0 : g01.toNat = 0
        · simp only [h0, ↓reduceIte]; exact hg12_0 (by omega)
        · simp only [h0, ↓reduceIte]; omega)
    (by by_cases h0 : g01.toNat = 0 <;> simp only [h0, ↓reduceIte] <;> omega)
  rw [hg01_eq, hg02_eq] at h3
  have hf33 : (decide (detSym3 3 3 3 g01 g02 g12 ≤ 0) || decide (detSym3 3 3 3 g01 g02 g12 * 3 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf33, Bool.false_eq_true, ↓reduceIte] at h3
  have h4' := allNatRange_spec h3 g03.toNat (by omega) (by omega)
  have h5 := allIntRange_spec h4' g13 (by omega) (by omega)
  rw [hg03_eq] at h5
  have hf22 : (decide (detSym3 3 3 3 g01 g03 g13 ≤ 0) || decide (detSym3 3 3 3 g01 g03 g13 * 3 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf22, Bool.false_eq_true, ↓reduceIte] at h5
  have h6_chk := allIntRange_spec h5 g23 (by omega) (by omega)
  -- Universal support dedup + `checkMat4_3333_sound`
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, Epos, hK_sub, hK_uniqV, hO_supp, _, hEpos_anti, hEpos_cover, hEpos_ge4, hE_sum, hdedup⟩ :=
    universal_support_dedup_exact_mk hv_pos hv_inj hδ0
  have hK_h' : ∀ i : Fin 4, ∃ y ∈ K, supp y = supp (h' i) := fun i => by
    obtain ⟨y, hyK, hys⟩ := Finset.mem_image.mp (hO_supp (h' i) (hh'_O i)); exact ⟨y, hyK, hys⟩
  have ⟨hnOdd_odd, hnOdd_ge3, hO_le⟩ := nOdd_props (v := v) (by omega : 3 ≤ a)
  have hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y := fun x hx y hy hsp => by
    apply hK_uniqV x hx y hy; funext t
    have hxt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx)).1).1 t
    have hyt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hy)).1).1 t
    have ht : x t ≠ 0 ↔ y t ≠ 0 := by have := Finset.ext_iff.mp hsp t; simpa [supp] using this
    unfold suppVec; rcases hxt with a|a|a <;> rcases hyt with b|b|b <;> simp_all
  have hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤
      cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)) w := fun w _ _ _ =>
    card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniqV w
  have hjw_zero : ∀ w, jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0 := fun w hj0 => by
    have hcu := card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniqV w
    have h0 : cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)) w = 0 := by
      unfold cumKBound; change (if jwFn w == 0 then 0 else _) = 0; simp [hj0]
    omega
  -- Since `l1Weight (h4 0..3) = 3`, ANY `w ≥ 3` has `jwFn w ≥ 4`! So `jwFn w ≤ 4` means `jwFn w = 4`!
  have hspan_jw4 : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 4 → w ≤ wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec4, x = linComb4 h' c ∧
          (jwFn w < 4 → c.2.2.2 = 0) ∧ (jwFn w < 3 → c.2.2.1 = 0) ∧ (jwFn w < 2 → c.2.1 = 0) := by
    intro w hj1 hj4 _ x hxK hxw
    have hw3' : 3 ≤ w := by
      have hxO := hK_sub hxK
      have h3x : 3 ≤ l1Weight x := by
        by_contra hlt
        have hsq := intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        have hne : x ≠ 0 := fun h0 => by have ho := (Finset.mem_filter.mp hxO).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
        exact normSq_two_false hv_pos hv_inj (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).2 hne (by omega)
      omega
    have hjw_ge4 : 4 ≤ jwFn w := by
      dsimp only [jwFn]
      have hlen_f : ((List.ofFn fun j : Fin r => l1Weight (h j)).filter (· ≤ w)).length =
          (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w).card := by
        rw [← List.countP_eq_length_filter, List.countP_ofFn, Finset.card_filter]; simp [decide_eq_true_eq]
      rw [hlen_f]
      have hsub : (Finset.univ.filter fun j : Fin r => j.1 < 4) ⊆
          Finset.univ.filter (fun j : Fin r => l1Weight (h j) ≤ w) := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlt4 : j.1 < 4 := hj.2
        have hjw : l1Weight (h j) = l1Weight (h4 ⟨j.1, hlt4⟩) := rfl
        rw [hjw]
        have : l1Weight (h4 ⟨j.1, hlt4⟩) = 3 := by
          have := hh4_wt; generalize (⟨j.1, hlt4⟩ : Fin 4) = idx; fin_cases idx <;> simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
        omega
      calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
        _ = (Finset.univ.filter fun j : Fin r => j.1 < 4).card :=
            Finset.card_bij (fun (i : Fin 4) _ => (⟨i.1, by omega⟩ : Fin r))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun k hk => ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        _ ≤ _ := Finset.card_le_card hsub
    obtain ⟨cr, hcr, hcr0⟩ := hcoefZ x (hK_sub hxK)
    have hk_gt : ∀ k : Fin r, 4 ≤ k.1 → w < l1Weight (h k) := fun k hk => by
      by_contra hle; push Not at hle
      have hcnt : k.1 + 1 ≤ jwFn w := by
        dsimp only [jwFn]
        have hsub : (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1) ⊆
            (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w) := fun j hj => by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, le_trans (hh_mono j k (Fin.mk_le_mk.mpr hj.2)) hle⟩
        have hlen_f : ((List.ofFn fun j : Fin r => l1Weight (h j)).filter (· ≤ w)).length =
            (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w).card := by
          rw [← List.countP_eq_length_filter, List.countP_ofFn, Finset.card_filter]; simp [decide_eq_true_eq]
        rw [hlen_f]
        calc k.1 + 1 = (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1).card := by
              rw [show (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1) = Finset.Iic k from Finset.ext fun j => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def], Fin.card_Iic]
          _ ≤ _ := Finset.card_le_card hsub
      omega
    have hcr_zero : ∀ k : Fin r, 4 ≤ k.1 → cr k = 0 := fun k hk => hcr0 k (by have := hk_gt k hk; omega)
    let c : Vec4 := (sg 0 * cr ⟨(σ 0).1, by omega⟩, sg 1 * cr ⟨(σ 1).1, by omega⟩,
                     sg 2 * cr ⟨(σ 2).1, by omega⟩, sg 3 * cr ⟨(σ 3).1, by omega⟩)
    refine ⟨c, ?_, fun hlt => by omega, fun hlt => by omega, fun hlt => by omega⟩
    rw [hcr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < 4)]
    have htail0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < 4), cr k • h k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hcr_zero k (by have := (Finset.mem_filter.mp hk).2; omega), zero_smul]
    rw [htail0, add_zero]
    have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < 4), cr k • h k =
        ∑ i : Fin 4, cr ⟨(σ i).1, by omega⟩ • h4 (σ i) := by
      have hbij1 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < 4), cr k • h k =
          ∑ i : Fin 4, cr ⟨i.1, by omega⟩ • h4 i :=
        Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 4))
          (fun _ _ => Finset.mem_univ _) (fun x _ y _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ => rfl)
      rw [hbij1]
      exact (Equiv.sum_comp σ (fun i : Fin 4 => cr ⟨i.1, by omega⟩ • h4 i)).symm
    rw [hbij]
    ext t; simp only [linComb4, vec4ToFn, h', signPermBasis, Fin.sum_univ_four,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : ∀ i : Fin 4, sg i * sg i = 1 := fun i => by rcases hsg i with h'|h' <;> simp [h']
    have s0 := hsq 0; have s1 := hsq 1; have s2 := hsq 2; have s3 := hsq 3
    linear_combination -(cr ⟨(σ 0).1, by omega⟩ * h4 (σ 0) t * s0) - cr ⟨(σ 1).1, by omega⟩ * h4 (σ 1) t * s1 -
      cr ⟨(σ 2).1, by omega⟩ * h4 (σ 2) t * s2 - cr ⟨(σ 3).1, by omega⟩ * h4 (σ 3) t * s3
  exact checkMat4_3333_sound hnOdd_odd hnOdd_ge3 hdDen hδ hδhi hv_pos hv_inj hriesz hO_le
    hh'_O hh'_li hh'_wt4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (hh'_det ▸ hdet_ge) (Nat.succ_pos _)
    hK_sub hK_uniq hK_h' hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup
    hcap_base hjw_zero hspan_jw4 h6_chk

end ExactGram4333

end LonelyRunner.RelationCapsSpecConeV5
