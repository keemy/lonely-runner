import LonelyRunner.Sieve.SpecConeV5R6K19
import LonelyRunner.Sieve.SpecConeV5R6K20
import LonelyRunner.Sieve.SpecConeV5R6K21

/-!
# `SpecConeV6` `r = 6` Caps (`n = 18, 19, 20`; `k = 19, 20, 21`)

Additive drop-in strengthening of `scCapConeV5K19_18Full`, `scCapConeV5K20_19Full`,
and `scCapConeV5K21_20Full` on `r = 6`:
- **`k = 19` (`n = 18`)**: `a = 12..18` tightened to `22200, 22500, 22500, 22600, 24400, 27600, 31300`
  (down from `22560, 24800, 28224, 32058, 37577, 48318, 58412`).
- **`k = 20` (`n = 19`)**: `a = 13..19` tightened to `20100, 20100, 20100, 20100, 22500, 22500, 25150`
  (down from `23737, 23737, 24000, 24000, 26000, 28500, 28500`).
- **`k = 21` (`n = 20`)**: `a = 13..20` tightened to `19200, 19200, 19200, 19200, 20800, 20800, 21500, 23105`
  (down from `19768, 21000, 21000, 21000, 23500, 23500, 25312, 25312`), pushing `(20, 6, 19) <= 21500`.

## Structural Upgrades (`SpecConeV6`)
1. **`exactGram5V6Core` (`jw5 ≤ 5` + `orth3` `m6 = 4`):** extends `SpecConeV5`'s `5×5` Schur-complement
   Gram checker to `jw5 = 5` (`[5,5,5,5,5]`, `[3,5,5,5,5]`) and to `d0=d1=d2=3, g01=g02=g12=0`
   (`[3,3,3,7,7]`) via `orth3_at_least_two_disjoint_pairs`, reusing `checkBox5General_sound` and
   `dedup_exact_mk_sound` with a 100% pure-kernel soundness proof.
2. **Targeted `G5Anchor` + `G5AnchorV6` tables & `branchA` cert pools** across `n = 18, 19, 20`.

## Trust / Axiom Boundary
- `exactGram5V6Core_sound`, `g5V6Dom_refuted`, `g5V6Any_refuted`, and all `HasCapSound`
  analytic reductions are 100% pure-kernel (`[propext, Classical.choice, Quot.sound]`).
- Individual `G5Anchor`/`G5AnchorV6` evaluations and profile sweeps use `native_decide`
  (matching `SpecConeV5R6K19..21`).
- `0` `sorry`, `0` warnings.
-/

namespace LonelyRunner.RelationCapsSpecConeV6

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge
open LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.RelationCapsSpecConeV5 LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## §1. Pure-Kernel `exactGram5V6Core` (`jw5 ≤ 5` + `orth3` `m6 = 4`) -/

section ExactGram5V6

/-- Odd-mask-only 5D box scanner (used on the `d0=d1=d2=3, g01=g02=g12=0` `orth3` branch). -/
def scanOddMasks5Go (d0 d1 d2 d3 d4 jw3 jw5 : ℕ)
    (g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 : ℤ) :
    List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | [], mk3, mk5, mk7 => some (mk3, mk5, mk7)
  | (x0, x1, x2, x3, x4) :: rest, mk3, mk5, mk7 =>
    let q := quad5Z (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ)
      g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 x0 x1 x2 x3 x4
    if q ≤ 2 then none
    else if q > 7 || (x0.natAbs + x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs) % 2 == 0 then
      scanOddMasks5Go d0 d1 d2 d3 d4 jw3 jw5 g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 rest mk3 mk5 mk7
    else if q == 3 && ((x4 != 0 && d4 > 3) || (x4 == 0 && x3 != 0 && d3 > 3) ||
        (x4 == 0 && x3 == 0 && x2 != 0 && d2 > 3) ||
        (x4 == 0 && x3 == 0 && x2 == 0 && x1 != 0 && d1 > 3) || d0 > 3) then
      none
    else
      let bit := 1 <<< ((x0.natAbs % 2) + 2 * (x1.natAbs % 2) + 4 * (x2.natAbs % 2) +
                        8 * (x3.natAbs % 2) + 16 * (x4.natAbs % 2))
      let in3 := (jw3 ≥ 5 || x4 == 0) && (jw3 ≥ 4 || x3 == 0) && (jw3 ≥ 3 || x2 == 0) && (jw3 ≥ 2 || x1 == 0) && (jw3 ≥ 1 || x0 == 0)
      let in5 := (jw5 ≥ 5 || x4 == 0) && (jw5 ≥ 4 || x3 == 0) && (jw5 ≥ 3 || x2 == 0) && (jw5 ≥ 2 || x1 == 0) && (jw5 ≥ 1 || x0 == 0)
      let mk3' := if q ≤ 3 && in3 then mk3 ||| bit else mk3
      let mk5' := if q ≤ 5 && in5 then mk5 ||| bit else mk5
      let mk7' := mk7 ||| bit
      scanOddMasks5Go d0 d1 d2 d3 d4 jw3 jw5 g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 rest mk3' mk5' mk7'

def checkBox5Orth3 (dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21 : ℕ)
    (g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 : ℤ) (b0 b1 b2 b3b b4 : ℕ) : Bool :=
  let pts := lexPosBox5 b0 b1 b2 b3b b4
  match scanOddMasks5Go d0 d1 d2 d3 d4 jw3 jw5 g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 pts 0 0 0 with
  | none => true
  | some (mk3, mk5, mk7) =>
    let m3 := min b3 (2 * popcount32 mk3)
    let m5 := min b5 (2 * popcount32 mk5)
    let m7 := min b7 (2 * popcount32 mk7)
    let abA := abTail21 + m3 * (3 * dNum + 7 * dDen) * 2 ^ 16 +
               m5 * (3 * dNum + 13 * dDen) * 2 ^ 14 +
               m7 * (3 * dNum + 19 * dDen) * 2 ^ 12
    let mkA := mkTail21 + m3 * 3 * 2 ^ 16 + m5 * 3 * 2 ^ 14 + m7 * 3 * 2 ^ 12
    dedupExactMkOk abA mkA 21 dNum dDen 0 4 0 0 0

private lemma bit_or_preserved_v6 (m bit k : ℕ) :
    ((m >>> k) &&& 1 = 1 → ((m ||| bit) >>> k) &&& 1 = 1) := by
  intro h
  have h1 : ((m ||| bit) >>> k) &&& 1 = ((m >>> k) &&& 1) ||| ((bit >>> k) &&& 1) := by
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rw [h1, h]
  have h2 : (bit >>> k) &&& 1 = 0 ∨ (bit >>> k) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]; omega
  rcases h2 with h2 | h2 <;> simp [h2]

private lemma bit_set_self_v6 (m k : ℕ) : (((m ||| (1 <<< k)) >>> k) &&& 1) = 1 := by
  have h1 : ((m ||| (1 <<< k)) >>> k) &&& 1 = ((m >>> k) &&& 1) ||| (((1 <<< k) >>> k) &&& 1) := by
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rw [h1]
  have h2 : (1 <<< k) >>> k = 1 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul, Nat.div_self (by positivity)]
  rw [h2]
  have h3 : (m >>> k) &&& 1 = 0 ∨ (m >>> k) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]; omega
  rcases h3 with h3 | h3 <;> simp [h3]

private lemma parMask_fin5_eq_v6 (c : Fin 5 → ℤ) :
    parMask c = (c 0).natAbs % 2 + 2 * ((c 1).natAbs % 2) + 4 * ((c 2).natAbs % 2) +
                8 * ((c 3).natAbs % 2) + 16 * ((c 4).natAbs % 2) := by
  unfold parMask
  have hmod : ∀ (k : ℕ) (z : ℤ), (if z.natAbs % 2 = 1 then k else 0) = k * (z.natAbs % 2) := fun k z => by
    have hlt : z.natAbs % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : z.natAbs % 2 = 1
    · simp [h1]
    · have h0 : z.natAbs % 2 = 0 := by omega
      simp [h0]
  rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl, hmod]
  omega

/-- Two disjoint weight-3 orthogonal ternary relations `h i, h j` produce two weight-6 even ternary relations `h i ± h j`. -/
private lemma disj_w3_pm_even6 {a : ℕ} {v : Fin a → ℕ}
    {x y : Fin a → ℤ}
    (hx : x ∈ ternaryRels v) (hxw : l1Weight x = 3)
    (hy : y ∈ ternaryRels v) (hyw : l1Weight y = 3)
    (hdisj : Disjoint (supp x) (supp y)) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (x + s • y) ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) ∧
    l1Weight (x + s • y) = 6 := by
  have hxt := (mem_ternaryRels.mp hx).1
  have hyt := (mem_ternaryRels.mp hy).1
  have hxo := (mem_ternaryRels.mp hx).2
  have hyo := (mem_ternaryRels.mp hy).2
  have htern : ∀ t : Fin a, (x + s • y) t = -1 ∨ (x + s • y) t = 0 ∨ (x + s • y) t = 1 := by
    intro t
    by_cases hxt0 : x t = 0
    · rcases hs with rfl | rfl <;> rcases hyt t with h | h | h <;> simp [hxt0, h]
    · have hyt0 : y t = 0 := by
        by_contra hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt0⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rcases hxt t with h | h | h <;> simp [h, hyt0]
  have horth : ∑ t : Fin a, (x + s • y) t * (v t : ℤ) = 0 := by
    have h1 : ∀ t : Fin a, (x + s • y) t * (v t : ℤ) = x t * (v t : ℤ) + s * (y t * (v t : ℤ)) := fun t => by
      simp [Pi.add_apply]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hxo, hyo]; ring
  have hsupp_eq : supp (x + s • y) = supp x ∪ supp y := by
    ext t
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply, Pi.smul_apply]
    constructor
    · intro hne
      by_cases hx0 : x t = 0
      · right; intro hy0; exact hne (by simp [hx0, hy0])
      · left; exact hx0
    · rintro (hx0 | hy0)
      · have hy0' : y t = 0 := by
          by_contra hne
          exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [hy0', hx0]
      · have hx0' : x t = 0 := by
          by_contra hne
          exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩)
        rcases hs with rfl | rfl <;> simp [hx0', hy0]
  have hwt : l1Weight (x + s • y) = 6 := by
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr htern), hsupp_eq, Finset.card_union_of_disjoint hdisj,
      supp_card_eq_l1Weight (mem_ternaryBox.mpr hxt), supp_card_eq_l1Weight (mem_ternaryBox.mpr hyt), hxw, hyw]
  have hne0 : x + s • y ≠ 0 := fun h0 => by rw [h0, l1Weight_zero] at hwt; omega
  exact ⟨Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨htern, horth⟩, hne0, ⟨3, by omega⟩⟩, hwt⟩

/-- Three pairwise orthogonal weight-3 linearly independent ternary relations yield at least 4 weight-6 vectors in `Epos`. -/
private lemma orth3_epos_card_ge4 {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i)
    {h : Fin 5 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 5, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hw0 : l1Weight (h 0) = 3) (hw1 : l1Weight (h 1) = 3) (hw2 : l1Weight (h 2) = 3)
    (hdot01 : dotZ (h 0) (h 1) = 0) (hdot02 : dotZ (h 0) (h 2) = 0) (hdot12 : dotZ (h 1) (h 2) = 0)
    {Epos : Finset (Fin a → ℤ)}
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), e ∈ Epos ∨ -e ∈ Epos) :
    ∃ E0_6 ⊆ Epos, (∀ e ∈ E0_6, l1Weight e = 6) ∧ 4 ≤ E0_6.card := by
  classical
  have hr : ∀ i : Fin 5, h i ∈ ternaryRels v := fun i => (Finset.mem_filter.mp (hh_O i)).1
  have hpick : ∀ (i j : Fin 5) (s : ℤ), i < j → l1Weight (h i) = 3 → l1Weight (h j) = 3 →
      Disjoint (supp (h i)) (supp (h j)) → (s = 1 ∨ s = -1) →
      ∃ e ∈ Epos, l1Weight e = 6 ∧ (e = h i + s • h j ∨ e = -(h i + s • h j)) := by
    intro i j s _ hwi hwj hd hs
    obtain ⟨hmem, hwt⟩ := disj_w3_pm_even6 (hr i) hwi (hr j) hwj hd s hs
    rcases hEpos_cover _ hmem with h1 | h2
    · exact ⟨_, h1, hwt, Or.inl rfl⟩
    · exact ⟨_, h2, by rw [l1Weight_neg, hwt], Or.inr rfl⟩
  have hne_pair : ∀ (i1 j1 i2 j2 : Fin 5) (s1 s2 : ℤ) (e1 e2 : Fin a → ℤ),
      i1 < j1 → i2 < j2 → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      (e1 = h i1 + s1 • h j1 ∨ e1 = -(h i1 + s1 • h j1)) →
      (e2 = h i2 + s2 • h j2 ∨ e2 = -(h i2 + s2 • h j2)) →
      ¬ (i1 = i2 ∧ j1 = j2 ∧ s1 = s2) → e1 ≠ e2 := by
    intro i1 j1 i2 j2 s1 s2 e1 e2 hij1 hij2 hs1 hs2 he1 he2 hdiff heq
    have hlin : ∀ (a1 a2 : ℤ), (a1 = 1 ∨ a1 = -1) → (a2 = 1 ∨ a2 = -1) →
        a1 • (h i1 + s1 • h j1) = a2 • (h i2 + s2 • h j2) → False := by
      intro a1 a2 ha1 ha2 hcomb
      let c : Fin 5 → ℚ := fun k =>
        (if k = i1 then (a1 : ℚ) else 0) + (if k = j1 then (a1 * s1 : ℚ) else 0) -
        (if k = i2 then (a2 : ℚ) else 0) - (if k = j2 then (a2 * s2 : ℚ) else 0)
      have hsum0 : ∑ k : Fin 5, c k • vecQ (h k) = 0 := by
        ext t
        have ht := congrFun hcomb t
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at ht
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ, c]
        have : ∑ k : Fin 5, ((if k = i1 then (a1 : ℚ) else 0) + (if k = j1 then (a1 * s1 : ℚ) else 0) -
            (if k = i2 then (a2 : ℚ) else 0) - (if k = j2 then (a2 * s2 : ℚ) else 0)) * (h k t : ℚ) =
            (a1 : ℚ) * (h i1 t : ℚ) + (a1 * s1 : ℚ) * (h j1 t : ℚ) -
            (a2 : ℚ) * (h i2 t : ℚ) - (a2 * s2 : ℚ) * (h j2 t : ℚ) := by
          simp [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [this]
        have htQ : (a1 : ℚ) * ((h i1 t : ℚ) + (s1 : ℚ) * (h j1 t : ℚ)) =
            (a2 : ℚ) * ((h i2 t : ℚ) + (s2 : ℚ) * (h j2 t : ℚ)) := by exact_mod_cast ht
        linarith
      have hc0 := Fintype.linearIndependent_iff.mp hh_li c hsum0
      have hi1_ne_j1 : i1 ≠ j1 := ne_of_lt hij1
      have hi2_ne_j2 : i2 ≠ j2 := ne_of_lt hij2
      have hci1 := hc0 i1; have hcj1 := hc0 j1; have hci2 := hc0 i2; have hcj2 := hc0 j2
      dsimp only [c] at hci1 hcj1 hci2 hcj2
      by_cases h1 : i1 = i2
      · subst h1
        by_cases h2 : j1 = j2
        · subst h2
          simp only [↓reduceIte, hi1_ne_j1, hi1_ne_j1.symm] at hci1 hcj1
          rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
            rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
            first | exact hdiff ⟨rfl, rfl, rfl⟩ | (exfalso; push_cast at hci1; linarith) | (exfalso; push_cast at hcj1; linarith)
        · have hj1_ne_i1 : j1 ≠ i1 := hi1_ne_j1.symm
          simp only [↓reduceIte, hj1_ne_i1, h2] at hcj1
          rcases ha1 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> norm_num at hcj1
      · by_cases h1j2 : i1 = j2
        · subst h1j2
          have hi2_ne_j1 : i2 ≠ j1 := fun h => by rw [← h] at hij1; exact absurd (lt_trans hij2 hij1) (lt_irrefl _)
          simp only [↓reduceIte, hi2_ne_j1, Ne.symm h1] at hci2
          rcases ha2 with rfl | rfl <;> norm_num at hci2
        · simp only [↓reduceIte, hi1_ne_j1, h1, h1j2] at hci1
          rcases ha1 with rfl | rfl <;> norm_num at hci1
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
    · exact hlin 1 1 (Or.inl rfl) (Or.inl rfl) (by ext t; have := congrFun heq t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith)
    · exact hlin 1 (-1) (Or.inl rfl) (Or.inr rfl) (by ext t; have := congrFun heq t; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith)
    · exact hlin (-1) 1 (Or.inr rfl) (Or.inl rfl) (by ext t; have := congrFun heq t; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith)
    · exact hlin (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by ext t; have := congrFun heq t; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith)
  have hmk : ∀ (i1 j1 i2 j2 : Fin 5), i1 < j1 → i2 < j2 → (i1, j1) ≠ (i2, j2) →
      l1Weight (h i1) = 3 → l1Weight (h j1) = 3 → l1Weight (h i2) = 3 → l1Weight (h j2) = 3 →
      Disjoint (supp (h i1)) (supp (h j1)) → Disjoint (supp (h i2)) (supp (h j2)) →
      ∃ E0_6 ⊆ Epos, (∀ e ∈ E0_6, l1Weight e = 6) ∧ 4 ≤ E0_6.card := by
    intro i1 j1 i2 j2 hij1 hij2 hne_ij hwi1 hwj1 hwi2 hwj2 hd1 hd2
    obtain ⟨e1, he1m, he1w, he1e⟩ := hpick i1 j1 1 hij1 hwi1 hwj1 hd1 (Or.inl rfl)
    obtain ⟨e2, he2m, he2w, he2e⟩ := hpick i1 j1 (-1) hij1 hwi1 hwj1 hd1 (Or.inr rfl)
    obtain ⟨e3, he3m, he3w, he3e⟩ := hpick i2 j2 1 hij2 hwi2 hwj2 hd2 (Or.inl rfl)
    obtain ⟨e4, he4m, he4w, he4e⟩ := hpick i2 j2 (-1) hij2 hwi2 hwj2 hd2 (Or.inr rfl)
    have h12 : e1 ≠ e2 := hne_pair i1 j1 i1 j1 1 (-1) e1 e2 hij1 hij1 (Or.inl rfl) (Or.inr rfl) he1e he2e (by omega)
    have h13 : e1 ≠ e3 := hne_pair i1 j1 i2 j2 1 1 e1 e3 hij1 hij2 (Or.inl rfl) (Or.inl rfl) he1e he3e (fun h => hne_ij (Prod.ext h.1 h.2.1))
    have h14 : e1 ≠ e4 := hne_pair i1 j1 i2 j2 1 (-1) e1 e4 hij1 hij2 (Or.inl rfl) (Or.inr rfl) he1e he4e (fun h => hne_ij (Prod.ext h.1 h.2.1))
    have h23 : e2 ≠ e3 := hne_pair i1 j1 i2 j2 (-1) 1 e2 e3 hij1 hij2 (Or.inr rfl) (Or.inl rfl) he2e he3e (fun h => hne_ij (Prod.ext h.1 h.2.1))
    have h24 : e2 ≠ e4 := hne_pair i1 j1 i2 j2 (-1) (-1) e2 e4 hij1 hij2 (Or.inr rfl) (Or.inr rfl) he2e he4e (fun h => hne_ij (Prod.ext h.1 h.2.1))
    have h34 : e3 ≠ e4 := hne_pair i2 j2 i2 j2 1 (-1) e3 e4 hij2 hij2 (Or.inl rfl) (Or.inr rfl) he3e he4e (by omega)
    refine ⟨{e1, e2, e3, e4}, ?_, ?_, ?_⟩
    · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  have h2d := orth3_at_least_two_disjoint_pairs hv_pos (hr 0) hw0 (hr 1) hw1 (hr 2) hw2 hdot01 hdot02 hdot12
  rcases h2d with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · exact hmk 0 1 0 2 (by decide) (by decide) (by decide) hw0 hw1 hw0 hw2 hd1 hd2
  · exact hmk 0 1 1 2 (by decide) (by decide) (by decide) hw0 hw1 hw1 hw2 hd1 hd2
  · exact hmk 0 2 1 2 (by decide) (by decide) (by decide) hw0 hw2 hw1 hw2 hd1 hd2

set_option maxHeartbeats 800000 in
lemma checkBox5Orth3_sound {a nOdd dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21 : ℕ}
    {b0 b1 b2 b3b b4 : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge7 : 7 ≤ nOdd) (hnOdd_le21 : nOdd ≤ 21) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hO_le_nOdd : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {h : Fin 5 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 5, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hh_wt : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3 ∧ l1Weight (h 4) = d4)
    (_hd_mono : d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d3 ≤ d4)
    (hd012 : d0 = 3 ∧ d1 = 3 ∧ d2 = 3)
    (hdot01 : dotZ (h 0) (h 1) = 0) (hdot02 : dotZ (h 0) (h 2) = 0) (hdot12 : dotZ (h 1) (h 2) = 0)
    (hjw3_le : jw3 ≤ 5)
    (hjw3_iff : ∀ i : Fin 5, i.1 < jw3 ↔ l1Weight (h i) ≤ 3)
    (hspan_le3 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 3 →
      vecQ x ∈ Submodule.span ℚ (Set.range fun i : Fin jw3 => vecQ (h ⟨i.1, Nat.lt_of_lt_of_le i.2 hjw3_le⟩)))
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), e ∈ Epos ∨ -e ∈ Epos)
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
    (hK_box : ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
      x = ∑ i : Fin 5, c i • h i ∧
      (c 0).natAbs ≤ b0 ∧ (c 1).natAbs ≤ b1 ∧ (c 2).natAbs ≤ b2 ∧ (c 3).natAbs ≤ b3b ∧ (c 4).natAbs ≤ b4 ∧
      (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
      (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0))
    {mFn : ℕ → ℕ}
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w)
    (hb3 : (K.filter fun x => l1Weight x ≤ 3).card ≤ b3)
    (hb5 : (K.filter fun x => l1Weight x ≤ 5).card ≤ b5)
    (hb7 : (K.filter fun x => l1Weight x ≤ 7).card ≤ b7)
    (habTail : abTail21Of nOdd dNum dDen mFn ≤ abTail21)
    (hmkTail : mkTail21Of nOdd mFn ≤ mkTail21)
    (hchk : checkBox5Orth3 dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21
      (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2))
      (dotZ (h 0) (h 3)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))
      (dotZ (h 0) (h 4)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))
      b0 b1 b2 b3b b4 = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ := by
  classical
  have hh_r : ∀ i : Fin 5, h i ∈ ternaryRels v := fun i => (Finset.mem_filter.mp (hh_O i)).1
  have hh_orth : ∀ i : Fin 5, ∑ t : Fin a, h i t * (v t : ℤ) = 0 :=
    fun i => (mem_ternaryRels.mp (hh_r i)).2
  have hh_diag : ∀ i : Fin 5, dotZ (h i) (h i) = (l1Weight (h i) : ℤ) := fun i => by
    rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (hh_r i)).1]
  have hd_eq : dotZ (h 0) (h 0) = (d0 : ℤ) ∧ dotZ (h 1) (h 1) = (d1 : ℤ) ∧ dotZ (h 2) (h 2) = (d2 : ℤ) ∧
      dotZ (h 3) (h 3) = (d3 : ℤ) ∧ dotZ (h 4) (h 4) = (d4 : ℤ) :=
    ⟨by rw [hh_diag 0, hh_wt.1], by rw [hh_diag 1, hh_wt.2.1], by rw [hh_diag 2, hh_wt.2.2.1],
     by rw [hh_diag 3, hh_wt.2.2.2.1], by rw [hh_diag 4, hh_wt.2.2.2.2]⟩
  let cVec : (ℤ × ℤ × ℤ × ℤ × ℤ) → Fin 5 → ℤ := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  let xOf : (ℤ × ℤ × ℤ × ℤ × ℤ) → Fin a → ℤ := fun p => ∑ i : Fin 5, cVec p i • h i
  have hq_eq : ∀ p : ℤ × ℤ × ℤ × ℤ × ℤ,
      quad5Z (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ)
        (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2))
        (dotZ (h 0) (h 3)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))
        (dotZ (h 0) (h 4)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = (intNormSq (xOf p) : ℤ) := fun p => by
    have hq := quad5Z_eq_intNormSq h (cVec p)
    simp only [hd_eq.1, hd_eq.2.1, hd_eq.2.2.1, hd_eq.2.2.2.1, hd_eq.2.2.2.2, cVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
    exact hq.symm
  have hgo : ∀ (L : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (mk3 mk5 mk7 : ℕ),
      (∀ p ∈ L, cVec p ≠ 0) →
      match scanOddMasks5Go d0 d1 d2 d3 d4 jw3 jw5
          (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2))
          (dotZ (h 0) (h 3)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))
          (dotZ (h 0) (h 4)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))
          L mk3 mk5 mk7 with
      | none => False
      | some (mk3', mk5', mk7') =>
        (∀ k, ((mk3 >>> k) &&& 1 = 1 → (mk3' >>> k) &&& 1 = 1) ∧
              ((mk5 >>> k) &&& 1 = 1 → (mk5' >>> k) &&& 1 = 1) ∧
              ((mk7 >>> k) &&& 1 = 1 → (mk7' >>> k) &&& 1 = 1)) ∧
        (∀ p ∈ L, (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) % 2 = 1 →
          intNormSq (xOf p) ≤ 7 →
          ((mk7' >>> parMask (cVec p)) &&& 1 = 1) ∧
          (intNormSq (xOf p) ≤ 5 → (∀ i : Fin 5, jw5 ≤ i.1 → cVec p i = 0) →
            (mk5' >>> parMask (cVec p)) &&& 1 = 1) ∧
          (intNormSq (xOf p) ≤ 3 → (∀ i : Fin 5, jw3 ≤ i.1 → cVec p i = 0) →
            (mk3' >>> parMask (cVec p)) &&& 1 = 1)) := by
    intro L; induction L with
    | nil =>
      intro mk3 mk5 mk7 _
      simp only [scanOddMasks5Go]
      exact ⟨fun _ => ⟨id, id, id⟩, fun _ hp => by cases hp⟩
    | cons p rest ih =>
      intro mk3 mk5 mk7 hnz
      rcases p with ⟨x0, x1, x2, x3, x4⟩
      have hne0 : xOf (x0, x1, x2, x3, x4) ≠ 0 := by
        intro hz
        have hsumQ : ∑ i : Fin 5, (cVec (x0, x1, x2, x3, x4) i : ℚ) • vecQ (h i) = 0 := by
          ext t; have ht := congrFun hz t
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ] at ht ⊢
          exact_mod_cast ht
        have hzero := Fintype.linearIndependent_iff.mp hh_li (fun i => (cVec (x0, x1, x2, x3, x4) i : ℚ)) hsumQ
        exact hnz _ (List.mem_cons_self ..) (funext fun i => by exact_mod_cast hzero i)
      have hq_p := hq_eq (x0, x1, x2, x3, x4)
      have hq_gt2 : 3 ≤ intNormSq (xOf (x0, x1, x2, x3, x4)) := by
        by_contra hlt
        dsimp only [xOf] at hlt
        exact normSq_two_false hv_pos hv_inj (linComb_orth_v hh_orth (cVec (x0, x1, x2, x3, x4))) hne0 (by omega)
      unfold scanOddMasks5Go; dsimp only
      rw [hq_p]
      have hnot_le2 : ¬ ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 2) := by omega
      simp only [hnot_le2, ↓reduceIte]
      by_cases hskip : (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) > 7) ||
          (x0.natAbs + x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs) % 2 == 0) = true
      · simp only [hskip, ↓reduceIte]
        have ih' := ih mk3 mk5 mk7 (fun q hq => hnz q (List.mem_cons_of_mem _ hq))
        cases hres : scanOddMasks5Go d0 d1 d2 d3 d4 jw3 jw5
            (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2))
            (dotZ (h 0) (h 3)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))
            (dotZ (h 0) (h 4)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))
            rest mk3 mk5 mk7 with
        | none => rw [hres] at ih'; exact ih'
        | some res =>
          rw [hres] at ih'; rcases res with ⟨mk3', mk5', mk7'⟩
          refine ⟨ih'.1, fun q hq hodd hle7 => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hqr
          · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hskip
            dsimp only at hodd hle7
            rcases hskip with hgt7 | heven <;> omega
          · exact ih'.2 q hqr hodd hle7
      · have hskip_f : (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) > 7) ||
            (x0.natAbs + x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs) % 2 == 0) = false :=
          Bool.eq_false_iff.mpr hskip
        simp only [hskip_f, Bool.false_eq_true, ↓reduceIte]
        have hnot_bad3 : (((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) == 3) &&
            ((x4 != 0 && decide (d4 > 3)) || (x4 == 0 && x3 != 0 && decide (d3 > 3)) ||
             (x4 == 0 && x3 == 0 && x2 != 0 && decide (d2 > 3)) ||
             (x4 == 0 && x3 == 0 && x2 == 0 && x1 != 0 && decide (d1 > 3)) || decide (d0 > 3))) = false := by
          rw [Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ht
          have hq3N : intNormSq (xOf (x0, x1, x2, x3, x4)) = 3 := by omega
          have hge_of_gt : ∀ idx : Fin 5, 3 < l1Weight (h idx) → jw3 ≤ idx.1 := fun idx hgt => by
            by_contra hlt; exact absurd ((hjw3_iff idx).mp (by omega)) (by omega)
          have hzero_i : ∀ idx : Fin 5, 3 < l1Weight (h idx) → cVec (x0, x1, x2, x3, x4) idx = 0 := fun idx hgt => by
            by_contra hne
            exact q3_zero_above_jw3 hh_li hh_orth hjw3_le hspan_le3 (c := cVec (x0, x1, x2, x3, x4))
              (idx := idx) hne (hge_of_gt idx hgt) hq3N
          rcases ht.2 with (((⟨hx4, hd4⟩ | ⟨⟨_, hx3⟩, hd3⟩) | ⟨⟨⟨_, _⟩, hx2⟩, hd2⟩) | ⟨⟨⟨⟨_, _⟩, _⟩, hx1⟩, hd1⟩) | hd0'
          · exact absurd (hzero_i 4 (by rw [hh_wt.2.2.2.2]; omega)) hx4
          · exact absurd (hzero_i 3 (by rw [hh_wt.2.2.2.1]; omega)) hx3
          · exact absurd (hzero_i 2 (by rw [hh_wt.2.2.1]; omega)) hx2
          · exact absurd (hzero_i 1 (by rw [hh_wt.2.1]; omega)) hx1
          · have h0 := hzero_i 0 (by rw [hh_wt.1]; omega)
            have h1 := hzero_i 1 (by rw [hh_wt.2.1]; omega)
            have h2 := hzero_i 2 (by rw [hh_wt.2.2.1]; omega)
            have h3 := hzero_i 3 (by rw [hh_wt.2.2.2.1]; omega)
            have h4 := hzero_i 4 (by rw [hh_wt.2.2.2.2]; omega)
            exact hnz _ (List.mem_cons_self ..) (funext fun i => by fin_cases i <;> assumption)
        simp only [hnot_bad3, Bool.false_eq_true, ↓reduceIte]
        set bit := 1 <<< ((x0.natAbs % 2) + 2 * (x1.natAbs % 2) + 4 * (x2.natAbs % 2) +
                          8 * (x3.natAbs % 2) + 16 * (x4.natAbs % 2))
        set in3 := (decide (jw3 ≥ 5) || x4 == 0) && (decide (jw3 ≥ 4) || x3 == 0) && (decide (jw3 ≥ 3) || x2 == 0) && (decide (jw3 ≥ 2) || x1 == 0) && (decide (jw3 ≥ 1) || x0 == 0)
        set in5 := (decide (jw5 ≥ 5) || x4 == 0) && (decide (jw5 ≥ 4) || x3 == 0) && (decide (jw5 ≥ 3) || x2 == 0) && (decide (jw5 ≥ 2) || x1 == 0) && (decide (jw5 ≥ 1) || x0 == 0)
        set mk3n := if (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 3) && in3) = true then mk3 ||| bit else mk3
        set mk5n := if (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 5) && in5) = true then mk5 ||| bit else mk5
        set mk7n := mk7 ||| bit
        have ih' := ih mk3n mk5n mk7n (fun q hq => hnz q (List.mem_cons_of_mem _ hq))
        cases hres : scanOddMasks5Go d0 d1 d2 d3 d4 jw3 jw5
            (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2))
            (dotZ (h 0) (h 3)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))
            (dotZ (h 0) (h 4)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))
            rest mk3n mk5n mk7n with
        | none => rw [hres] at ih'; exact ih'
        | some res =>
          rw [hres] at ih'; rcases res with ⟨mk3', mk5', mk7'⟩
          have hpres : ∀ k, ((mk3 >>> k) &&& 1 = 1 → (mk3' >>> k) &&& 1 = 1) ∧
              ((mk5 >>> k) &&& 1 = 1 → (mk5' >>> k) &&& 1 = 1) ∧
              ((mk7 >>> k) &&& 1 = 1 → (mk7' >>> k) &&& 1 = 1) := fun k =>
            ⟨fun h => (ih'.1 k).1 (by dsimp only [mk3n]; split_ifs; exact bit_or_preserved_v6 _ _ _ h; exact h),
             fun h => (ih'.1 k).2.1 (by dsimp only [mk5n]; split_ifs; exact bit_or_preserved_v6 _ _ _ h; exact h),
             fun h => (ih'.1 k).2.2 (bit_or_preserved_v6 _ _ _ h)⟩
          refine ⟨hpres, fun q hq hodd hle7 => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hqr
          · have hpm : parMask (cVec (x0, x1, x2, x3, x4)) =
                (x0.natAbs % 2) + 2 * (x1.natAbs % 2) + 4 * (x2.natAbs % 2) +
                8 * (x3.natAbs % 2) + 16 * (x4.natAbs % 2) := parMask_fin5_eq_v6 _
            refine ⟨(ih'.1 _).2.2 (by rw [hpm]; exact bit_set_self_v6 mk7 _),
              fun hle5 hzero5 => (ih'.1 _).2.1 (by
                have hin5 : in5 = true := by
                  simp only [in5, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
                  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
                  · by_cases h : jw5 ≥ 5; exact Or.inl h; exact Or.inr (hzero5 4 (by omega))
                  · by_cases h : jw5 ≥ 4; exact Or.inl h; exact Or.inr (hzero5 3 (by omega))
                  · by_cases h : jw5 ≥ 3; exact Or.inl h; exact Or.inr (hzero5 2 (by omega))
                  · by_cases h : jw5 ≥ 2; exact Or.inl h; exact Or.inr (hzero5 1 (by omega))
                  · by_cases h : jw5 ≥ 1; exact Or.inl h; exact Or.inr (hzero5 0 (by omega))
                have hcond : (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 5) && in5) = true := by
                  simp [hin5]; omega
                dsimp only [mk5n]; rw [hcond]; simp only [↓reduceIte, hpm]; exact bit_set_self_v6 mk5 _),
              fun hle3 hzero3 => (ih'.1 _).1 (by
                have hin3 : in3 = true := by
                  simp only [in3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
                  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
                  · by_cases h : jw3 ≥ 5; exact Or.inl h; exact Or.inr (hzero3 4 (by omega))
                  · by_cases h : jw3 ≥ 4; exact Or.inl h; exact Or.inr (hzero3 3 (by omega))
                  · by_cases h : jw3 ≥ 3; exact Or.inl h; exact Or.inr (hzero3 2 (by omega))
                  · by_cases h : jw3 ≥ 2; exact Or.inl h; exact Or.inr (hzero3 1 (by omega))
                  · by_cases h : jw3 ≥ 1; exact Or.inl h; exact Or.inr (hzero3 0 (by omega))
                have hcond : (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 3) && in3) = true := by
                  simp [hin3]; omega
                dsimp only [mk3n]; rw [hcond]; simp only [↓reduceIte, hpm]; exact bit_set_self_v6 mk3 _)⟩
          · exact ih'.2 q hqr hodd hle7
  have hpts_nz : ∀ p ∈ lexPosBox5 b0 b1 b2 b3b b4, cVec p ≠ 0 := fun p hp h0 => by
    have hlp := (mem_lexPosBox5_iff.mp hp).2.2.2.2.2
    obtain ⟨i, _, hi⟩ := hlp
    have hci : cVec p i = 0 := congrFun h0 i
    have heq : (![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] : Fin 5 → ℤ) i = cVec p i := by
      fin_cases i <;> rfl
    rw [heq, hci] at hi; exact lt_irrefl 0 hi
  have hgo_res := hgo (lexPosBox5 b0 b1 b2 b3b b4) 0 0 0 hpts_nz
  unfold checkBox5Orth3 at hchk; dsimp only at hchk
  cases hgo_eq : scanOddMasks5Go d0 d1 d2 d3 d4 jw3 jw5
      (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2))
      (dotZ (h 0) (h 3)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))
      (dotZ (h 0) (h 4)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))
      (lexPosBox5 b0 b1 b2 b3b b4) 0 0 0 with
  | none => rw [hgo_eq] at hgo_res; exact False.elim hgo_res
  | some res =>
    rw [hgo_eq] at hgo_res hchk
    rcases res with ⟨mk3, mk5, mk7⟩
    obtain ⟨_, hmasks⟩ := hgo_res
    have hmask_card : ∀ (w mk : ℕ),
        (∀ p ∈ lexPosBox5 b0 b1 b2 b3b b4,
          (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) % 2 = 1 →
          intNormSq (xOf p) ≤ w →
          (w ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → cVec p i = 0) →
          (w ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → cVec p i = 0) →
          (mk >>> parMask (cVec p)) &&& 1 = 1) →
        w ≤ 7 → (K.filter fun x => l1Weight x ≤ w).card ≤ 2 * popcount32 mk := fun w mk hmk hw7 => by
      let S : Finset ℕ := (Finset.univ.filter fun m : Fin 32 => (mk >>> m.1) &&& 1 = 1).image Fin.val
      have hS_sub : ∀ m ∈ S, m < 32 ∧ (mk >>> m) &&& 1 = 1 := fun m hm => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨k.2, (Finset.mem_filter.mp hk).2⟩
      have hS_le : S.card ≤ popcount32 mk := popcount32_ge_card (fun m hm => (hS_sub m hm).1) (fun m hm => (hS_sub m hm).2)
      have hcard := card_K_le_two_mul_masks hh_li (S := K.filter fun x => l1Weight x ≤ w)
        (fun x hx y hy hxy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
        (Mset := S) (fun x hx => by
          have hxK := (Finset.mem_filter.mp hx).1
          have hxw := (Finset.mem_filter.mp hx).2
          obtain ⟨c, hcx, hb0c, hb1c, hb2c, hb3c, hb4c, hcz3, hcz5⟩ := hK_box x hxK (le_trans hxw hw7)
          have hne_c : c ≠ 0 := fun hc0 => by
            have hx0 : x = 0 := by rw [hcx, hc0]; simp
            have hodd := (Finset.mem_filter.mp (hK_sub hxK)).2
            rw [hx0, l1Weight_zero] at hodd; exact Nat.not_odd_zero hodd
          have hpm_lt : parMask c < 32 := by
            rw [parMask_fin5_eq_v6]
            have := Nat.mod_lt (c 0).natAbs (by omega : 0 < 2)
            have := Nat.mod_lt (c 1).natAbs (by omega : 0 < 2)
            have := Nat.mod_lt (c 2).natAbs (by omega : 0 < 2)
            have := Nat.mod_lt (c 3).natAbs (by omega : 0 < 2)
            have := Nat.mod_lt (c 4).natAbs (by omega : 0 < 2)
            omega
          have hpick_p : ∃ p ∈ lexPosBox5 b0 b1 b2 b3b b4,
              parMask (cVec p) = parMask c ∧ intNormSq (xOf p) = l1Weight x ∧
              (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) % 2 = 1 ∧
              (w ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → cVec p i = 0) ∧
              (w ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → cVec p i = 0) := by
            have hmk_from : ∀ c' : Fin 5 → ℤ, isLexPos c' →
                (c' = c ∨ c' = -c) →
                ∃ p ∈ lexPosBox5 b0 b1 b2 b3b b4,
                  parMask (cVec p) = parMask c ∧ intNormSq (xOf p) = l1Weight x ∧
                  (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) % 2 = 1 ∧
                  (w ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → cVec p i = 0) ∧
                  (w ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → cVec p i = 0) := fun c' hlp hce => by
              let p : ℤ × ℤ × ℤ × ℤ × ℤ := (c' 0, c' 1, c' 2, c' 3, c' 4)
              have hcvec : cVec p = c' := funext fun i => by fin_cases i <;> rfl
              have habs : ∀ i : Fin 5, (c' i).natAbs = (c i).natAbs := fun i => by
                rcases hce with rfl | rfl; rfl; simp
              have hp_mem : p ∈ lexPosBox5 b0 b1 b2 b3b b4 := mem_lexPosBox5_iff.mpr
                ⟨by rw [habs 0]; exact hb0c, by rw [habs 1]; exact hb1c, by rw [habs 2]; exact hb2c,
                 by rw [habs 3]; exact hb3c, by rw [habs 4]; exact hb4c,
                 by have : (![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] : Fin 5 → ℤ) = c' :=
                      funext fun i => by fin_cases i <;> rfl
                    rw [this]; exact hlp⟩
              have hpm_eq : parMask (cVec p) = parMask c := by
                rw [hcvec]; rcases hce with rfl | rfl; rfl; exact parMask_neg c
              have hxp_eq : xOf p = x ∨ xOf p = -x := by
                show ∑ i : Fin 5, cVec p i • h i = x ∨ ∑ i : Fin 5, cVec p i • h i = -x
                rw [hcvec]; rcases hce with rfl | rfl
                · exact Or.inl hcx.symm
                · right; rw [hcx, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
              have htern := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1
              have hq_wt : intNormSq (xOf p) = l1Weight x := by
                rcases hxp_eq with h1 | h2
                · rw [h1, intNormSq_eq_l1Weight_of_ternary htern]
                · rw [h2]
                  have hneg : intNormSq (-x) = intNormSq x := by unfold intNormSq; simp
                  rw [hneg, intNormSq_eq_l1Weight_of_ternary htern]
              have hodd_sum : (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) % 2 = 1 := by
                have hEq : (∑ i : Fin 5, c' i • h i) = xOf p := by rw [← hcvec]
                have hx_ter : ∀ t : Fin a, (∑ i : Fin 5, c' i • h i) t = -1 ∨
                    (∑ i : Fin 5, c' i • h i) t = 0 ∨ (∑ i : Fin 5, c' i • h i) t = 1 := fun t => by
                  rw [hEq]; rcases hxp_eq with h1 | h2
                  · rw [h1]; exact htern t
                  · rw [h2]; rcases htern t with ht | ht | ht <;> simp [ht]
                have hxo : Odd (l1Weight (∑ i : Fin 5, c' i • h i)) := by
                  rw [hEq]
                  rcases hxp_eq with h1 | h2
                  · rw [h1]; exact (Finset.mem_filter.mp (hK_sub hxK)).2
                  · rw [h2, l1Weight_neg]; exact (Finset.mem_filter.mp (hK_sub hxK)).2
                have ho := linComb_odd_coords
                  (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1)
                  (fun i => (Finset.mem_filter.mp (hh_O i)).2) hx_ter hxo
                rw [Fin.sum_univ_five] at ho; exact ho
              refine ⟨p, hp_mem, hpm_eq, hq_wt, hodd_sum, fun hw3 i hi => ?_, fun hw5 i hi => ?_⟩
              · rw [hcvec]; have h0 := hcz3 (le_trans hxw hw3) i hi; rcases hce with rfl | rfl <;> simp [h0]
              · rw [hcvec]; have h0 := hcz5 (le_trans hxw hw5) i hi; rcases hce with rfl | rfl <;> simp [h0]
            rcases isLexPos_or_neg hne_c with hpos | hneg
            · exact hmk_from c hpos (Or.inl rfl)
            · exact hmk_from (-c) hneg (Or.inr rfl)
          obtain ⟨p, hp_mem, hpm_eq, hq_wt, hodd_sum, hp_w3, hp_w5⟩ := hpick_p
          have hbit := hmk p hp_mem hodd_sum (by omega) hp_w3 hp_w5
          rw [hpm_eq] at hbit
          exact ⟨c, hcx, Finset.mem_image.mpr ⟨⟨parMask c, hpm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩, rfl⟩⟩)
      exact le_trans hcard (Nat.mul_le_mul_left 2 hS_le)
    have hK3_le : (K.filter fun x => l1Weight x ≤ 3).card ≤ min b3 (2 * popcount32 mk3) :=
      le_min hb3 (hmask_card 3 mk3 (fun p hp ho hq hw3 _ => (hmasks p hp ho (by omega)).2.2 hq (hw3 le_rfl)) (by omega))
    have hK5_le : (K.filter fun x => l1Weight x ≤ 5).card ≤ min b5 (2 * popcount32 mk5) :=
      le_min hb5 (hmask_card 5 mk5 (fun p hp ho hq _ hw5 => (hmasks p hp ho (by omega)).2.1 hq (hw5 le_rfl)) (by omega))
    have hK7_le : (K.filter fun x => l1Weight x ≤ 7).card ≤ min b7 (2 * popcount32 mk7) :=
      le_min hb7 (hmask_card 7 mk7 (fun p hp ho hq _ _ => (hmasks p hp ho hq).1) le_rfl)
    let mFull : ℕ → ℕ := fun w =>
      if w ≤ 3 then min b3 (2 * popcount32 mk3)
      else if w ≤ 5 then min b5 (2 * popcount32 mk5)
      else if w ≤ 7 then min b7 (2 * popcount32 mk7)
      else if w ≤ nOdd then mFn w else mFn nOdd
    have hmFull_cap : ∀ w, Odd w → 3 ≤ w → w ≤ 21 → (K.filter fun x => l1Weight x ≤ w).card ≤ mFull w := by
      intro w ho h3 h21; dsimp only [mFull]; split_ifs with hw3 hw5 hw7 hwn
      · have hw : w = 3 := by omega
        subst hw; exact hK3_le
      · have hw : w = 5 := by obtain ⟨t, ht⟩ := ho; omega
        subst hw; exact hK5_le
      · have hw : w = 7 := by obtain ⟨t, ht⟩ := ho; omega
        subst hw; exact hK7_le
      · exact hcap_base w ho h3 hwn
      · have hsub : (K.filter fun x => l1Weight x ≤ w) ⊆ (K.filter fun x => l1Weight x ≤ nOdd) := fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hO_le_nOdd x (hK_sub (Finset.mem_filter.mp hx).1)⟩
        exact le_trans (Finset.card_le_card hsub) (hcap_base nOdd hnOdd_odd (by omega) le_rfl)
    obtain ⟨E0_6, hE0_6_sub, hE0_6_wt, hE0_6_card⟩ :=
      orth3_epos_card_ge4 hv_pos hh_O hh_li (by omega) (by omega) (by omega) hdot01 hdot02 hdot12 hEpos_cover
    have hchk_mono : dedupExactMkOk (r6AbelSum 21 dNum dDen mFull) (abelMInt 21 mFull) 21 dNum dDen 0 4 0 0 0 = true := by
      have hab_eq := r6AbelSum_21_split nOdd dNum dDen (min b3 (2 * popcount32 mk3))
        (min b5 (2 * popcount32 mk5)) (min b7 (2 * popcount32 mk7)) mFn
      have hmk_eq := abelMInt_21_split nOdd (min b3 (2 * popcount32 mk3))
        (min b5 (2 * popcount32 mk5)) (min b7 (2 * popcount32 mk7)) mFn
      exact dedupExactMkOk_mono_ab_mk (by dsimp only [mFull]; rw [hab_eq]; omega)
        (by dsimp only [mFull]; rw [hmk_eq]; omega) hchk
    have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ_lo
    exact dedup_exact_mk_sound (nOdd := 21) ⟨10, rfl⟩ (by omega) hdDen hδ_lo hδ_hi hv_pos hv_inj
      (fun x hx => le_trans (hO_le_nOdd x hx) hnOdd_le21)
      hK_sub hEpos_ge4 hE_sum hdedup hmFull_cap
      (Finset.empty_subset _) (fun _ h => by simp at h) (Nat.zero_le _)
      hE0_6_sub hE0_6_wt hE0_6_card
      (by
        simp only [Nat.cast_zero, zero_div, Finset.empty_union]
        exact Finset.sum_nonneg fun e _ => div_nonneg
          (Finset.sum_nonneg fun S _ => div_nonneg
            (mul_nonneg (by norm_num) (add_nonneg (add_nonneg hδ_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
            (pow_nonneg (by norm_num) _))
          (pow_nonneg (by norm_num) _))
      (Or.inl ⟨rfl, rfl⟩) hchk_mono

/-- Generalized `5×5` Schur-complement Gram checker supporting `jw5 ≤ 5` (`[5,5,5,5,5]`,
`[3,5,5,5,5]`) and `orth3` `m6 = 4` (`[3,3,3,7,7]`). -/
def exactGram5V6Core (dNum dDen d0 d1 d2 d3 d4 detMin b3 b5 b7 abTail21 mkTail21 : ℕ) : Bool :=
  let prod5 := d0 * d1 * d2 * d3 * d4
  if detMin > prod5 then true
  else if d4 > 7 || d0 < 3 || d1 < d0 || d2 < d1 || d3 < d2 || d4 < d3 then false
  else
  let jw3 := (if d0 ≤ 3 then 1 else 0) + (if d1 ≤ 3 then 1 else 0) + (if d2 ≤ 3 then 1 else 0) +
             (if d3 ≤ 3 then 1 else 0) + (if d4 ≤ 3 then 1 else 0)
  let jw5 := (if d0 ≤ 5 then 1 else 0) + (if d1 ≤ 5 then 1 else 0) + (if d2 ≤ 5 then 1 else 0) +
             (if d3 ≤ 5 then 1 else 0) + (if d4 ≤ 5 then 1 else 0)
  let d0i : ℤ := d0; let d1i : ℤ := d1; let d2i : ℤ := d2; let d3i : ℤ := d3; let d4i : ℤ := d4
  let detMinZ : ℤ := detMin
  let det4MinZ : ℤ := ((detMin + d4 - 1) / d4 : ℕ)
  let b01 : ℕ := bndOf d0 d1; let b02 : ℕ := bndOf d0 d2; let b12 : ℕ := bndOf d1 d2
  let b03 : ℕ := bndOf d0 d3; let b13 : ℕ := bndOf d1 d3; let b23 : ℕ := bndOf d2 d3
  let b04 : ℕ := bndOf d0 d4; let b14 : ℕ := bndOf d1 d4; let b24 : ℕ := bndOf d2 d4; let b34 : ℕ := bndOf d3 d4
  let sym23 := d2 == d3; let sym34 := d3 == d4
  allIntRange 0 (b01 : ℤ) fun g01 =>
    if (d0i * d1i - g01 * g01) * d2i * d3i * d4i < detMinZ then true
    else
    allIntRange 0 (b02 : ℤ) fun g02 =>
      let g12Lo : ℤ := if g01 == 0 then 0 else -(b12 : ℤ)
      allIntRange g12Lo (b12 : ℤ) fun g12 =>
        let c33 := detSym3 d0i d1i d2i g01 g02 g12
        if c33 ≤ 0 || c33 * d3i * d4i < detMinZ then true
        else
        let g03Lo : ℤ := if sym23 then g02 else 0
        allIntRange g03Lo (b03 : ℤ) fun g03 =>
          let g13Lo : ℤ := if sym23 && g01 != 0 && g03 == g02 then g12 else -(b13 : ℤ)
          allIntRange g13Lo (b13 : ℤ) fun g13 =>
            let c22 := detSym3 d0i d1i d3i g01 g03 g13
            if c22 ≤ 0 || c22 * d2i * d4i < detMinZ then true
            else
            allIntRange (-(b23 : ℤ)) (b23 : ℤ) fun g23 =>
              let (det4, a00, a01, a02, a03, a11, a12, a13, a22, a23, a33) :=
                adjSym4 d0i d1i d2i d3i g01 g02 g03 g12 g13 g23
              if det4 < det4MinZ || a00 ≤ 0 || a11 ≤ 0 || a22 ≤ 0 || a33 ≤ 0 then true
              else
              let qLim := d4i * det4 - detMinZ
              let g04Lo : ℤ := if sym34 then g03 else 0
              allIntRange g04Lo (b04 : ℤ) fun g04 =>
                if d0i * d4i - g04 * g04 ≤ 0 then true
                else
                let g14Lo : ℤ := if sym34 && g04 == g03 then g13 else -(b14 : ℤ)
                allIntRange g14Lo (b14 : ℤ) fun g14 =>
                  let c23 := detSym3 d0i d1i d4i g01 g04 g14
                  if c23 ≤ 0 || c23 * d2i * d3i < detMinZ then true
                  else
                  allIntRange (-(b24 : ℤ)) (b24 : ℤ) fun g24 =>
                    let c13 := detSym3 d0i d2i d4i g02 g04 g24
                    if c13 ≤ 0 || c13 * d1i * d3i < detMinZ then true
                    else
                    let c03 := detSym3 d1i d2i d4i g12 g14 g24
                    if c03 ≤ 0 || c03 * d0i * d3i < detMinZ then true
                    else
                    let cq := a00 * g04 * g04 + a11 * g14 * g14 + a22 * g24 * g24 +
                      2 * (a01 * g04 * g14 + a02 * g04 * g24 + a12 * g14 * g24)
                    let bq := a03 * g04 + a13 * g14 + a23 * g24
                    if bq * bq < a33 * (cq - qLim) then true
                    else
                    allIntRange (-(b34 : ℤ)) (b34 : ℤ) fun g34 =>
                      let det5 := d4i * det4 - (a33 * g34 * g34 + 2 * bq * g34 + cq)
                      if det5 < detMinZ then true
                      else
                      let cof0 := (adjSym4 d1i d2i d3i d4i g12 g13 g14 g23 g24 g34).1
                      if cof0 ≤ 0 || cof0 * d0i < detMinZ then true
                      else
                      let cof1 := (adjSym4 d0i d2i d3i d4i g02 g03 g04 g23 g24 g34).1
                      if cof1 ≤ 0 || cof1 * d1i < detMinZ then true
                      else
                      let cof2 := (adjSym4 d0i d1i d3i d4i g01 g03 g04 g13 g14 g34).1
                      if cof2 ≤ 0 || cof2 * d2i < detMinZ then true
                      else
                      let cof3 := (adjSym4 d0i d1i d2i d4i g01 g02 g04 g12 g14 g24).1
                      if cof3 ≤ 0 || cof3 * d3i < detMinZ then true
                      else
                      let det5n := det5.toNat
                      let b0 := Nat.sqrt (7 * cof0.toNat / det5n)
                      let b1 := Nat.sqrt (7 * cof1.toNat / det5n)
                      let b2 := Nat.sqrt (7 * cof2.toNat / det5n)
                      let b3b := Nat.sqrt (7 * cof3.toNat / det5n)
                      let b4 := Nat.sqrt (7 * det4.toNat / det5n)
                      if d0 == 3 && d1 == 3 && d2 == 3 && g01 == 0 && g02 == 0 && g12 == 0 then
                        checkBox5Orth3 dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21
                          g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 b0 b1 b2 b3b b4
                      else
                        checkBox5General dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21
                          g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 b0 b1 b2 b3b b4

private lemma gramMatZ_det_pos_v6 {k a : ℕ} {h : Fin k → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i))) :
    0 < (gramMatZ h).det := by
  have hnn : (0 : ℝ) ≤ ((gramMatZ h).det : ℝ) := by
    rw [← gramMat_det_eq_int_cast]
    let A : Matrix (Fin a) (Fin k) ℝ := Matrix.of fun t i => vecR (h i) t
    have hgram : gramMat (fun i => vecR (h i)) = Aᴴ * A := by
      ext i j; simp [gramMat, dotVec, A, Matrix.mul_apply]
    rw [hgram]; exact (Matrix.posSemidef_conjTranspose_mul_self A).det_nonneg
  have hne : (gramMatZ h).det ≠ 0 := by
    intro h0
    let GQ : Matrix (Fin k) (Fin k) ℚ := (Int.castRingHom ℚ).mapMatrix (gramMatZ h)
    have hGQ_det : GQ.det = 0 := by
      dsimp only [GQ]; rw [← RingHom.map_det (Int.castRingHom ℚ) (gramMatZ h), h0, map_zero]
    obtain ⟨c, hc_nz, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hGQ_det
    have hsum_sq : ∑ t : Fin a, (∑ i : Fin k, c i * (h i t : ℚ)) ^ 2 = 0 := by
      have hid : ∑ t : Fin a, (∑ i : Fin k, c i * (h i t : ℚ)) ^ 2 = ∑ i : Fin k, c i * (GQ.mulVec c i) := by
        simp only [sq, Matrix.mulVec, dotProduct, GQ, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom, gramMatZ, dotZ, Int.cast_sum, Int.cast_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hid, hGc]; simp
    have hzero : ∀ t : Fin a, ∑ i : Fin k, c i * (h i t : ℚ) = 0 := fun t => by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum_sq t (Finset.mem_univ t)
      exact sq_eq_zero_iff.mp hsq
    have hlin : ∑ i : Fin k, c i • vecQ (h i) = 0 := by
      ext t; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] using hzero t
    exact hc_nz (funext fun i => Fintype.linearIndependent_iff.mp hh_li c hlin i)
  have hnnZ : 0 ≤ (gramMatZ h).det := by exact_mod_cast hnn
  omega

private lemma gramMatZ_sub_det_pos_v6 {k m a : ℕ} {h : Fin k → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (f : Fin m → Fin k) (hf : Function.Injective f) :
    0 < (gramMatZ (fun i => h (f i))).det :=
  gramMatZ_det_pos_v6 (hh_li.comp f hf)

private lemma gramMatZ_det_le_prod_v6 {k a : ℕ} {v : Fin a → ℕ} {h : Fin k → Fin a → ℤ}
    (hh_O : ∀ i : Fin k, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))) :
    (gramMatZ h).det ≤ ∏ i : Fin k, (l1Weight (h i) : ℤ) := by
  have hdet := gramMat_det_le_prod_normSq (fun i => vecR (h i))
  rw [gramMat_det_eq_int_cast] at hdet
  have hnorm : ∀ i : Fin k, normSq (vecR (h i)) = (l1Weight (h i) : ℝ) := fun i => by
    rw [normSq_vecR_eq_intNormSq,
      intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1]
  simp_rw [hnorm] at hdet
  exact_mod_cast hdet

private lemma fischer_sub3_v6 {a : ℕ} {v : Fin a → ℕ} {h : Fin 5 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 5, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (i0 i1 i2 j0 j1 : Fin 5)
    (hperm : Function.Injective ![i0, i1, i2, j0, j1]) :
    0 < detSym3 (dotZ (h i0) (h i0)) (dotZ (h i1) (h i1)) (dotZ (h i2) (h i2))
          (dotZ (h i0) (h i1)) (dotZ (h i0) (h i2)) (dotZ (h i1) (h i2)) ∧
    (gramMatZ h).det ≤
      detSym3 (dotZ (h i0) (h i0)) (dotZ (h i1) (h i1)) (dotZ (h i2) (h i2))
        (dotZ (h i0) (h i1)) (dotZ (h i0) (h i2)) (dotZ (h i1) (h i2)) *
        (l1Weight (h j0) : ℤ) * (l1Weight (h j1) : ℤ) := by
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![i0, i1, i2, j0, j1]
    (Finite.injective_iff_bijective.mp hperm)
  let hp : Fin 5 → Fin a → ℤ := fun k => h (σ k)
  have hdet_eq : (gramMatZ hp).det = (gramMatZ h).det := by
    have hsub : gramMatZ hp = (gramMatZ h).submatrix σ σ := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hpos : 0 < (gramMatZ (fun k : Fin 3 => hp ⟨k.1, by omega⟩)).det :=
    gramMatZ_sub_det_pos_v6 (hh_li.comp σ σ.injective) (fun k : Fin 3 => ⟨k.1, by omega⟩)
      (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
  have hfisch := gramMat_det_le_prefix_mul_suffix (by omega : 3 ≤ 5) (fun k => vecR (hp k))
  have hnorm : ∀ k : Fin 5, normSq (vecR (hp k)) = (l1Weight (hp k) : ℝ) := fun k => by
    rw [normSq_vecR_eq_intNormSq,
      intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O (σ k))).1).1]
  simp_rw [hnorm] at hfisch
  rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at hfisch
  have hsuf : (∏ k ∈ Finset.univ.filter (fun k : Fin 5 => 3 ≤ k.1), (l1Weight (hp k) : ℝ)) =
      (l1Weight (hp 3) : ℝ) * (l1Weight (hp 4) : ℝ) := by
    have hset : Finset.univ.filter (fun k : Fin 5 => 3 ≤ k.1) = ({3, 4} : Finset (Fin 5)) := by decide
    rw [hset, Finset.prod_pair (by decide)]
  rw [hsuf] at hfisch
  have hleZ : (gramMatZ hp).det ≤ (gramMatZ (fun k : Fin 3 => hp ⟨k.1, by omega⟩)).det *
      (l1Weight (hp 3) : ℤ) * (l1Weight (hp 4) : ℤ) := by
    have : ((gramMatZ hp).det : ℝ) ≤ ((gramMatZ (fun k : Fin 3 => hp ⟨k.1, by omega⟩)).det : ℝ) *
        (l1Weight (hp 3) : ℝ) * (l1Weight (hp 4) : ℝ) := by linarith
    exact_mod_cast this
  rw [gramMatZ_det_fin3] at hpos hleZ
  have h3 : hp 3 = h j0 := rfl; have h4 : hp 4 = h j1 := rfl
  simp only [h3, h4, hdet_eq] at hpos hleZ
  exact ⟨hpos, hleZ⟩

private lemma cof4_of_skip_v6 {a : ℕ} (h : Fin 5 → Fin a → ℤ) (k : Fin 5) :
    (gramMatZ (fun i : Fin 4 => h (skipFin k i))).det =
      match k with
      | ⟨0, _⟩ => (adjSym4 (dotZ (h 1) (h 1)) (dotZ (h 2) (h 2)) (dotZ (h 3) (h 3)) (dotZ (h 4) (h 4))
                    (dotZ (h 1) (h 2)) (dotZ (h 1) (h 3)) (dotZ (h 1) (h 4))
                    (dotZ (h 2) (h 3)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))).1
      | ⟨1, _⟩ => (adjSym4 (dotZ (h 0) (h 0)) (dotZ (h 2) (h 2)) (dotZ (h 3) (h 3)) (dotZ (h 4) (h 4))
                    (dotZ (h 0) (h 2)) (dotZ (h 0) (h 3)) (dotZ (h 0) (h 4))
                    (dotZ (h 2) (h 3)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))).1
      | ⟨2, _⟩ => (adjSym4 (dotZ (h 0) (h 0)) (dotZ (h 1) (h 1)) (dotZ (h 3) (h 3)) (dotZ (h 4) (h 4))
                    (dotZ (h 0) (h 1)) (dotZ (h 0) (h 3)) (dotZ (h 0) (h 4))
                    (dotZ (h 1) (h 3)) (dotZ (h 1) (h 4)) (dotZ (h 3) (h 4))).1
      | ⟨3, _⟩ => (adjSym4 (dotZ (h 0) (h 0)) (dotZ (h 1) (h 1)) (dotZ (h 2) (h 2)) (dotZ (h 4) (h 4))
                    (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 0) (h 4))
                    (dotZ (h 1) (h 2)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4))).1
      | ⟨4, _⟩ => (adjSym4 (dotZ (h 0) (h 0)) (dotZ (h 1) (h 1)) (dotZ (h 2) (h 2)) (dotZ (h 3) (h 3))
                    (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 0) (h 3))
                    (dotZ (h 1) (h 2)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))).1 := by
  fin_cases k <;> (rw [gramMatZ_det_fin4]; rfl)

set_option maxHeartbeats 1200000 in
set_option maxHeartbeats 4000000 in
theorem exactGram5V6Core_sound {a nOdd dNum dDen d0 d1 d2 d3 d4 detMin b3 b5 b7 abTail21 mkTail21 : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge7 : 7 ≤ nOdd) (hnOdd_le21 : nOdd ≤ 21) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hO_le_nOdd : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {h : Fin 5 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 5, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hh_wt : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3 ∧ l1Weight (h 4) = d4)
    (hdet_ge : (detMin : ℤ) ≤ (gramMatZ h).det)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (hK_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h i))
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
    (hspan_Z : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 7 →
      ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h i ∧
        (∀ i : Fin 5, l1Weight x < l1Weight (h i) → c i = 0))
    {mFn : ℕ → ℕ}
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w)
    (hb3 : (K.filter fun x => l1Weight x ≤ 3).card ≤ b3)
    (hb5 : (K.filter fun x => l1Weight x ≤ 5).card ≤ b5)
    (hb7 : (K.filter fun x => l1Weight x ≤ 7).card ≤ b7)
    (habTail : abTail21Of nOdd dNum dDen mFn ≤ abTail21)
    (hmkTail : mkTail21Of nOdd mFn ≤ mkTail21)
    (hchk : exactGram5V6Core dNum dDen d0 d1 d2 d3 d4 detMin b3 b5 b7 abTail21 mkTail21 = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ := by
  classical
  unfold exactGram5V6Core at hchk
  dsimp only at hchk
  by_cases hgt : detMin > d0 * d1 * d2 * d3 * d4
  · have hle := gramMatZ_det_le_prod_v6 (v := v) hh_O
    rw [Fin.prod_univ_five, hh_wt.1, hh_wt.2.1, hh_wt.2.2.1, hh_wt.2.2.2.1, hh_wt.2.2.2.2] at hle
    have : (d0 * d1 * d2 * d3 * d4 : ℤ) < (detMin : ℤ) := by exact_mod_cast hgt
    omega
  simp only [hgt, ↓reduceIte] at hchk
  by_cases hbad : (decide (d4 > 7) || decide (d0 < 3) || decide (d1 < d0) || decide (d2 < d1) || decide (d3 < d2) || decide (d4 < d3)) = true
  · simp only [hbad, ↓reduceIte] at hchk; cases hchk
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
  have hd_ok : 3 ≤ d0 ∧ d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d3 ≤ d4 ∧ d4 ≤ 7 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  set jw3 := (if d0 ≤ 3 then 1 else 0) + (if d1 ≤ 3 then 1 else 0) + (if d2 ≤ 3 then 1 else 0) +
             (if d3 ≤ 3 then 1 else 0) + (if d4 ≤ 3 then 1 else 0)
  set jw5 := (if d0 ≤ 5 then 1 else 0) + (if d1 ≤ 5 then 1 else 0) + (if d2 ≤ 5 then 1 else 0) +
             (if d3 ≤ 5 then 1 else 0) + (if d4 ≤ 5 then 1 else 0)
  obtain ⟨sgn, σ, hsgn, hσ_wt, _, hn01, hn02, hn03, hn04, hn12, hn23, hn34⟩ := exists_norm_fin5 h
  let h' := signPermBasis h sgn σ
  obtain ⟨h'_O, h'_wt_eq, h'_li, h'_det, _, _⟩ := signPermBasis_props hh_O hh_li sgn hsgn σ hσ_wt
  have h'_wt : l1Weight (h' 0) = d0 ∧ l1Weight (h' 1) = d1 ∧ l1Weight (h' 2) = d2 ∧
      l1Weight (h' 3) = d3 ∧ l1Weight (h' 4) = d4 :=
    ⟨(h'_wt_eq 0).trans hh_wt.1, (h'_wt_eq 1).trans hh_wt.2.1, (h'_wt_eq 2).trans hh_wt.2.2.1,
     (h'_wt_eq 3).trans hh_wt.2.2.2.1, (h'_wt_eq 4).trans hh_wt.2.2.2.2⟩
  have h'_det_ge : (detMin : ℤ) ≤ (gramMatZ h').det := by rw [h'_det]; exact hdet_ge
  have h'_supp : ∀ i : Fin 5, supp (h' i) = supp (h (σ i)) := fun i => by
    dsimp only [h', signPermBasis]
    rcases hsgn i with h1 | h1 <;> rw [h1] <;> ext t <;> simp [supp]
  have h'_K_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h' i) := fun i => by
    obtain ⟨y, hyK, hys⟩ := hK_h (σ i)
    exact ⟨y, hyK, hys.trans (h'_supp i).symm⟩
  have h'_span_Z : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 7 →
      ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h' i ∧
        (∀ i : Fin 5, l1Weight x < l1Weight (h' i) → c i = 0) := by
    intro x hxO hx7
    obtain ⟨c, hcx, hc0⟩ := hspan_Z x hxO hx7
    refine ⟨fun i => sgn i * c (σ i), ?_, fun i hi => ?_⟩
    · rw [hcx]
      have : ∑ i : Fin 5, (sgn i * c (σ i)) • h' i = ∑ i : Fin 5, c (σ i) • h (σ i) :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [h', signPermBasis]
          rw [smul_smul]
          have hs : sgn i * c (σ i) * sgn i = c (σ i) := by
            rcases hsgn i with h1 | h1 <;> rw [h1] <;> ring
          rw [hs]
      rw [this]
      exact (Equiv.sum_comp σ (fun j => c j • h j)).symm
    · dsimp only; rw [hc0 (σ i) (by rw [hσ_wt i, ← h'_wt_eq i]; exact hi), mul_zero]
  have h'_jw3_iff : ∀ i : Fin 5, i.1 < jw3 ↔ l1Weight (h' i) ≤ 3 := fun i => by
    fin_cases i
    · show 0 < jw3 ↔ l1Weight (h' 0) ≤ 3; rw [h'_wt.1]; dsimp only [jw3]; split_ifs <;> omega
    · show 1 < jw3 ↔ l1Weight (h' 1) ≤ 3; rw [h'_wt.2.1]; dsimp only [jw3]; split_ifs <;> omega
    · show 2 < jw3 ↔ l1Weight (h' 2) ≤ 3; rw [h'_wt.2.2.1]; dsimp only [jw3]; split_ifs <;> omega
    · show 3 < jw3 ↔ l1Weight (h' 3) ≤ 3; rw [h'_wt.2.2.2.1]; dsimp only [jw3]; split_ifs <;> omega
    · show 4 < jw3 ↔ l1Weight (h' 4) ≤ 3; rw [h'_wt.2.2.2.2]; dsimp only [jw3]; split_ifs <;> omega
  have h'_jw5_iff : ∀ i : Fin 5, i.1 < jw5 ↔ l1Weight (h' i) ≤ 5 := fun i => by
    fin_cases i
    · show 0 < jw5 ↔ l1Weight (h' 0) ≤ 5; rw [h'_wt.1]; dsimp only [jw5]; split_ifs <;> omega
    · show 1 < jw5 ↔ l1Weight (h' 1) ≤ 5; rw [h'_wt.2.1]; dsimp only [jw5]; split_ifs <;> omega
    · show 2 < jw5 ↔ l1Weight (h' 2) ≤ 5; rw [h'_wt.2.2.1]; dsimp only [jw5]; split_ifs <;> omega
    · show 3 < jw5 ↔ l1Weight (h' 3) ≤ 5; rw [h'_wt.2.2.2.1]; dsimp only [jw5]; split_ifs <;> omega
    · show 4 < jw5 ↔ l1Weight (h' 4) ≤ 5; rw [h'_wt.2.2.2.2]; dsimp only [jw5]; split_ifs <;> omega
  have h'_jw3_le : jw3 ≤ 5 := by dsimp only [jw3]; split_ifs <;> omega
  have h'_span_le3 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 3 →
      vecQ x ∈ Submodule.span ℚ (Set.range fun i : Fin jw3 => vecQ (h' ⟨i.1, Nat.lt_of_lt_of_le i.2 h'_jw3_le⟩)) := by
    intro x hxO hx3
    obtain ⟨c, hcx, hc0⟩ := h'_span_Z x hxO (by omega)
    have hvec : vecQ x = ∑ i : Fin jw3, (c ⟨i.1, Nat.lt_of_lt_of_le i.2 h'_jw3_le⟩ : ℚ) •
        vecQ (h' ⟨i.1, Nat.lt_of_lt_of_le i.2 h'_jw3_le⟩) := by
      ext t
      have ht := congrFun hcx t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at ht ⊢
      have hcast : (x t : ℚ) = ∑ i : Fin 5, (c i : ℚ) * (h' i t : ℚ) := by exact_mod_cast ht
      rw [hcast, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 5 => i.1 < jw3)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => ¬ i.1 < jw3), (c i : ℚ) * (h' i t : ℚ) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hni : ¬ i.1 < jw3 := (Finset.mem_filter.mp hi).2
          have hgt3 : 3 < l1Weight (h' i) := by have := (h'_jw3_iff i).not.mp hni; omega
          rw [hc0 i (by omega)]; simp
      rw [hz, add_zero]
      exact (Finset.sum_bij (fun (i : Fin jw3) _ => (⟨i.1, Nat.lt_of_lt_of_le i.2 h'_jw3_le⟩ : Fin 5))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun x _ y _ hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
        (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hvec]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdiag : ∀ i : Fin 5, dotZ (h' i) (h' i) = (l1Weight (h' i) : ℤ) := fun i => by
    rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (h'_O i)).1).1]
  have hd0' : dotZ (h' 0) (h' 0) = (d0 : ℤ) := by rw [hdiag 0, h'_wt.1]
  have hd1' : dotZ (h' 1) (h' 1) = (d1 : ℤ) := by rw [hdiag 1, h'_wt.2.1]
  have hd2' : dotZ (h' 2) (h' 2) = (d2 : ℤ) := by rw [hdiag 2, h'_wt.2.2.1]
  have hd3' : dotZ (h' 3) (h' 3) = (d3 : ℤ) := by rw [hdiag 3, h'_wt.2.2.2.1]
  have hd4' : dotZ (h' 4) (h' 4) = (d4 : ℤ) := by rw [hdiag 4, h'_wt.2.2.2.2]
  have hoff : ∀ i j : Fin 5, i ≠ j → (dotZ (h' i) (h' j)).natAbs ≤ bndOf (l1Weight (h' i)) (l1Weight (h' j)) := fun i j hij => by
    have h1 := offdiag_dotZ_bound hv_pos hv_inj
      (Finset.mem_filter.mp (h'_O i)).1 (Finset.mem_filter.mp (h'_O i)).2
      (Finset.mem_filter.mp (h'_O j)).1 (Finset.mem_filter.mp (h'_O j)).2
      (fun heq => by
        have hlin : (1 : ℚ) • vecQ (h' i) + (1 : ℚ) • vecQ (h' j) = 0 := by
          ext t; have ht := congrFun heq t
          simp only [Pi.add_apply, Pi.zero_apply] at ht
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply, vecQ]
          exact_mod_cast ht
        have := linearIndependent_iff'.mp h'_li ({i, j} : Finset (Fin 5)) (fun _ => 1)
          (by rw [Finset.sum_pair hij]; simpa using hlin) i (Finset.mem_insert_self ..)
        simp at this)
      (fun heq => by
        have hlin : (1 : ℚ) • vecQ (h' i) + (-1 : ℚ) • vecQ (h' j) = 0 := by
          ext t; have ht := congrFun heq t
          simp only [Pi.sub_apply, Pi.zero_apply] at ht
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul, Pi.zero_apply, vecQ]
          have : (h' i t : ℚ) - (h' j t : ℚ) = 0 := by exact_mod_cast ht
          linarith
        have := linearIndependent_iff'.mp h'_li ({i, j} : Finset (Fin 5)) (fun k => if k = i then 1 else -1)
          (by rw [Finset.sum_pair hij]; simpa [hij.symm] using hlin) i (Finset.mem_insert_self ..)
        simp at this)
    unfold bndOf; omega
  set g01 := dotZ (h' 0) (h' 1); set g02 := dotZ (h' 0) (h' 2); set g12 := dotZ (h' 1) (h' 2)
  set g03 := dotZ (h' 0) (h' 3); set g13 := dotZ (h' 1) (h' 3); set g23 := dotZ (h' 2) (h' 3)
  set g04 := dotZ (h' 0) (h' 4); set g14 := dotZ (h' 1) (h' 4); set g24 := dotZ (h' 2) (h' 4); set g34 := dotZ (h' 3) (h' 4)
  have hb01 : g01.natAbs ≤ bndOf d0 d1 := by simpa [h'_wt.1, h'_wt.2.1] using hoff 0 1 (by decide)
  have hb02 : g02.natAbs ≤ bndOf d0 d2 := by simpa [h'_wt.1, h'_wt.2.2.1] using hoff 0 2 (by decide)
  have hb12 : g12.natAbs ≤ bndOf d1 d2 := by simpa [h'_wt.2.1, h'_wt.2.2.1] using hoff 1 2 (by decide)
  have hb03 : g03.natAbs ≤ bndOf d0 d3 := by simpa [h'_wt.1, h'_wt.2.2.2.1] using hoff 0 3 (by decide)
  have hb13 : g13.natAbs ≤ bndOf d1 d3 := by simpa [h'_wt.2.1, h'_wt.2.2.2.1] using hoff 1 3 (by decide)
  have hb23 : g23.natAbs ≤ bndOf d2 d3 := by simpa [h'_wt.2.2.1, h'_wt.2.2.2.1] using hoff 2 3 (by decide)
  have hb04 : g04.natAbs ≤ bndOf d0 d4 := by simpa [h'_wt.1, h'_wt.2.2.2.2] using hoff 0 4 (by decide)
  have hb14 : g14.natAbs ≤ bndOf d1 d4 := by simpa [h'_wt.2.1, h'_wt.2.2.2.2] using hoff 1 4 (by decide)
  have hb24 : g24.natAbs ≤ bndOf d2 d4 := by simpa [h'_wt.2.2.1, h'_wt.2.2.2.2] using hoff 2 4 (by decide)
  have hb34 : g34.natAbs ≤ bndOf d3 d4 := by simpa [h'_wt.2.2.2.1, h'_wt.2.2.2.2] using hoff 3 4 (by decide)
  -- Minor inequalities from Fischer & PD:
  have h3_012 := fischer_sub3_v6 h'_O h'_li 0 1 2 3 4 (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
  have h3_013 := fischer_sub3_v6 h'_O h'_li 0 1 3 2 4 (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
  have h3_014 := fischer_sub3_v6 h'_O h'_li 0 1 4 2 3 (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
  have h3_024 := fischer_sub3_v6 h'_O h'_li 0 2 4 1 3 (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
  have h3_124 := fischer_sub3_v6 h'_O h'_li 1 2 4 0 3 (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
  have h3_123 := fischer_sub3_v6 h'_O h'_li 1 2 3 0 4 (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
  have h3_023 := fischer_sub3_v6 h'_O h'_li 0 2 3 1 4 (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
  rw [hd0', hd1', hd2', h'_wt.2.2.2.1, h'_wt.2.2.2.2] at h3_012
  rw [hd0', hd1', hd3', h'_wt.2.2.1, h'_wt.2.2.2.2] at h3_013
  rw [hd0', hd1', hd4', h'_wt.2.2.1, h'_wt.2.2.2.1] at h3_014
  rw [hd0', hd2', hd4', h'_wt.2.1, h'_wt.2.2.2.1] at h3_024
  rw [hd1', hd2', hd4', h'_wt.1, h'_wt.2.2.2.1] at h3_124
  rw [hd1', hd2', hd3'] at h3_123
  rw [hd0', hd2', hd3'] at h3_023
  have h2_01_le : (gramMatZ h').det ≤ ((d0 : ℤ) * (d1 : ℤ) - g01 * g01) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) := by
    have hfisch := gramMat_det_le_prefix_mul_suffix (by omega : 2 ≤ 5) (fun k => vecR (h' k))
    have hnorm : ∀ k : Fin 5, normSq (vecR (h' k)) = (l1Weight (h' k) : ℝ) := fun k => by
      rw [normSq_vecR_eq_intNormSq, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (h'_O k)).1).1]
    simp_rw [hnorm, gramMat_det_eq_int_cast] at hfisch
    have hset : Finset.univ.filter (fun k : Fin 5 => 2 ≤ k.1) = ({2, 3, 4} : Finset (Fin 5)) := by decide
    rw [hset, Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at hfisch
    have h2d : (gramMatZ (fun k : Fin 2 => h' ⟨k.1, by omega⟩)).det = (d0 : ℤ) * (d1 : ℤ) - g01 * g01 := by
      rw [Matrix.det_fin_two]
      have hsym : dotZ (h' 1) (h' 0) = g01 := by unfold g01 dotZ; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      change dotZ (h' 0) (h' 0) * dotZ (h' 1) (h' 1) - dotZ (h' 0) (h' 1) * dotZ (h' 1) (h' 0) = _
      rw [hd0', hd1', hsym]
    rw [h2d, h'_wt.2.2.1, h'_wt.2.2.2.1, h'_wt.2.2.2.2] at hfisch
    have : ((gramMatZ h').det : ℝ) ≤ (((d0 : ℤ) * (d1 : ℤ) - g01 * g01) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) : ℝ) := by
      push_cast at hfisch ⊢; linarith
    exact_mod_cast this
  have h2_04_pos : 0 < (d0 : ℤ) * (d4 : ℤ) - g04 * g04 := by
    have hpos := gramMatZ_sub_det_pos_v6 h'_li ![0, 4] (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
    rw [Matrix.det_fin_two] at hpos
    have hsub : (gramMatZ fun i => h' (![0, 4] i)) 0 0 * (gramMatZ fun i => h' (![0, 4] i)) 1 1 -
        (gramMatZ fun i => h' (![0, 4] i)) 0 1 * (gramMatZ fun i => h' (![0, 4] i)) 1 0 =
        (d0 : ℤ) * (d4 : ℤ) - g04 * g04 := by
      simp only [gramMatZ, Matrix.cons_val_zero, Matrix.cons_val_one, hd0', hd4', g04]
      have hsym : dotZ (h' 4) (h' 0) = dotZ (h' 0) (h' 4) := by
        unfold dotZ; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hsym]
    rw [hsub] at hpos; exact hpos
  have hcof_pos : ∀ k : Fin 5, 0 < (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det := fun k =>
    gramMatZ_sub_det_pos_v6 h'_li (skipFin k) (skipFin k).injective
  have hcof_le : ∀ k : Fin 5, (gramMatZ h').det ≤ (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det * (l1Weight (h' k) : ℤ) := fun k => by
    have hle := gramMat_det_le_cofactor_mul_diag h' k
    rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast,
      intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (h'_O k)).1).1] at hle
    exact_mod_cast hle
  have hdet5_eq : (gramMatZ h').det = detSym5Schur (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ)
      g01 g02 g03 g04 g12 g13 g14 g23 g24 g34 := by
    rw [gramMatZ_det_fin5, hd0', hd1', hd2', hd3', hd4']
  -- Unroll the 10 `allIntRange` levels cleanly:
  have h1 := allIntRange_spec hchk g01 hn01 (by omega)
  clear hchk
  simp only [show ¬ ((d0 : ℤ) * (d1 : ℤ) - g01 * g01) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) < (detMin : ℤ) by
    have := le_trans h'_det_ge h2_01_le; omega, ↓reduceIte] at h1
  have h2 := allIntRange_spec h1 g02 hn02 (by omega)
  clear h1
  have h3 := allIntRange_spec h2 g12 (by split_ifs with hg0; exact hn12 (beq_iff_eq.mp hg0); omega)
    (by omega)
  clear h2
  simp only [show ¬ ((decide (detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) g01 g02 g12 ≤ 0) ||
      decide (detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) g01 g02 g12 * (d3 : ℤ) * (d4 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨not_le.mpr h3_012.1, not_lt.mpr (le_trans h'_det_ge h3_012.2)⟩] at h3
  have hg03_lo : (if (d2 == d3) = true then g02 else 0) ≤ g03 := by
    split_ifs with h23
    · exact (hn23 (by rw [hh_wt.2.2.1, hh_wt.2.2.2.1]; exact beq_iff_eq.mp h23)).1
    · exact hn03
  have h4 := allIntRange_spec h3 g03 hg03_lo (by omega)
  clear h3
  have hg13_lo : (if ((d2 == d3) && (g01 != 0) && (g03 == g02)) = true then g12 else -(bndOf d1 d3 : ℤ)) ≤ g13 := by
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      exact (hn23 (by rw [hh_wt.2.2.1, hh_wt.2.2.2.1]; exact hcond.1.1)).2 hcond.1.2 hcond.2.symm
    · omega
  have h5 := allIntRange_spec h4 g13 hg13_lo (by omega)
  clear h4
  simp only [show ¬ ((decide (detSym3 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) g01 g03 g13 ≤ 0) ||
      decide (detSym3 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) g01 g03 g13 * (d2 : ℤ) * (d4 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨not_le.mpr h3_013.1, not_lt.mpr (le_trans h'_det_ge h3_013.2)⟩] at h5
  have h6 := allIntRange_spec h5 g23 (by omega) (by omega)
  clear h5
  -- Destructure `adjSym4` once so all subsequent goals stay tiny:
  rcases hadj : adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23 with
    ⟨det4, a00, a01, a02, a03, a11, a12, a13, a22, a23, a33⟩
  have ha00 : a00 = detSym3 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g12 g13 g23 := by
    have := congrArg (fun t => t.2.1) hadj; simpa [adjSym4] using this.symm
  have ha11 : a11 = detSym3 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) g02 g03 g23 := by
    have := congrArg (fun t => t.2.2.2.2.2.1) hadj; simpa [adjSym4] using this.symm
  have ha22 : a22 = detSym3 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) g01 g03 g13 := by
    have := congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hadj; simpa [adjSym4] using this.symm
  have ha33 : a33 = detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) g01 g02 g12 := by
    have := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2) hadj; simpa [adjSym4] using this.symm
  have hcof4_eq : (gramMatZ (fun i : Fin 4 => h' (skipFin 4 i))).det = det4 := by
    have hc := cof4_of_skip_v6 h' 4
    simp only [hd0', hd1', hd2', hd3'] at hc
    change _ = (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1 at hc
    rw [hadj] at hc; exact hc
  have hdet4_ge : (((detMin + d4 - 1) / d4 : ℕ) : ℤ) ≤ det4 := by
    have h4l := hcof_le 4; rw [hcof4_eq, h'_wt.2.2.2.2] at h4l
    have h4p := hcof_pos 4; rw [hcof4_eq] at h4p
    have hle : (detMin : ℤ) ≤ det4 * (d4 : ℤ) := le_trans h'_det_ge h4l
    have hleN : detMin ≤ det4.toNat * d4 := by
      have : (detMin : ℤ) ≤ (det4.toNat : ℤ) * (d4 : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; exact hle
      exact_mod_cast this
    have hdiv : (detMin + d4 - 1) / d4 ≤ det4.toNat := by
      rw [mul_comm] at hleN
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    omega
  rw [hadj] at h6
  dsimp only at h6
  simp only [show ¬ ((decide (det4 < (((detMin + d4 - 1) / d4 : ℕ) : ℤ)) ||
      decide (a00 ≤ 0) || decide (a11 ≤ 0) || decide (a22 ≤ 0) || decide (a33 ≤ 0)) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    refine ⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [ha00]; exact not_le.mpr h3_123.1
    · rw [ha11]; exact not_le.mpr h3_023.1
    · rw [ha22]; exact not_le.mpr h3_013.1
    · rw [ha33]; exact not_le.mpr h3_012.1] at h6
  have hg04_lo : (if (d3 == d4) = true then g03 else 0) ≤ g04 := by
    split_ifs with h34
    · exact (hn34 (by rw [hh_wt.2.2.2.1, hh_wt.2.2.2.2]; exact beq_iff_eq.mp h34)).1
    · exact hn04
  have h7 := allIntRange_spec h6 g04 hg04_lo (by omega)
  clear h6
  simp only [show ¬ ((d0 : ℤ) * (d4 : ℤ) - g04 * g04 ≤ 0) by omega, ↓reduceIte] at h7
  have hg14_lo : (if ((d3 == d4) && (g04 == g03)) = true then g13 else -(bndOf d1 d4 : ℤ)) ≤ g14 := by
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact (hn34 (by rw [hh_wt.2.2.2.1, hh_wt.2.2.2.2]; exact hcond.1)).2 hcond.2.symm
    · omega
  have h8 := allIntRange_spec h7 g14 hg14_lo (by omega)
  clear h7
  simp only [show ¬ ((decide (detSym3 (d0 : ℤ) (d1 : ℤ) (d4 : ℤ) g01 g04 g14 ≤ 0) ||
      decide (detSym3 (d0 : ℤ) (d1 : ℤ) (d4 : ℤ) g01 g04 g14 * (d2 : ℤ) * (d3 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨not_le.mpr h3_014.1, not_lt.mpr (le_trans h'_det_ge h3_014.2)⟩] at h8
  have h9 := allIntRange_spec h8 g24 (by omega) (by omega)
  clear h8
  simp only [show ¬ ((decide (detSym3 (d0 : ℤ) (d2 : ℤ) (d4 : ℤ) g02 g04 g24 ≤ 0) ||
      decide (detSym3 (d0 : ℤ) (d2 : ℤ) (d4 : ℤ) g02 g04 g24 * (d1 : ℤ) * (d3 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨not_le.mpr h3_024.1, not_lt.mpr (le_trans h'_det_ge h3_024.2)⟩] at h9
  simp only [show ¬ ((decide (detSym3 (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g12 g14 g24 ≤ 0) ||
      decide (detSym3 (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g12 g14 g24 * (d0 : ℤ) * (d3 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨not_le.mpr h3_124.1, not_lt.mpr (le_trans h'_det_ge h3_124.2)⟩] at h9
  have hdet5_val : (gramMatZ h').det = (d4 : ℤ) * det4 -
      (a33 * g34 * g34 + 2 * (a03 * g04 + a13 * g14 + a23 * g24) * g34 +
        (a00 * g04 * g04 + a11 * g14 * g14 + a22 * g24 * g24 +
          2 * (a01 * g04 * g14 + a02 * g04 * g24 + a12 * g14 * g24))) := by
    rw [hdet5_eq]; unfold detSym5Schur; rw [hadj]
  -- Discriminant check `bq^2 >= a33 * (cq - qLim)` follows from `det5 >= detMin` and `a33 > 0`:
  have hdisc_helper : ∀ (a b c qL x : ℤ), 0 < a → a * x * x + 2 * b * x + c ≤ qL → ¬ b * b < a * (c - qL) :=
    fun a b c qL x ha h => by nlinarith [sq_nonneg (a * x + b)]
  have hdisc_not : ¬ (a03 * g04 + a13 * g14 + a23 * g24) * (a03 * g04 + a13 * g14 + a23 * g24) <
      a33 * (a00 * g04 * g04 + a11 * g14 * g14 + a22 * g24 * g24 +
        2 * (a01 * g04 * g14 + a02 * g04 * g24 + a12 * g14 * g24) -
        ((d4 : ℤ) * det4 - (detMin : ℤ))) := by
    have hdet5_ge' : (detMin : ℤ) ≤ _ := hdet5_val ▸ h'_det_ge
    exact hdisc_helper a33 (a03 * g04 + a13 * g14 + a23 * g24)
      (a00 * g04 * g04 + a11 * g14 * g14 + a22 * g24 * g24 +
        2 * (a01 * g04 * g14 + a02 * g04 * g24 + a12 * g14 * g24))
      ((d4 : ℤ) * det4 - (detMin : ℤ)) g34 (by rw [ha33]; exact h3_012.1) (by linarith)
  simp only [hdisc_not, ↓reduceIte] at h9
  have h10 := allIntRange_spec h9 g34 (by omega) (by omega)
  clear h9
  have hdet5_not : ¬ ((d4 : ℤ) * det4 -
      (a33 * g34 * g34 + 2 * (a03 * g04 + a13 * g14 + a23 * g24) * g34 +
        (a00 * g04 * g04 + a11 * g14 * g14 + a22 * g24 * g24 +
          2 * (a01 * g04 * g14 + a02 * g04 * g24 + a12 * g14 * g24))) < (detMin : ℤ)) := by
    rw [← hdet5_val]; omega
  simp only [hdet5_not, ↓reduceIte] at h10
  have hc0_eq := cof4_of_skip_v6 h' 0; simp only [hd1', hd2', hd3', hd4'] at hc0_eq
  change _ = (adjSym4 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g12 g13 g14 g23 g24 g34).1 at hc0_eq
  have hc1_eq := cof4_of_skip_v6 h' 1; simp only [hd0', hd2', hd3', hd4'] at hc1_eq
  change _ = (adjSym4 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g02 g03 g04 g23 g24 g34).1 at hc1_eq
  have hc2_eq := cof4_of_skip_v6 h' 2; simp only [hd0', hd1', hd3', hd4'] at hc2_eq
  change _ = (adjSym4 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) (d4 : ℤ) g01 g03 g04 g13 g14 g34).1 at hc2_eq
  have hc3_eq := cof4_of_skip_v6 h' 3; simp only [hd0', hd1', hd2', hd4'] at hc3_eq
  change _ = (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g01 g02 g04 g12 g14 g24).1 at hc3_eq
  have hc0p := hcof_pos 0; have hc0l := hcof_le 0; rw [hc0_eq, h'_wt.1] at hc0l; rw [hc0_eq] at hc0p
  have hc1p := hcof_pos 1; have hc1l := hcof_le 1; rw [hc1_eq, h'_wt.2.1] at hc1l; rw [hc1_eq] at hc1p
  have hc2p := hcof_pos 2; have hc2l := hcof_le 2; rw [hc2_eq, h'_wt.2.2.1] at hc2l; rw [hc2_eq] at hc2p
  have hc3p := hcof_pos 3; have hc3l := hcof_le 3; rw [hc3_eq, h'_wt.2.2.2.1] at hc3l; rw [hc3_eq] at hc3p
  simp only [show ¬ ((decide ((adjSym4 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g12 g13 g14 g23 g24 g34).1 ≤ 0) ||
      decide ((adjSym4 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g12 g13 g14 g23 g24 g34).1 * (d0 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨not_le.mpr hc0p, not_lt.mpr (le_trans h'_det_ge hc0l)⟩] at h10
  simp only [show ¬ ((decide ((adjSym4 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g02 g03 g04 g23 g24 g34).1 ≤ 0) ||
      decide ((adjSym4 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g02 g03 g04 g23 g24 g34).1 * (d1 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨not_le.mpr hc1p, not_lt.mpr (le_trans h'_det_ge hc1l)⟩] at h10
  simp only [show ¬ ((decide ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) (d4 : ℤ) g01 g03 g04 g13 g14 g34).1 ≤ 0) ||
      decide ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) (d4 : ℤ) g01 g03 g04 g13 g14 g34).1 * (d2 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨not_le.mpr hc2p, not_lt.mpr (le_trans h'_det_ge hc2l)⟩] at h10
  simp only [show ¬ ((decide ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g01 g02 g04 g12 g14 g24).1 ≤ 0) ||
      decide ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g01 g02 g04 g12 g14 g24).1 * (d3 : ℤ) < (detMin : ℤ))) = true) by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨not_le.mpr hc3p, not_lt.mpr (le_trans h'_det_ge hc3l)⟩] at h10
  -- Cramer box bounds for `h'`:
  have hdet5_pos : 0 < (gramMatZ h').det := gramMatZ_det_pos_v6 h'_li
  have hK_box : ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
      x = ∑ i : Fin 5, c i • h' i ∧
      (c 0).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g12 g13 g14 g23 g24 g34).1.toNat / (gramMatZ h').det.toNat) ∧
      (c 1).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g02 g03 g04 g23 g24 g34).1.toNat / (gramMatZ h').det.toNat) ∧
      (c 2).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) (d4 : ℤ) g01 g03 g04 g13 g14 g34).1.toNat / (gramMatZ h').det.toNat) ∧
      (c 3).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g01 g02 g04 g12 g14 g24).1.toNat / (gramMatZ h').det.toNat) ∧
      (c 4).natAbs ≤ Nat.sqrt (7 * det4.toNat / (gramMatZ h').det.toNat) ∧
      (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
      (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0) := by
    intro x hxK hx7
    obtain ⟨c, hcx, hc0⟩ := h'_span_Z x (hK_sub hxK) hx7
    have hx_nsq : intNormSq (∑ i : Fin 5, c i • h' i) ≤ 7 := by
      rw [← hcx, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1]
      exact hx7
    have hcb : ∀ k : Fin 5, (c k).natAbs ≤
        Nat.sqrt (7 * (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det.toNat / (gramMatZ h').det.toNat) := fun k => by
      have hcr := gramMat_cramer_cofactor_bound h' c k
      rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at hcr
      have hcrN : (gramMatZ h').det.toNat * (c k).natAbs ^ 2 ≤
          (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det.toNat * 7 := by
        have h1 : (gramMatZ h').det * ((c k).natAbs : ℤ) ^ 2 ≤
            (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det * (intNormSq (∑ i : Fin 5, c i • h' i) : ℤ) := by
          have hZ : (gramMatZ h').det * (c k) ^ 2 ≤
              (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det * (intNormSq (∑ i : Fin 5, c i • h' i) : ℤ) := by
            exact_mod_cast hcr
          simpa [Int.natAbs_sq] using hZ
        have h2 : (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det * (intNormSq (∑ i : Fin 5, c i • h' i) : ℤ) ≤
            (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det * 7 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hx_nsq) (le_of_lt (hcof_pos k))
        have h3 : (gramMatZ h').det * ((c k).natAbs : ℤ) ^ 2 ≤ (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det * 7 :=
          le_trans h1 h2
        have h4 : ((gramMatZ h').det.toNat : ℤ) * ((c k).natAbs : ℤ) ^ 2 ≤
            ((gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det.toNat : ℤ) * 7 := by
          rw [Int.toNat_of_nonneg (le_of_lt hdet5_pos), Int.toNat_of_nonneg (le_of_lt (hcof_pos k))]; exact h3
        exact_mod_cast h4
      exact natAbs_le_sqrt_of_sq_mul_le (by omega) hcrN
    refine ⟨c, hcx, by simpa [hc0_eq] using hcb 0, by simpa [hc1_eq] using hcb 1,
      by simpa [hc2_eq] using hcb 2, by simpa [hc3_eq] using hcb 3, by simpa [hcof4_eq] using hcb 4,
      fun hx3 i hi => hc0 i (by have := (h'_jw3_iff i).not.mp (by omega); omega),
      fun hx5 i hi => hc0 i (by have := (h'_jw5_iff i).not.mp (by omega); omega)⟩
  rw [← hdet5_val] at h10
  by_cases horth3 : (d0 == 3 && d1 == 3 && d2 == 3 && g01 == 0 && g02 == 0 && g12 == 0) = true
  · simp only [horth3, ↓reduceIte] at h10
    simp only [Bool.and_eq_true, beq_iff_eq] at horth3
    obtain ⟨⟨⟨⟨⟨hd0e, hd1e⟩, hd2e⟩, hg01e⟩, hg02e⟩, hg12e⟩ := horth3
    exact checkBox5Orth3_sound hnOdd_odd hnOdd_ge7 hnOdd_le21 hdDen hδ_lo hδ_hi hv_pos hv_inj
      hO_le_nOdd h'_O h'_li h'_wt ⟨hd_ok.2.1, hd_ok.2.2.1, hd_ok.2.2.2.1, hd_ok.2.2.2.2.1⟩
      ⟨hd0e, hd1e, hd2e⟩ hg01e hg02e hg12e h'_jw3_le h'_jw3_iff h'_span_le3
      hK_sub hK_uniq hEpos_ge4 hEpos_cover hE_sum hdedup hK_box
      hcap_base hb3 hb5 hb7 habTail hmkTail h10
  · simp only [horth3, Bool.false_eq_true, ↓reduceIte] at h10
    exact checkBox5General_sound hnOdd_odd hnOdd_ge7 hnOdd_le21 hdDen hδ_lo hδ_hi hv_pos hv_inj
      hO_le_nOdd h'_O h'_li h'_wt ⟨hd_ok.2.1, hd_ok.2.2.1, hd_ok.2.2.2.1, hd_ok.2.2.2.2.1⟩
      h'_jw3_le h'_jw3_iff h'_span_le3
      hK_sub hK_uniq h'_K_h hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup hK_box
      hcap_base hb3 hb5 hb7 habTail hmkTail h10

/-- `SpecConeV6` `5×5` Gram anchor supporting `jw5 ≤ 5` and `orth3` `m6 = 4`. -/
structure G5AnchorV6 where
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ
  d4 : ℕ
  detMin : ℕ
  b3 : ℕ
  b5 : ℕ
  b7 : ℕ
  abTail : ℕ
  mkTail : ℕ

def G5AnchorV6.ok (dNum dDen : ℕ) (A : G5AnchorV6) : Bool :=
  exactGram5V6Core dNum dDen A.d0 A.d1 A.d2 A.d3 A.d4 A.detMin A.b3 A.b5 A.b7 A.abTail A.mkTail

def g5V6Dom (a T dNum dDen : ℕ) (A : G5AnchorV6) (s : List ℕ) : Bool :=
  decide (5 ≤ s.length) &&
  (s.getD 0 0 == A.d0) && (s.getD 1 0 == A.d1) && (s.getD 2 0 == A.d2) &&
  (s.getD 3 0 == A.d3) && (s.getD 4 0 == A.d4) &&
  decide (7 < s.getD 5 99) &&
  decide (7 ≤ a - 1 + a % 2) && decide (a - 1 + a % 2 ≤ 21) &&
  decide (s.prod ≤ 4 * T) &&
  decide (A.detMin * (s.drop 5).prod ≤ T + 1) &&
  decide (cumKBound a s 3 ≤ A.b3) && decide (cumKBound a s 5 ≤ A.b5) && decide (cumKBound a s 7 ≤ A.b7) &&
  decide (abTail21Of (a - 1 + a % 2) dNum dDen (cumKBound a s) ≤ A.abTail) &&
  decide (mkTail21Of (a - 1 + a % 2) (cumKBound a s) ≤ A.mkTail)

def g5V6Any (a T dNum dDen : ℕ) (anchors : List G5AnchorV6) (s : List ℕ) : Bool :=
  anchors.any fun A => g5V6Dom a T dNum dDen A s

set_option maxHeartbeats 800000 in
theorem g5V6Dom_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {A : G5AnchorV6}
    (hA : A.ok dNum dDen = true) {s : List ℕ} (hs : g5V6Dom a T dNum dDen A s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  unfold g5V6Dom at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, hs5⟩, hn7⟩, hn21⟩, hp4⟩, hdetm⟩, hb3⟩, hb5⟩, hb7⟩,
    hab⟩, hmk⟩ := hs
  refine ⟨hp4, ?_⟩
  intro r v δ h hδ hδhi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hs_eq hcoefZ hdetT _
  classical
  subst hs_eq
  have hlenr : 5 ≤ r := by simpa using hlen
  let h5 : Fin 5 → Fin a → ℤ := fun i => h ⟨i.1, by omega⟩
  have hh5_O : ∀ i : Fin 5, h5 i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := fun i => hh_O _
  have hh5_li : LinearIndependent ℚ (fun i => vecQ (h5 i)) :=
    hh_li.comp (fun i : Fin 5 => (⟨i.1, by omega⟩ : Fin r))
      (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
  have hgw : ∀ (i : ℕ) (hi : i < r) (d : ℕ),
      (List.ofFn fun k : Fin r => l1Weight (h k)).getD i d = l1Weight (h ⟨i, hi⟩) :=
    fun i hi d => ofFn_getD_eq _ i d hi
  have hh5_wt : l1Weight (h5 0) = A.d0 ∧ l1Weight (h5 1) = A.d1 ∧ l1Weight (h5 2) = A.d2 ∧
      l1Weight (h5 3) = A.d3 ∧ l1Weight (h5 4) = A.d4 :=
    ⟨by show l1Weight (h ⟨0, by omega⟩) = A.d0; rw [← h0, hgw 0 (by omega)],
     by show l1Weight (h ⟨1, by omega⟩) = A.d1; rw [← h1, hgw 1 (by omega)],
     by show l1Weight (h ⟨2, by omega⟩) = A.d2; rw [← h2, hgw 2 (by omega)],
     by show l1Weight (h ⟨3, by omega⟩) = A.d3; rw [← h3, hgw 3 (by omega)],
     by show l1Weight (h ⟨4, by omega⟩) = A.d4; rw [← h4, hgw 4 (by omega)]⟩
  have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (l1Weight (h k) : ℝ) := fun k => by
    rw [normSq_vecR_eq_intNormSq,
      intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1]
  have hfisch := gramMat_det_le_prefix_mul_suffix hlenr (fun k => vecR (h k))
  simp only [hnorm] at hfisch
  have htail : (∏ k ∈ Finset.univ.filter (fun k : Fin r => 5 ≤ k.1), (l1Weight (h k) : ℝ)) =
      ((((List.ofFn fun k : Fin r => l1Weight (h k)).drop 5).prod : ℕ) : ℝ) := by
    rw [← prod_filter_ge_eq_drop (fun k : Fin r => l1Weight (h k)) 5, Nat.cast_prod]
  rw [htail] at hfisch
  have hpre : (gramMat (fun k : Fin 5 => vecR (h ⟨k.1, by omega⟩))).det = ((gramMatZ h5).det : ℝ) :=
    gramMat_det_eq_int_cast h5
  rw [hpre] at hfisch
  set ptail := ((List.ofFn fun k : Fin r => l1Weight (h k)).drop 5).prod with hptail
  have hT_lt : (T : ℤ) < (gramMatZ h5).det * (ptail : ℤ) := by
    have hR : (T : ℝ) < ((gramMatZ h5).det : ℝ) * (ptail : ℝ) := lt_of_lt_of_le hdetT hfisch
    exact_mod_cast hR
  have hdet_ge : (A.detMin : ℤ) ≤ (gramMatZ h5).det := by
    have hdm : (A.detMin : ℤ) * (ptail : ℤ) ≤ (T : ℤ) + 1 := by exact_mod_cast hdetm
    have hpt_pos : (0 : ℤ) < (ptail : ℤ) := by
      by_contra hle
      have h0' : (ptail : ℤ) = 0 := le_antisymm (not_lt.mp hle) (Int.natCast_nonneg _)
      rw [h0', mul_zero] at hT_lt; exact absurd hT_lt (not_lt.mpr (Int.natCast_nonneg _))
    by_contra hlt; push Not at hlt
    have := mul_le_mul_of_nonneg_right (show (gramMatZ h5).det + 1 ≤ (A.detMin : ℤ) by omega) (le_of_lt hpt_pos)
    linarith
  have hspan5 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 7 →
      ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h5 i ∧
        (∀ i : Fin 5, l1Weight x < l1Weight (h5 i) → c i = 0) := by
    intro x hxO hx7
    obtain ⟨c, hcx, hc0⟩ := hcoefZ x hxO
    have hbig : ∀ k : Fin r, 5 ≤ k.1 → c k = 0 := fun k hk => hc0 k (by
      have hm := hh_mono ⟨5, by omega⟩ k (Fin.mk_le_mk.mpr hk)
      have h5w : 7 < l1Weight (h ⟨5, by omega⟩) := by rw [← hgw 5 (by omega) 99]; exact hs5
      omega)
    refine ⟨fun i => c ⟨i.1, by omega⟩, ?_, fun i hi => hc0 _ hi⟩
    rw [hcx, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < 5)]
    have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < 5), c k • h k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hbig k (by have := (Finset.mem_filter.mp hk).2; omega), zero_smul]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 5))
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, Epos, hK_sub, hK_uniq, hO_supp, _, hEpos_anti, hEpos_cover, hEpos_ge4, hE_sum, hdedup⟩ :=
    universal_support_dedup_exact_mk hv_pos hv_inj hδ0
  have hK_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h5 i) := fun i => by
    obtain ⟨y, hyK, hys⟩ := Finset.mem_image.mp (hO_supp (h5 i) (hh5_O i)); exact ⟨y, hyK, hys⟩
  have hO_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ a - 1 + a % 2 :=
    fun x hx => by
      have hx_odd := (Finset.mem_filter.mp hx).2
      have hle_a : l1Weight x ≤ a := by
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1)]
        exact le_trans (Finset.card_le_univ _) (by simp)
      have hne : a % 2 = 0 → l1Weight x ≠ a := fun ha heq => by obtain ⟨m, hm⟩ := hx_odd; omega
      by_cases ha : a % 2 = 0
      · have := hne ha; omega
      · omega
  have hnOdd_odd : Odd (a - 1 + a % 2) := ⟨(a - 1 + a % 2) / 2, by omega⟩
  have hcap : ∀ w, Odd w → 3 ≤ w → w ≤ a - 1 + a % 2 →
      (K.filter fun x => l1Weight x ≤ w).card ≤ cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)) w :=
    fun w _ _ _ => card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniq w
  have hsound := exactGram5V6Core_sound hnOdd_odd hn7 hn21 hdDen hδ hδhi hv_pos hv_inj hO_le hh5_O hh5_li hh5_wt
    hdet_ge hK_sub hK_uniq hK_h hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup hspan5 hcap
    (le_trans (hcap 3 ⟨1, rfl⟩ le_rfl (by omega)) hb3)
    (le_trans (hcap 5 ⟨2, rfl⟩ (by omega) (by omega)) hb5)
    (le_trans (hcap 7 ⟨3, rfl⟩ (by omega) hn7) hb7) hab hmk hA
  linarith

theorem g5V6Any_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {anchors : List G5AnchorV6}
    (hA : ∀ A ∈ anchors, A.ok dNum dDen = true) {s : List ℕ} (hs : g5V6Any a T dNum dDen anchors s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  obtain ⟨A, hAmem, hdom⟩ := List.any_eq_true.mp hs
  exact g5V6Dom_refuted hdDen (hA A hAmem) hdom

/-! ### `G4AnchorV6`: Pre-certified `4×4` Gram Anchors (Reusing `checkMat4_sound`) -/

/-- `SpecConeV6` `4×4` Gram anchor parametrized by prefix `(d0..d3)`, determinant floor
`detMin`, odd weight ceiling `nOdd`, evaluation ceiling `wEvalMax`, and cumulative `K`-cap table `mTab`. -/
structure G4AnchorV6 where
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ
  detMin : ℕ
  nOdd : ℕ
  wEvalMax : ℕ
  mTab : List ℕ

def G4AnchorV6.mFn (A : G4AnchorV6) (w : ℕ) : ℕ :=
  A.mTab.getD ((w - 3) / 2) (A.mTab.getD 9 0)

def G4AnchorV6.jwFn (A : G4AnchorV6) (w : ℕ) : ℕ :=
  ([A.d0, A.d1, A.d2, A.d3].filter (· ≤ w)).length

def G4AnchorV6.ok (dNum dDen : ℕ) (A : G4AnchorV6) : Bool :=
  if A.d2 > 7 || A.d3 > 7 || A.d0 < 3 || A.d0 > A.d1 || A.d1 > A.d2 || A.d2 > A.d3 ||
     A.d0 * A.d1 * A.d2 * A.d3 > 1225 || A.nOdd < 7 || A.nOdd > 21 || A.nOdd % 2 == 0 ||
     A.wEvalMax == 0 || A.detMin == 0 then false
  else if A.detMin > A.d0 * A.d1 * A.d2 * A.d3 then true
  else
    let b01 := bndOf A.d0 A.d1; let b02 := bndOf A.d0 A.d2; let b03 := bndOf A.d0 A.d3
    let b12 := bndOf A.d1 A.d2; let b13 := bndOf A.d1 A.d3; let b23 := bndOf A.d2 A.d3
    allNatRange 0 (b01 + 1) fun g01 =>
      if (A.d0 : ℤ) * A.d1 - (g01 : ℤ) * g01 ≤ 0 then true
      else
        allNatRange 0 (b02 + 1) fun g02 =>
          let lo12 : ℤ := if g01 = 0 then 0 else -(b12 : ℤ)
          let cnt12 : ℕ := if g01 = 0 then b12 + 1 else 2 * b12 + 1
          RelationCapsSpecConeV5.allIntRange lo12 cnt12 fun g12 =>
            let c33 := detSym3 A.d0 A.d1 A.d2 g01 g02 g12
            if c33 ≤ 0 || c33 * (A.d3 : ℤ) < (A.detMin : ℤ) then true
            else
              let lo03 : ℕ := if A.d2 = A.d3 then g02 else 0
              allNatRange lo03 (b03 + 1 - lo03) fun g03 =>
                RelationCapsSpecConeV5.allIntRange (-(b13 : ℤ)) (2 * b13 + 1) fun g13 =>
                  let c22 := detSym3 A.d0 A.d1 A.d3 g01 g03 g13
                  if c22 ≤ 0 || c22 * (A.d2 : ℤ) < (A.detMin : ℤ) then true
                  else
                    RelationCapsSpecConeV5.allIntRange (-(b23 : ℤ)) (2 * b23 + 1) fun g23 =>
                      checkMat4 A.nOdd dNum dDen A.d0 A.d1 A.d2 A.d3 A.detMin A.wEvalMax A.jwFn A.mFn
                        (g01 : ℤ) (g02 : ℤ) (g03 : ℤ) g12 g13 g23

def g4V6Dom (a T : ℕ) (A : G4AnchorV6) (s : List ℕ) : Bool :=
  let nOddA := a - 1 + a % 2
  decide (4 ≤ s.length) &&
  (s.getD 0 0 == A.d0) && (s.getD 1 0 == A.d1) && (s.getD 2 0 == A.d2) && (s.getD 3 0 == A.d3) &&
  decide (A.wEvalMax < s.getD 4 99) &&
  decide (3 ≤ a) && decide (nOddA ≤ A.nOdd) &&
  decide (s.prod ≤ 4 * T) &&
  decide (0 < (s.drop 4).prod) && decide (A.detMin ≤ T / (s.drop 4).prod + 1) &&
  ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21].all fun w => decide (cumKBound a s (min w nOddA) ≤ A.mFn w))

def g4V6Any (a T : ℕ) (anchors : List G4AnchorV6) (s : List ℕ) : Bool :=
  anchors.any (fun A => g4V6Dom a T A s)

set_option maxHeartbeats 1200000 in
theorem g4V6Dom_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {A : G4AnchorV6}
    (hA : A.ok dNum dDen = true) {s : List ℕ} (hdom : g4V6Dom a T A s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  unfold g4V6Dom at hdom
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hdom
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, h0⟩, h1⟩, h2⟩, h3⟩, hs4⟩, ha3⟩, hnLe⟩, hp4⟩, _hptPos⟩, hdetm⟩, hmAll⟩ := hdom
  unfold G4AnchorV6.ok at hA
  by_cases hbad : (decide (A.d2 > 7) || decide (A.d3 > 7) || decide (A.d0 < 3) || decide (A.d0 > A.d1) ||
      decide (A.d1 > A.d2) || decide (A.d2 > A.d3) || decide (A.d0 * A.d1 * A.d2 * A.d3 > 1225) ||
      decide (A.nOdd < 7) || decide (A.nOdd > 21) || (A.nOdd % 2 == 0) ||
      (A.wEvalMax == 0) || (A.detMin == 0)) = true
  · simp [hbad] at hA
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hA
  have hbad' : A.d2 ≤ 7 ∧ A.d3 ≤ 7 ∧ 3 ≤ A.d0 ∧ A.d0 ≤ A.d1 ∧ A.d1 ≤ A.d2 ∧ A.d2 ≤ A.d3 ∧
      A.d0 * A.d1 * A.d2 * A.d3 ≤ 1225 ∧ 7 ≤ A.nOdd ∧ A.nOdd ≤ 21 ∧ A.nOdd % 2 = 1 ∧
      0 < A.wEvalMax ∧ 0 < A.detMin := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbad; omega
  refine ⟨hp4, ?_⟩
  intro r v δ h hδ hδhi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hs_eq hcoefZ hdetT _
  classical
  subst hs_eq
  have hlenr : 4 ≤ r := by simpa using hlen
  let h4 : Fin 4 → Fin a → ℤ := fun i => h ⟨i.1, by omega⟩
  have hh4_O : ∀ i : Fin 4, h4 i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := fun i => hh_O _
  have hh4_li : LinearIndependent ℚ (fun i => vecQ (h4 i)) :=
    hh_li.comp (fun i : Fin 4 => (⟨i.1, by omega⟩ : Fin r))
      (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
  have hh4_wt : l1Weight (h4 0) = A.d0 ∧ l1Weight (h4 1) = A.d1 ∧ l1Weight (h4 2) = A.d2 ∧ l1Weight (h4 3) = A.d3 :=
    ⟨by show l1Weight (h ⟨0, by omega⟩) = A.d0; rw [← ofFn_getD_eq (fun k : Fin r => l1Weight (h k)) 0 0 (by omega)]; exact h0,
     by show l1Weight (h ⟨1, by omega⟩) = A.d1; rw [← ofFn_getD_eq (fun k : Fin r => l1Weight (h k)) 1 0 (by omega)]; exact h1,
     by show l1Weight (h ⟨2, by omega⟩) = A.d2; rw [← ofFn_getD_eq (fun k : Fin r => l1Weight (h k)) 2 0 (by omega)]; exact h2,
     by show l1Weight (h ⟨3, by omega⟩) = A.d3; rw [← ofFn_getD_eq (fun k : Fin r => l1Weight (h k)) 3 0 (by omega)]; exact h3⟩
  -- Fischer bound: `(A.detMin : ℤ) ≤ (gramMatZ h4).det`
  have hdet_ge : (A.detMin : ℤ) ≤ (gramMatZ h4).det := by
    have hdiv : ((T / ((List.ofFn fun k : Fin r => l1Weight (h k)).drop 4).prod + 1 : ℕ) : ℤ) ≤ (gramMatZ h4).det :=
      prefix_det_ge_of_div hlenr hh_O hdetT
    have hleZ : (A.detMin : ℤ) ≤ ((T / ((List.ofFn fun k : Fin r => l1Weight (h k)).drop 4).prod + 1 : ℕ) : ℤ) := by
      exact_mod_cast hdetm
    exact le_trans hleZ hdiv
  by_cases hdet_big : A.detMin > A.d0 * A.d1 * A.d2 * A.d3
  · have hhad := gramMat_det_le_prod_normSq (fun i : Fin 4 => vecR (h4 i))
    rw [gramMat_det_eq_int_cast h4, Fin.prod_univ_four] at hhad
    have hn : ∀ i : Fin 4, normSq (vecR (h4 i)) = (l1Weight (h4 i) : ℝ) := fun i => by
      rw [normSq_vecR_eq_intNormSq,
        intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh4_O i)).1).1]
    simp only [hn, hh4_wt.1, hh4_wt.2.1, hh4_wt.2.2.1, hh4_wt.2.2.2] at hhad
    have hhadZ : (gramMatZ h4).det ≤ (A.d0 : ℤ) * A.d1 * A.d2 * A.d3 := by exact_mod_cast hhad
    have : (A.detMin : ℤ) > (A.d0 : ℤ) * A.d1 * A.d2 * A.d3 := by exact_mod_cast hdet_big
    omega
  simp only [hdet_big, ↓reduceIte] at hA
  obtain ⟨sg, σ, hsg, hσ_wt, _, hg01, hg02, hg03, hg12_0, hg23_ord⟩ := exists_norm_fin4 h4
  let h' : Fin 4 → Fin a → ℤ := signPermBasis h4 sg σ
  obtain ⟨hh'_O, hh'_wt, hh'_li, hh'_det, _, _⟩ := signPermBasis_props hh4_O hh4_li sg hsg σ hσ_wt
  have hh'_wt4 : l1Weight (h' 0) = A.d0 ∧ l1Weight (h' 1) = A.d1 ∧ l1Weight (h' 2) = A.d2 ∧ l1Weight (h' 3) = A.d3 :=
    ⟨(hh'_wt 0).trans hh4_wt.1, (hh'_wt 1).trans hh4_wt.2.1, (hh'_wt 2).trans hh4_wt.2.2.1, (hh'_wt 3).trans hh4_wt.2.2.2⟩
  set g01 := dotZ (h' 0) (h' 1); set g02 := dotZ (h' 0) (h' 2); set g03 := dotZ (h' 0) (h' 3)
  set g12 := dotZ (h' 1) (h' 2); set g13 := dotZ (h' 1) (h' 3); set g23 := dotZ (h' 2) (h' 3)
  have hbnd : ∀ i j : Fin 4, i ≠ j → (dotZ (h' i) (h' j)).natAbs ≤ bndOf (l1Weight (h' i)) (l1Weight (h' j)) := fun i j hij => by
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
    unfold bndOf; exact hb
  have hb01 : g01.natAbs ≤ bndOf A.d0 A.d1 := by simpa [g01, hh'_wt4.1, hh'_wt4.2.1] using hbnd 0 1 (by decide)
  have hb02 : g02.natAbs ≤ bndOf A.d0 A.d2 := by simpa [g02, hh'_wt4.1, hh'_wt4.2.2.1] using hbnd 0 2 (by decide)
  have hb03 : g03.natAbs ≤ bndOf A.d0 A.d3 := by simpa [g03, hh'_wt4.1, hh'_wt4.2.2.2] using hbnd 0 3 (by decide)
  have hb12 : g12.natAbs ≤ bndOf A.d1 A.d2 := by simpa [g12, hh'_wt4.2.1, hh'_wt4.2.2.1] using hbnd 1 2 (by decide)
  have hb13 : g13.natAbs ≤ bndOf A.d1 A.d3 := by simpa [g13, hh'_wt4.2.1, hh'_wt4.2.2.2] using hbnd 1 3 (by decide)
  have hb23 : g23.natAbs ≤ bndOf A.d2 A.d3 := by simpa [g23, hh'_wt4.2.2.1, hh'_wt4.2.2.2] using hbnd 2 3 (by decide)
  obtain ⟨_, _, hc22, hc33, _⟩ := cofactors4_props hh'_O hh'_wt4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (hh'_det ▸ hdet_ge) hbad'.2.2.2.2.2.2.2.2.2.2.2
  change 0 < detSym3 A.d0 A.d1 A.d3 g01 g03 g13 ∧ (A.detMin : ℤ) ≤ detSym3 A.d0 A.d1 A.d3 g01 g03 g13 * A.d2 at hc22
  change 0 < detSym3 A.d0 A.d1 A.d2 g01 g02 g12 ∧ (A.detMin : ℤ) ≤ detSym3 A.d0 A.d1 A.d2 g01 g02 g12 * A.d3 at hc33
  have h2x2_pos : (0 : ℤ) < (A.d0 : ℤ) * A.d1 - g01 * g01 := by
    let h3' : Fin 3 → Fin a → ℤ := fun j => h' ⟨j.1, by omega⟩
    have h1 := gramMat_det_le_cofactor_mul_diag h3' 2
    rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at h1
    have hns2 : intNormSq (h3' 2) = A.d2 := by
      change intNormSq (h' 2) = A.d2
      rw [intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh'_O 2)).1).1, hh'_wt4.2.2.1]
    have h1Z : (gramMatZ h3').det ≤ (gramMatZ (fun j : Fin 2 => h3' (skipFin 2 j))).det * (A.d2 : ℤ) := by
      rw [hns2] at h1; exact_mod_cast h1
    have hd0' : dotZ (h' 0) (h' 0) = A.d0 := by
      rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh'_O 0)).1).1, hh'_wt4.1]
    have hd1' : dotZ (h' 1) (h' 1) = A.d1 := by
      rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh'_O 1)).1).1, hh'_wt4.2.1]
    have hd2' : dotZ (h' 2) (h' 2) = A.d2 := by
      rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh'_O 2)).1).1, hh'_wt4.2.2.1]
    have hsym10 : dotZ (h' 1) (h' 0) = g01 := by unfold g01 dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    have hdet3 : (gramMatZ h3').det = detSym3 A.d0 A.d1 A.d2 g01 g02 g12 := by
      rw [gramMatZ_det_fin3]; simp [h3', hd0', hd1', hd2', g01, g02, g12]
    have hdet2 : (gramMatZ (fun j : Fin 2 => h3' (skipFin 2 j))).det = (A.d0 : ℤ) * A.d1 - g01 * g01 := by
      rw [Matrix.det_fin_two]; simp [gramMatZ, h3', skipFin, hd0', hd1', g01, hsym10]
    rw [hdet3, hdet2] at h1Z
    have hd2_pos : (0 : ℤ) < A.d2 := by omega
    nlinarith [hc33.1]
  have hg01_eq : (g01.toNat : ℤ) = g01 := Int.toNat_of_nonneg hg01
  have hg02_eq : (g02.toNat : ℤ) = g02 := Int.toNat_of_nonneg hg02
  have hg03_eq : (g03.toNat : ℤ) = g03 := Int.toNat_of_nonneg hg03
  have h1' := allNatRange_spec hA g01.toNat (Nat.zero_le _) (by omega)
  rw [hg01_eq] at h1'
  have hf2 : ¬ ((A.d0 : ℤ) * A.d1 - g01 * g01 ≤ 0) := by omega
  simp only [hf2, ↓reduceIte] at h1'
  have h2' := allNatRange_spec h1' g02.toNat (Nat.zero_le _) (by omega)
  have h3' := RelationCapsSpecConeV5.allIntRange_spec h2' g12
    (by by_cases h0 : g01.toNat = 0
        · simp only [h0, ↓reduceIte]; exact hg12_0 (by omega)
        · simp only [h0, ↓reduceIte]; omega)
    (by by_cases h0 : g01.toNat = 0 <;> simp only [h0, ↓reduceIte] <;> omega)
  rw [hg02_eq] at h3'
  have hf33 : (decide (detSym3 A.d0 A.d1 A.d2 g01 g02 g12 ≤ 0) || decide (detSym3 A.d0 A.d1 A.d2 g01 g02 g12 * A.d3 < A.detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf33, Bool.false_eq_true, ↓reduceIte] at h3'
  have hlo03 : (if A.d2 = A.d3 then g02.toNat else 0) ≤ g03.toNat := by
    split_ifs with h23
    · have := hg23_ord (by rw [hh4_wt.2.2.1, hh4_wt.2.2.2, h23]); omega
    · exact Nat.zero_le _
  have h4' := allNatRange_spec h3' g03.toNat hlo03 (by omega)
  have h5' := RelationCapsSpecConeV5.allIntRange_spec h4' g13 (by omega) (by omega)
  rw [hg03_eq] at h5'
  have hf22 : (decide (detSym3 A.d0 A.d1 A.d3 g01 g03 g13 ≤ 0) || decide (detSym3 A.d0 A.d1 A.d3 g01 g03 g13 * A.d2 < A.detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf22, Bool.false_eq_true, ↓reduceIte] at h5'
  have h6_chk := RelationCapsSpecConeV5.allIntRange_spec h5' g23 (by omega) (by omega)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, Epos, hK_sub, hK_uniqV, hO_supp, _, hEpos_anti, hEpos_cover, hEpos_ge4, hE_sum, hdedup⟩ :=
    universal_support_dedup_exact_mk hv_pos hv_inj hδ0
  have ⟨_, _, hO_le_a⟩ := nOdd_props (v := v) ha3
  have hO_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ A.nOdd :=
    fun x hx => le_trans (hO_le_a x hx) hnLe
  have hnOdd_odd : Odd A.nOdd := ⟨A.nOdd / 2, by omega⟩
  have hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y := fun x hx y hy hsp => by
    apply hK_uniqV x hx y hy; funext t
    have hxt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx)).1).1 t
    have hyt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hy)).1).1 t
    have ht : x t ≠ 0 ↔ y t ≠ 0 := by have := Finset.ext_iff.mp hsp t; simpa [supp] using this
    unfold suppVec; clear * - hxt hyt ht; rcases hxt with a|a|a <;> rcases hyt with b|b|b <;> simp_all
  have hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ A.nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ A.mFn w := by
    intro w ho h3 hle
    have hsub : (K.filter fun x => l1Weight x ≤ w) ⊆ (K.filter fun x => l1Weight x ≤ min w (a - 1 + a % 2)) :=
      fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        le_min (Finset.mem_filter.mp hx).2 (hO_le_a x (hK_sub (Finset.mem_filter.mp hx).1))⟩
    have hcu := card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniqV (min w (a - 1 + a % 2))
    have hw_mem : w ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21] : List ℕ) := by
      obtain ⟨m, hm⟩ := ho
      have : w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 9 ∨ w = 11 ∨ w = 13 ∨ w = 15 ∨ w = 17 ∨ w = 19 ∨ w = 21 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    exact le_trans (Finset.card_le_card hsub) (le_trans hcu (hmAll w hw_mem))
  -- For `w ≤ A.wEvalMax`, `A.jwFn w` equals the number of basis vectors of weight `≤ w` (since `s[4] > A.wEvalMax`).
  have hjw_gt4 : ∀ k : Fin r, 4 ≤ k.1 → A.wEvalMax < l1Weight (h k) := fun k hk => by
    have h4lt : 4 < r := by omega
    have hs4_eq : l1Weight (h ⟨4, h4lt⟩) = (List.ofFn fun j : Fin r => l1Weight (h j)).getD 4 99 :=
      (ofFn_getD_eq (fun j : Fin r => l1Weight (h j)) 4 99 h4lt).symm
    have hmono := hh_mono ⟨4, h4lt⟩ k (Fin.mk_le_mk.mpr hk)
    omega
  have hjw_eq : ∀ w, A.jwFn w = (Finset.univ.filter fun j : Fin 4 => l1Weight (h4 j) ≤ w).card := fun w => by
    unfold G4AnchorV6.jwFn
    rw [← hh4_wt.1, ← hh4_wt.2.1, ← hh4_wt.2.2.1, ← hh4_wt.2.2.2]
    have : [l1Weight (h4 0), l1Weight (h4 1), l1Weight (h4 2), l1Weight (h4 3)] =
        List.ofFn (fun j : Fin 4 => l1Weight (h4 j)) := by simp [List.ofFn_succ]
    rw [this, ← List.countP_eq_length_filter, List.countP_ofFn, Finset.card_filter]
    simp [decide_eq_true_eq]
  have hjw_zero : ∀ w, A.jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0 := fun w hj0 => by
    have hw_lt : w < l1Weight (h ⟨0, by omega⟩) := by
      by_contra hle; push Not at hle
      rw [hjw_eq] at hj0
      have hmem : (0 : Fin 4) ∈ Finset.univ.filter (fun j : Fin 4 => l1Weight (h4 j) ≤ w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      exact absurd (Finset.card_pos.mpr ⟨0, hmem⟩) (by omega)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hxK hxw
    have hg0 := hh_greedy ⟨0, by omega⟩ x (hK_sub hxK) (by
      simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
      intro hx0
      have hx0' : x = 0 := funext fun t => Int.cast_eq_zero.mp (congrFun hx0 t)
      have hodd := (Finset.mem_filter.mp (hK_sub hxK)).2
      rw [hx0', l1Weight_zero] at hodd; exact Nat.not_odd_zero hodd)
    omega
  have hσ_pres : ∀ w (i : Fin 4), A.jwFn w ≤ i.1 → w < l1Weight (h4 (σ i)) := by
    intro w i hi
    rw [hσ_wt i]
    by_contra hle; push Not at hle
    have hcnt : i.1 + 1 ≤ A.jwFn w := by
      rw [hjw_eq]
      have hsub : (Finset.univ.filter fun j : Fin 4 => j.1 ≤ i.1) ⊆
          (Finset.univ.filter fun j : Fin 4 => l1Weight (h4 j) ≤ w) := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, le_trans (hh_mono ⟨j.1, by omega⟩ ⟨i.1, by omega⟩ (Fin.mk_le_mk.mpr hj.2)) hle⟩
      calc i.1 + 1 = (Finset.univ.filter fun j : Fin 4 => j.1 ≤ i.1).card := by
            rw [show (Finset.univ.filter fun j : Fin 4 => j.1 ≤ i.1) = Finset.Iic i from Finset.ext fun j => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def], Fin.card_Iic]
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hspan_jw4 : ∀ w, 1 ≤ A.jwFn w → A.jwFn w ≤ 4 → w ≤ A.wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec4, x = linComb4 h' c ∧
          (A.jwFn w < 4 → c.2.2.2 = 0) ∧ (A.jwFn w < 3 → c.2.2.1 = 0) ∧ (A.jwFn w < 2 → c.2.1 = 0) := by
    intro w _ _ hww x hxK hxw
    obtain ⟨cr, hcr, hcr0⟩ := hcoefZ x (hK_sub hxK)
    have hcr_zero : ∀ k : Fin r, 4 ≤ k.1 → cr k = 0 := fun k hk => hcr0 k (by have := hjw_gt4 k hk; omega)
    let c : Vec4 := (sg 0 * cr ⟨(σ 0).1, by omega⟩, sg 1 * cr ⟨(σ 1).1, by omega⟩,
                     sg 2 * cr ⟨(σ 2).1, by omega⟩, sg 3 * cr ⟨(σ 3).1, by omega⟩)
    refine ⟨c, ?_,
      fun hlt4 => by
        have hgt := hσ_pres w 3 (show A.jwFn w ≤ 3 by omega)
        have h30 := hcr0 ⟨(σ 3).1, by omega⟩ (by show l1Weight x < l1Weight (h4 (σ 3)); omega)
        simp [c, h30],
      fun hlt3 => by
        have hgt := hσ_pres w 2 (show A.jwFn w ≤ 2 by omega)
        have h20 := hcr0 ⟨(σ 2).1, by omega⟩ (by show l1Weight x < l1Weight (h4 (σ 2)); omega)
        simp [c, h20],
      fun hlt2 => by
        have hgt := hσ_pres w 1 (show A.jwFn w ≤ 1 by omega)
        have h10 := hcr0 ⟨(σ 1).1, by omega⟩ (by show l1Weight x < l1Weight (h4 (σ 1)); omega)
        simp [c, h10]⟩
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
  have hgreedy4 : ∀ c : Vec4, linComb4 h' c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      l1Weight (linComb4 h' c) = 3 →
        (c.2.2.2 ≠ 0 → A.d3 ≤ 3) ∧ (c.2.2.1 ≠ 0 → A.d2 ≤ 3) ∧ (c.2.1 ≠ 0 → A.d1 ≤ 3) ∧ A.d0 ≤ 3 := by
    intro c hcO hwt3
    obtain ⟨cr, hcr, hcr0⟩ := hcoefZ (linComb4 h' c) hcO
    have hcomb : ∑ k : Fin r,
        ((cr k : ℚ) - if hk : k.1 < 4 then (vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) : ℚ) else 0) •
          vecQ (h k) = 0 := by
      funext t; have ht := congrFun hcr t
      have hlc : linComb4 h' c t = ∑ k : Fin r,
          (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < 4)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < 4),
            (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        have hbij2 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < 4),
            (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t =
            ∑ i : Fin 4, (vec4ToFn c (σ.symm i) * sg (σ.symm i)) * h4 i t :=
          Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 4))
            (fun _ _ => Finset.mem_univ _) (fun x _ y _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2, h4])
        rw [hbij2, ← Equiv.sum_comp σ (fun i : Fin 4 => (vec4ToFn c (σ.symm i) * sg (σ.symm i)) * h4 i t)]
        simp [linComb4, h', signPermBasis, Fin.sum_univ_four, mul_assoc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht ⊢
      have htQ : (∑ k : Fin r, (cr k : ℚ) * (h k t : ℚ)) =
          ∑ k : Fin r, (if hk : k.1 < 4 then (vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) : ℚ) else 0) * (h k t : ℚ) := by
        have h1 : (∑ k : Fin r, cr k * h k t) =
            ∑ k : Fin r, (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t :=
          ht.symm.trans hlc
        have h2 : ((∑ k : Fin r, cr k * h k t : ℤ) : ℚ) =
            ((∑ k : Fin r, (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t : ℤ) : ℚ) := by
          exact_mod_cast h1
        push_cast at h2
        convert h2 using 2 with k
        split_ifs <;> push_cast <;> rfl
      calc ∑ k : Fin r, ((cr k : ℚ) - if hk : k.1 < 4 then (vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) : ℚ) else 0) * (h k t : ℚ)
          = (∑ k : Fin r, (cr k : ℚ) * (h k t : ℚ)) -
            (∑ k : Fin r, (if hk : k.1 < 4 then (vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) : ℚ) else 0) * (h k t : ℚ)) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := sub_eq_zero.mpr htQ
    have hceq : ∀ i : Fin 4, cr ⟨(σ i).1, by omega⟩ = vec4ToFn c i * sg i := fun i => by
      have hz := Fintype.linearIndependent_iff.mp hh_li _ hcomb ⟨(σ i).1, by omega⟩
      simp only [(σ i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at hz
      have hq : (cr ⟨(σ i).1, by omega⟩ : ℚ) = ((vec4ToFn c i * sg i : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective hq
    have hd0_le : A.d0 ≤ 3 := by
      have hg0 := hh_greedy ⟨0, by omega⟩ (linComb4 h' c) hcO (by
        simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
        intro h0
        have : linComb4 h' c = 0 := funext fun t => Int.cast_eq_zero.mp (congrFun h0 t)
        rw [this, l1Weight_zero] at hwt3; omega)
      have hg0' : l1Weight (h ⟨0, by omega⟩) ≤ 3 := by simpa [hwt3] using hg0
      have : l1Weight (h ⟨0, by omega⟩) = A.d0 := hh4_wt.1
      omega
    have hcoord_le : ∀ (i : Fin 4) (di : ℕ), l1Weight (h4 i) = di → vec4ToFn c i ≠ 0 → di ≤ 3 := fun i di hdi hci => by
      by_contra hgt; push Not at hgt
      have h0 := hcr0 ⟨(σ i).1, by omega⟩ (by
        show l1Weight (linComb4 h' c) < l1Weight (h4 (σ i))
        rw [hwt3, hσ_wt i, hdi]; exact hgt)
      rw [hceq i] at h0
      rcases hsg i with h'|h' <;> simp [h'] at h0 <;> exact hci h0
    exact ⟨fun hc3 => hcoord_le 3 A.d3 hh4_wt.2.2.2 (by simpa [vec4ToFn] using hc3),
           fun hc2 => hcoord_le 2 A.d2 hh4_wt.2.2.1 (by simpa [vec4ToFn] using hc2),
           fun hc1 => hcoord_le 1 A.d1 hh4_wt.2.1 (by simpa [vec4ToFn] using hc1),
           hd0_le⟩
  exact checkMat4_sound hnOdd_odd (by omega) hdDen hδ hδhi hv_pos hv_inj hriesz hO_le
    hh'_O hh'_li hh'_wt4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (hh'_det ▸ hdet_ge) hbad'.2.2.2.2.2.2.2.2.2.2.2
    hK_sub hK_uniq hO_supp hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup
    hcap_base hjw_zero hspan_jw4 hgreedy4 h6_chk

theorem g4V6Any_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {anchors : List G4AnchorV6}
    (hA : ∀ A ∈ anchors, A.ok dNum dDen = true) {s : List ℕ} (hs : g4V6Any a T anchors s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  obtain ⟨A, hAmem, hdom⟩ := List.any_eq_true.mp hs
  exact g4V6Dom_refuted hdDen (hA A hAmem) hdom

/-- Shared Hadamard fallback helper for `SpecConeV6` overlays. -/
lemma rankR_det_hadamard_v6 {a r : ℕ} (_hra : r + 1 ≤ a)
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

end ExactGram5V6


/-! ## §2. `r = 6` `branchA` Certificate Pools (`n = 18, 19, 20`) -/

def certsV6R6_18 : ProfileV3CertsExt := [
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 44, [.infeasLow 0 389 236 100, .active 389 1000 [⟨19, 13172, false, 176, 0, 100⟩, ⟨21, 16960, false, 163, 0, 100⟩, ⟨31, 30524, false, 104, 0, 100⟩] [⟨17, 12257, 1, 236, 0, 100⟩, ⟨19, 15176, 1, 207, 0, 100⟩, ⟨21, 17898, 1, 183, 0, 100⟩, ⟨31, 30650, 0, 106, 21, 100⟩] (.k2 [(0, 250, [(0, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 708, [(0, 223, [])]), (708, 750, [(0, 207, [])]), (750, 833, [(0, 188, [])]), (833, 1000, [(0, 140, [])])])]), .active 1000 0 [⟨17, 12739, false, 2508, 1330, 1000⟩, ⟨19, 15286, false, 209, 91, 100⟩, ⟨21, 17834, false, 179, 61, 100⟩, ⟨31, 30524, false, 104, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 7, 7, 7, 7], .branchA [(7, 61, [.infeasLow 0 345 285 100, .active 345 508 [⟨21, 13660, false, 193, 0, 100⟩, ⟨31, 29003, false, 141, 0, 100⟩, ⟨33, 31488, false, 131, 0, 100⟩] [⟨17, 12612, 0, 202, 196, 100⟩, ⟨19, 15997, 0, 182, 188, 100⟩, ⟨21, 18887, 0, 163, 180, 100⟩, ⟨31, 30999, 0, 109, 159, 100⟩, ⟨33, 32999, 0, 111, 160, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [])]), (1000, 2000, [(0, 500, [])])])]), .active 508 672 [⟨17, 6246, false, 485, 587, 100⟩, ⟨19, 10126, false, 299, 221, 100⟩, ⟨21, 14005, false, 216, 58, 100⟩, ⟨31, 29003, false, 141, 0, 100⟩, ⟨33, 31488, false, 131, 0, 100⟩] [⟨17, 10721, 1, 287, 0, 100⟩, ⟨19, 13915, 1, 250, 24, 100⟩, ⟨21, 17247, 0, 195, 117, 100⟩, ⟨31, 30354, 0, 124, 96, 100⟩, ⟨33, 32761, 0, 114, 92, 100⟩] (.k2 [(0, 500, [(0, 1500, [(0, 500, [])])]), (500, 1000, [(500, 2000, [(0, 500, [])])])]), .active 672 1000 [⟨17, 9462, false, 390, 329, 100⟩, ⟨19, 12336, false, 299, 194, 100⟩, ⟨21, 15211, false, 242, 110, 100⟩, ⟨31, 29003, false, 141, 0, 100⟩, ⟨33, 31488, false, 131, 0, 100⟩] [⟨17, 10721, 1, 287, 0, 100⟩, ⟨19, 13873, 1, 260, 0, 100⟩, ⟨21, 16679, 1, 235, 0, 100⟩, ⟨31, 29218, 1, 146, 7, 100⟩, ⟨33, 31668, 0, 135, 27, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨17, 12115, false, 342, 218, 100⟩, ⟨19, 14539, false, 284, 161, 100⟩, ⟨21, 16962, false, 244, 120, 100⟩, ⟨31, 29078, false, 142, 18, 100⟩, ⟨33, 31501, false, 131, 7, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(5, 4, [.active 0 0 [] [] (.global [])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 47, [.active 0 0 [⟨17, 12117, false, 160, 0, 100⟩, ⟨19, 15851, false, 143, 0, 100⟩, ⟨21, 18908, false, 127, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])])
]

def certsV6R6_19 : ProfileV3CertsExt := [
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 50, [.infeasLow 0 363 263 100, .active 363 522 [⟨21, 15391, false, 181, 0, 100⟩, ⟨31, 29654, false, 125, 0, 100⟩, ⟨33, 32120, false, 115, 0, 100⟩, ⟨35, 34548, false, 107, 0, 100⟩] [⟨17, 13411, 0, 187, 181, 100⟩, ⟨19, 16576, 0, 166, 173, 100⟩, ⟨21, 19392, 0, 146, 166, 100⟩, ⟨31, 30999, 0, 109, 152, 100⟩, ⟨33, 32999, 0, 110, 152, 100⟩, ⟨35, 34999, 0, 112, 153, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 522 561 [⟨17, 7282, false, 377, 374, 100⟩, ⟨19, 11339, false, 242, 115, 100⟩, ⟨21, 15391, false, 181, 0, 100⟩, ⟨31, 29654, false, 125, 0, 100⟩, ⟨33, 32120, false, 115, 0, 100⟩, ⟨35, 34548, false, 107, 0, 100⟩] [⟨17, 12783, 0, 195, 164, 100⟩, ⟨19, 16125, 0, 176, 157, 100⟩, ⟨21, 19004, 0, 157, 150, 100⟩, ⟨31, 30999, 0, 108, 132, 100⟩, ⟨33, 32999, 0, 109, 133, 100⟩, ⟨35, 34999, 0, 111, 133, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 667, [(0, 250, [])]), (667, 750, [(0, 223, [])]), (750, 833, [(0, 188, [])]), (833, 916, [(0, 140, [])]), (916, 1000, [(0, 77, [])])])]), .active 561 601 [⟨17, 8187, false, 356, 317, 100⟩, ⟨19, 11808, false, 247, 122, 100⟩, ⟨21, 15429, false, 189, 19, 100⟩, ⟨31, 29654, false, 125, 0, 100⟩, ⟨33, 32120, false, 115, 0, 100⟩, ⟨35, 34548, false, 107, 0, 100⟩] [⟨17, 12099, 0, 203, 147, 100⟩, ⟨19, 15680, 0, 184, 141, 100⟩, ⟨21, 18637, 0, 166, 135, 100⟩, ⟨31, 30999, 0, 107, 115, 100⟩, ⟨33, 32999, 0, 108, 116, 100⟩, ⟨35, 34999, 0, 110, 116, 100⟩] (.k2 [(0, 125, [(0, 1000, [(0, 250, [])])]), (125, 187, [(125, 1000, [(0, 250, [])])]), (187, 250, [(187, 1000, [(0, 250, [])])]), (250, 312, [(250, 1000, [(0, 250, [])])]), (312, 375, [(312, 1000, [(0, 250, [])])]), (375, 500, [(375, 1000, [(0, 250, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 601 681 [⟨17, 8902, false, 345, 284, 100⟩, ⟨19, 12228, false, 251, 128, 100⟩, ⟨21, 15555, false, 197, 39, 100⟩, ⟨31, 29654, false, 125, 0, 100⟩, ⟨33, 32120, false, 115, 0, 100⟩, ⟨35, 34548, false, 107, 0, 100⟩] [⟨17, 11418, 1, 262, 8, 100⟩, ⟨19, 14827, 0, 195, 114, 100⟩, ⟨21, 17974, 0, 179, 109, 100⟩, ⟨31, 30888, 0, 108, 88, 100⟩, ⟨33, 32999, 0, 106, 87, 100⟩, ⟨35, 34999, 0, 108, 88, 100⟩] (.k2 [(0, 250, [(0, 1000, [(0, 250, [])])]), (250, 500, [(250, 1000, [(0, 250, [])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 681 1000 [⟨17, 9972, false, 333, 247, 100⟩, ⟨19, 12940, false, 256, 135, 100⟩, ⟨21, 15907, false, 209, 65, 100⟩, ⟨31, 29654, false, 125, 0, 100⟩, ⟨33, 32120, false, 115, 0, 100⟩, ⟨35, 34548, false, 107, 0, 100⟩] [⟨17, 11414, 1, 266, 0, 100⟩, ⟨19, 14441, 1, 238, 0, 100⟩, ⟨21, 17199, 1, 213, 0, 100⟩, ⟨31, 29824, 0, 129, 26, 100⟩, ⟨33, 32265, 0, 118, 24, 100⟩, ⟨35, 34673, 0, 108, 22, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12357, false, 300, 179, 100⟩, ⟨19, 14829, false, 250, 129, 100⟩, ⟨21, 17300, false, 215, 93, 100⟩, ⟨31, 29658, false, 125, 4, 100⟩, ⟨33, 32120, false, 115, 0, 100⟩, ⟨35, 34548, false, 107, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 53, [.infeasLow 0 407 219 100, .active 407 1000 [⟨19, 14391, false, 165, 0, 100⟩, ⟨21, 17767, false, 150, 0, 100⟩, ⟨29, 28595, false, 100, 0, 100⟩] [⟨15, 9509, 1, 249, 0, 100⟩, ⟨17, 12767, 1, 216, 0, 100⟩, ⟨19, 15644, 1, 187, 0, 100⟩, ⟨21, 18356, 1, 163, 0, 100⟩, ⟨29, 28719, 0, 102, 20, 100⟩] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])]), .active 1000 0 [⟨15, 10420, false, 278, 162, 100⟩, ⟨17, 13025, false, 222, 107, 100⟩, ⟨19, 15630, false, 185, 70, 100⟩, ⟨21, 18235, false, 159, 43, 100⟩, ⟨29, 28595, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 7], .branchA [(5, 4, [.active 0 0 [] [] (.k1 [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 43, [.infeasLow 0 465 173 100, .active 465 1000 [⟨17, 13460, false, 142, 0, 100⟩, ⟨19, 16787, false, 125, 0, 100⟩, ⟨21, 19728, false, 108, 0, 100⟩] [⟨15, 11147, 1, 188, 0, 100⟩, ⟨17, 14198, 1, 155, 0, 100⟩, ⟨19, 17054, 1, 130, 4, 100⟩, ⟨21, 19895, 0, 111, 22, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])])]), .active 1000 0 [⟨15, 11274, false, 190, 83, 100⟩, ⟨17, 14092, false, 152, 45, 100⟩, ⟨19, 16911, false, 126, 20, 100⟩, ⟨21, 19729, false, 108, 2, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 5, 5, 7], .branchA [(5, 10, [.active 0 0 [] [] (.k1 [])])])
]

def certsV6R6_20 : ProfileV3CertsExt := [
  ([3, 7, 7, 7, 7, 7], .branchA [(7, 55, [.infeasLow 0 352 276 100, .active 352 514 [⟨21, 14434, false, 188, 0, 100⟩, ⟨31, 29258, false, 135, 0, 100⟩, ⟨33, 31734, false, 125, 0, 100⟩, ⟨35, 34164, false, 116, 0, 100⟩] [⟨17, 12929, 0, 196, 190, 100⟩, ⟨19, 16219, 0, 176, 182, 100⟩, ⟨21, 19077, 0, 157, 174, 100⟩, ⟨31, 30999, 0, 109, 156, 100⟩, ⟨33, 32999, 0, 111, 157, 100⟩, ⟨35, 34999, 0, 112, 157, 100⟩] (.k2 [(0, 1000, [(0, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 1000, [(0, 140, [])])])]), .active 514 554 [⟨17, 6656, false, 439, 494, 100⟩, ⟨19, 10593, false, 276, 177, 100⟩, ⟨21, 14530, false, 201, 31, 100⟩, ⟨31, 29258, false, 135, 0, 100⟩, ⟨33, 31734, false, 125, 0, 100⟩, ⟨35, 34164, false, 116, 0, 100⟩] [⟨17, 12172, 0, 205, 171, 100⟩, ⟨19, 15717, 0, 186, 164, 100⟩, ⟨21, 18660, 0, 167, 157, 100⟩, ⟨31, 30999, 0, 108, 136, 100⟩, ⟨33, 32999, 0, 110, 136, 100⟩, ⟨35, 34999, 0, 111, 137, 100⟩] (.k2 [(0, 1000, [(0, 333, [(0, 223, [])]), (333, 500, [(0, 250, [])]), (500, 583, [(0, 250, [])]), (583, 667, [(0, 244, [])]), (667, 750, [(0, 223, [])]), (750, 833, [(0, 188, [])]), (833, 874, [(0, 140, [])]), (874, 916, [(0, 111, [])]), (916, 958, [(0, 77, [])]), (958, 1000, [(0, 41, [])])])]), .active 554 595 [⟨17, 7687, false, 404, 402, 100⟩, ⟨19, 11209, false, 277, 173, 100⟩, ⟨21, 14732, false, 211, 54, 100⟩, ⟨31, 29258, false, 135, 0, 100⟩, ⟨33, 31734, false, 125, 0, 100⟩, ⟨35, 34164, false, 116, 0, 100⟩] [⟨17, 11284, 0, 212, 153, 100⟩, ⟨19, 15215, 0, 194, 147, 100⟩, ⟨21, 18261, 0, 176, 141, 100⟩, ⟨31, 30999, 0, 107, 118, 100⟩, ⟨33, 32999, 0, 109, 118, 100⟩, ⟨35, 34999, 0, 110, 119, 100⟩] (.k2 [(0, 250, [(0, 1000, [(0, 250, [])])]), (250, 375, [(250, 1000, [(0, 250, [])])]), (375, 500, [(375, 1000, [(0, 250, [])])]), (500, 1000, [(500, 667, [(0, 250, [])]), (667, 833, [(0, 223, [])]), (833, 916, [(0, 140, [])]), (916, 1000, [(0, 77, [])])])]), .active 595 676 [⟨17, 8490, false, 385, 351, 100⟩, ⟨19, 11733, false, 279, 172, 100⟩, ⟨21, 14977, false, 218, 70, 100⟩, ⟨31, 29258, false, 135, 0, 100⟩, ⟨33, 31734, false, 125, 0, 100⟩, ⟨35, 34164, false, 116, 0, 100⟩] [⟨17, 10998, 1, 279, 0, 100⟩, ⟨19, 14230, 0, 205, 118, 100⟩, ⟨21, 17535, 0, 189, 113, 100⟩, ⟨31, 30555, 0, 118, 92, 100⟩, ⟨33, 32965, 0, 108, 89, 100⟩, ⟨35, 34999, 0, 108, 90, 100⟩] (.k2 [(0, 500, [(0, 1000, [(0, 250, [])])]), (500, 1000, [(500, 1000, [(0, 250, [])])])]), .active 676 1000 [⟨17, 9660, false, 367, 295, 100⟩, ⟨19, 12567, false, 282, 170, 100⟩, ⟨21, 15475, false, 229, 92, 100⟩, ⟨31, 29258, false, 135, 0, 100⟩, ⟨33, 31734, false, 125, 0, 100⟩, ⟨35, 34164, false, 116, 0, 100⟩] [⟨17, 10998, 1, 279, 0, 100⟩, ⟨19, 14096, 1, 251, 0, 100⟩, ⟨21, 16882, 1, 227, 0, 100⟩, ⟨31, 29452, 0, 139, 28, 100⟩, ⟨33, 31899, 0, 129, 26, 100⟩, ⟨35, 34307, 0, 119, 24, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])]), .active 1000 0 [⟨17, 12205, false, 325, 202, 100⟩, ⟨19, 14646, false, 271, 148, 100⟩, ⟨21, 17088, false, 232, 109, 100⟩, ⟨31, 29293, false, 135, 13, 100⟩, ⟨33, 31735, false, 125, 2, 100⟩, ⟨35, 34164, false, 116, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 1000, [(0, 250, [])])])])])]),
  ([5, 5, 5, 7, 7, 7], .branchA [(7, 58, [.infeasLow 0 394 231 100, .active 394 1000 [⟨19, 13540, false, 173, 0, 100⟩, ⟨21, 17188, false, 160, 0, 100⟩, ⟨29, 28174, false, 110, 0, 100⟩, ⟨31, 30676, false, 100, 0, 100⟩] [⟨15, 9029, 1, 264, 0, 100⟩, ⟨17, 12396, 1, 231, 0, 100⟩, ⟨19, 15302, 1, 202, 0, 100⟩, ⟨21, 18019, 1, 177, 0, 100⟩, ⟨29, 28317, 0, 113, 23, 100⟩, ⟨31, 30797, 0, 102, 20, 100⟩] (.k2 [(0, 1000, [(0, 1000, [(0, 500, [])]), (1000, 1500, [(0, 500, [])]), (1500, 2000, [(0, 375, [])])])]), .active 1000 0 [⟨15, 10249, false, 304, 187, 100⟩, ⟨17, 12812, false, 243, 126, 100⟩, ⟨19, 15374, false, 202, 85, 100⟩, ⟨21, 17937, false, 173, 56, 100⟩, ⟨29, 28174, false, 110, 0, 100⟩, ⟨31, 30676, false, 100, 0, 100⟩] [] (.k2 [(0, 1000, [(0, 2000, [(0, 500, [])])])])])]),
  ([3, 3, 7, 7, 7, 7], .branchA [(5, 4, [.active 0 0 [] [] (.k1 [])])]),
  ([3, 5, 7, 7, 7, 7], .branchA [(7, 48, [.infeasLow 0 448 185 100, .active 448 1000 [⟨17, 12689, false, 153, 0, 100⟩, ⟨19, 16225, false, 136, 0, 100⟩, ⟨21, 19228, false, 120, 0, 100⟩] [⟨15, 10730, 1, 205, 0, 100⟩, ⟨17, 13810, 1, 172, 0, 100⟩, ⟨19, 16655, 1, 1445, 0, 1000⟩, ⟨21, 19427, 0, 124, 25, 100⟩] (.k3 [(0, 1000, [(0, 1000, [])])]), .active 1000 0 [⟨15, 11010, false, 211, 102, 100⟩, ⟨17, 13763, false, 169, 60, 100⟩, ⟨19, 16516, false, 141, 32, 100⟩, ⟨21, 19269, false, 121, 12, 100⟩] [] (.k3 [(0, 1000, [(0, 1000, [])])])])]),
  ([5, 5, 5, 5, 5, 7], .branchA [(5, 10, [.active 0 0 [] [] (.k1 [])])])
]



/-! ## §3. `n = 18` (`k = 19`) `r = 6` Anchors, Sweeps & Soundness -/

def ancV6R6_18_std_0 : G5Anchor := ⟨3, 3, 5, 7, 7, 1506, 4, 8, 32, 2533392384, 139264⟩
private theorem ancV6R6_18_std_0_ok : ancV6R6_18_std_0.ok 8956 1000 = true := by native_decide
def ancV6R6_18_std_1 : G5Anchor := ⟨3, 3, 7, 7, 7, 2466, 4, 4, 32, 4707057664, 262144⟩
private theorem ancV6R6_18_std_1_ok : ancV6R6_18_std_1.ok 8956 1000 = true := by native_decide
def ancV6R6_18_std_2 : G5Anchor := ⟨3, 3, 7, 7, 7, 1506, 4, 4, 32, 3007447040, 163840⟩
private theorem ancV6R6_18_std_2_ok : ancV6R6_18_std_2.ok 8956 1000 = true := by native_decide
def ancV6R6_18_std_3 : G5Anchor := ⟨3, 5, 5, 5, 7, 1506, 2, 16, 32, 2402590720, 133120⟩
private theorem ancV6R6_18_std_3_ok : ancV6R6_18_std_3.ok 8956 1000 = true := by native_decide
def ancV6R6_18_std_4 : G5Anchor := ⟨3, 5, 5, 7, 7, 2466, 2, 8, 32, 4707057664, 262144⟩
private theorem ancV6R6_18_std_4_ok : ancV6R6_18_std_4.ok 8956 1000 = true := by native_decide
def ancV6R6_18_std_5 : G5Anchor := ⟨5, 5, 5, 5, 7, 1506, 0, 16, 32, 2402590720, 133120⟩
private theorem ancV6R6_18_std_5_ok : ancV6R6_18_std_5.ok 8956 1000 = true := by native_decide
def ancV6R6_18_std_list : List G5Anchor := [ancV6R6_18_std_0, ancV6R6_18_std_1, ancV6R6_18_std_2, ancV6R6_18_std_3, ancV6R6_18_std_4, ancV6R6_18_std_5]
theorem ancV6R6_18_std_list_ok : ∀ g ∈ ancV6R6_18_std_list, g.ok 8956 1000 = true := by
  intro g hg
  simp only [ancV6R6_18_std_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ancV6R6_18_std_0_ok
  · exact ancV6R6_18_std_1_ok
  · exact ancV6R6_18_std_2_ok
  · exact ancV6R6_18_std_3_ok
  · exact ancV6R6_18_std_4_ok
  · exact ancV6R6_18_std_5_ok

def ancV6R6_18_v6_0 : G5AnchorV6 := ⟨3, 5, 5, 5, 5, 1506, 2, 32, 32, 2533392384, 139264⟩
private theorem ancV6R6_18_v6_0_ok : ancV6R6_18_v6_0.ok 8956 1000 = true := by native_decide
def ancV6R6_18_v6_1 : G5AnchorV6 := ⟨5, 5, 5, 5, 5, 1506, 0, 32, 32, 4707057664, 262144⟩
private theorem ancV6R6_18_v6_1_ok : ancV6R6_18_v6_1.ok 8956 1000 = true := by native_decide
def ancV6R6_18_v6_list : List G5AnchorV6 := [ancV6R6_18_v6_0, ancV6R6_18_v6_1]
theorem ancV6R6_18_v6_list_ok : ∀ g ∈ ancV6R6_18_v6_list, g.ok 8956 1000 = true := by
  intro g hg
  simp only [ancV6R6_18_v6_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ancV6R6_18_v6_0_ok
  · exact ancV6R6_18_v6_1_ok

def ancV6G4_18_list : List G4AnchorV6 := [
  ⟨3, 3, 3, 5, 109, 17, 9, [8, 16, 16, 16, 16, 32, 116, 128, 128, 128]⟩,
  ⟨3, 3, 3, 7, 168, 17, 7, [8, 8, 16, 32, 32, 32, 64, 64, 64, 64]⟩,
  ⟨3, 3, 3, 7, 109, 17, 9, [8, 8, 16, 16, 32, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 168, 17, 7, [4, 16, 16, 32, 32, 64, 64, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 109, 17, 9, [4, 16, 16, 16, 16, 16, 16, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 109, 17, 9, [4, 16, 16, 16, 16, 16, 64, 64, 64, 64]⟩,
  ⟨3, 3, 5, 5, 119, 17, 9, [4, 16, 16, 16, 16, 16, 64, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 121, 15, 9, [4, 16, 16, 16, 16, 16, 112, 112, 112, 112]⟩,
  ⟨3, 3, 5, 5, 135, 17, 9, [4, 16, 16, 16, 16, 16, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 116, 17, 9, [4, 16, 16, 16, 16, 32, 64, 64, 64, 64]⟩,
  ⟨3, 3, 5, 5, 138, 17, 9, [4, 16, 16, 16, 16, 32, 64, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 139, 17, 9, [4, 16, 16, 16, 16, 32, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 134, 17, 9, [4, 16, 16, 16, 16, 64, 64, 64, 64, 64]⟩,
  ⟨3, 3, 5, 5, 159, 17, 9, [4, 16, 16, 16, 16, 64, 64, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 143, 15, 9, [4, 16, 16, 16, 16, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 158, 13, 9, [4, 16, 16, 16, 16, 92, 92, 92, 92, 92]⟩,
  ⟨3, 3, 5, 5, 164, 15, 9, [4, 16, 16, 16, 16, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 148, 17, 9, [4, 16, 16, 16, 32, 32, 32, 64, 64, 64]⟩,
  ⟨3, 3, 5, 5, 137, 15, 9, [4, 16, 16, 16, 32, 32, 64, 64, 64, 64]⟩,
  ⟨3, 3, 5, 5, 163, 17, 9, [4, 16, 16, 16, 32, 32, 64, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 164, 15, 9, [4, 16, 16, 16, 32, 32, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 158, 17, 9, [4, 16, 16, 16, 32, 64, 64, 64, 64, 64]⟩,
  ⟨3, 3, 5, 5, 188, 17, 9, [4, 16, 16, 16, 32, 64, 64, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 168, 15, 9, [4, 16, 16, 16, 32, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 186, 13, 9, [4, 16, 16, 16, 32, 108, 108, 108, 108, 108]⟩,
  ⟨3, 3, 5, 5, 194, 15, 9, [4, 16, 16, 16, 32, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 184, 15, 9, [4, 16, 16, 16, 64, 64, 64, 64, 64, 64]⟩,
  ⟨3, 3, 5, 5, 199, 15, 9, [4, 16, 16, 16, 64, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 7, 225, 17, 7, [4, 8, 16, 32, 64, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 7, 247, 13, 9, [4, 8, 16, 16, 128, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 7, 7, 302, 15, 7, [4, 4, 16, 32, 128, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 7, 7, 275, 15, 7, [4, 4, 16, 64, 64, 64, 64, 64, 64, 64]⟩,
  ⟨3, 3, 7, 7, 331, 17, 7, [4, 4, 16, 64, 64, 64, 64, 128, 128, 128]⟩,
  ⟨3, 3, 7, 7, 297, 15, 7, [4, 4, 16, 64, 64, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 7, 7, 312, 15, 7, [4, 4, 16, 64, 64, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 7, 7, 337, 11, 7, [4, 4, 16, 64, 90, 90, 90, 90, 90, 90]⟩,
  ⟨3, 5, 5, 5, 168, 17, 7, [2, 16, 16, 32, 32, 64, 128, 128, 128, 128]⟩,
  ⟨3, 5, 5, 5, 109, 17, 9, [2, 16, 16, 16, 64, 128, 128, 128, 128, 128]⟩,
  ⟨3, 5, 7, 7, 451, 15, 7, [2, 4, 16, 128, 128, 128, 128, 128, 128, 128]⟩
]
private theorem ancV6G4_18_list_all_ok : (ancV6G4_18_list.all fun g => g.ok 8956 1000) = true := by native_decide
theorem ancV6G4_18_list_ok : ∀ g ∈ ancV6G4_18_list, g.ok 8956 1000 = true :=
  List.all_eq_true.mp ancV6G4_18_list_all_ok

def finishV6R6_18 (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t 8956 1000 ancV6R6_18_std_list s ||
  g5Any a t 8956 1000 anchorsV5_18 s ||
  g5V6Any a t 8956 1000 ancV6R6_18_v6_list s ||
  g4V6Any a t ancV6G4_18_list s ||
  exactGram3_v5 a t 8956 1000 s true ||
  exactGram3_v5 a t 8956 1000 s false ||
  exactGram4_3333_v5 a t 8956 1000 s ||
  exactGram4_v5 a t 8956 1000 s

theorem finishV6R6_18_ok (a t : ℕ) : ∀ s : List ℕ, finishV6R6_18 a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t 8956 1000 s := by
  intro s h
  simp only [finishV6R6_18, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact g5Any_refuted (by omega) ancV6R6_18_std_list_ok h
  · exact g5Any_refuted (by omega) anchorsV5_18_ok h
  · exact g5V6Any_refuted (by omega) ancV6R6_18_v6_list_ok h
  · exact g4V6Any_refuted (by omega) ancV6G4_18_list_ok h
  · exact gram3_refuted (by omega) h
  · exact gram3_refuted (by omega) h
  · exact gram4_3333_refuted (by omega) h
  · exact gram4_refuted (by omega) h

def checkV6R6_18 (a t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 a t 8956 1000 (certsV6R6_18 ++ certsV5_18_6_13 ++ certsV5_18_6_14 ++ certsV5_18_6_15 ++ certsV5_18_6_16) (finishV6R6_18 a t)

theorem scCapV6R6_18_12_ok : checkV6R6_18 12 22200 = true := by native_decide
theorem scCapV6R6_18_13_ok : checkV6R6_18 13 22500 = true := by native_decide
theorem scCapV6R6_18_14_ok : checkV6R6_18 14 22500 = true := by native_decide
theorem scCapV6R6_18_15_ok : checkV6R6_18 15 22600 = true := by native_decide
theorem scCapV6R6_18_16_ok : checkV6R6_18 16 24400 = true := by native_decide
theorem scCapV6R6_18_17_ok : checkV6R6_18 17 27600 = true := by native_decide
theorem scCapV6R6_18_18_ok : checkV6R6_18 18 31300 = true := by native_decide

def scCapV6R6_18_table (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 12 => 22200
  | 6, 13 => 22500
  | 6, 14 => 22500
  | 6, 15 => 22600
  | 6, 16 => 24400
  | 6, 17 => 27600
  | 6, 18 => 31300
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV6R6_18_sound_of_checks
    (h12 : checkV6R6_18 12 22200 = true)
    (h13 : checkV6R6_18 13 22500 = true)
    (h14 : checkV6R6_18 14 22500 = true)
    (h15 : checkV6R6_18 15 22600 = true)
    (h16 : checkV6R6_18 16 24400 = true)
    (h17 : checkV6R6_18 17 27600 = true)
    (h18 : checkV6R6_18 18 31300 = true) :
    HasCapSoundRange 18 6 6 scCapV6R6_18_table := by
  have hδ_lo : (8956 : ℝ) / (1000 : ℝ) ≤ rieszDelta 18 := by
    have h := rieszDelta_eighteen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 18 ≤ ((8958 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_eighteen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV6R6_18_table ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 := by omega
  subst hrc
  by_cases ha12 : a = 12
  · subst ha12
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h12) (finishV6R6_18_ok 12 22200) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha13 : a = 13
  · subst ha13
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h13) (finishV6R6_18_ok 13 22500) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha14 : a = 14
  · subst ha14
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h14) (finishV6R6_18_ok 14 22500) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha15 : a = 15
  · subst ha15
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h15) (finishV6R6_18_ok 15 22600) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha16 : a = 16
  · subst ha16
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h16) (finishV6R6_18_ok 16 24400) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha17 : a = 17
  · subst ha17
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h17) (finishV6R6_18_ok 17 27600) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha18 : a = 18
  · subst ha18
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h18) (finishV6R6_18_ok 18 31300) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV6R6_18_table 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV6R6_18_table; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v6 hra hh_O hh_li

theorem scCapV6R6_18_sound_range : HasCapSoundRange 18 6 6 scCapV6R6_18_table :=
  scCapV6R6_18_sound_of_checks scCapV6R6_18_12_ok scCapV6R6_18_13_ok scCapV6R6_18_14_ok scCapV6R6_18_15_ok scCapV6R6_18_16_ok scCapV6R6_18_17_ok scCapV6R6_18_18_ok

def scCapConeV6R6_18Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV5K19_18Full scCapV6R6_18_table

theorem scCapConeV6R6_18Full_sound : HasCapSound 18 scCapConeV6R6_18Full :=
  hasCapSound_minOnRange scCapConeV5K19_18Full_sound scCapV6R6_18_sound_range

theorem scCapConeV6R6_18Full_le (r a : ℕ) : scCapConeV6R6_18Full r a ≤ scCapConeV5K19_18Full r a :=
  minCapOnRange_le_base _ _ _ _ r a


/-! ## §4. `n = 19` (`k = 20`) `r = 6` Anchors, Sweeps & Soundness -/

def ancV6R6_19_std_0 : G5Anchor := ⟨3, 3, 5, 5, 7, 1323, 4, 16, 32, 2598942720, 133120⟩
private theorem ancV6R6_19_std_0_ok : ancV6R6_19_std_0.ok 10431 1000 = true := by native_decide
def ancV6R6_19_std_1 : G5Anchor := ⟨3, 3, 5, 7, 7, 1323, 4, 8, 32, 2738806784, 139264⟩
private theorem ancV6R6_19_std_1_ok : ancV6R6_19_std_1.ok 10431 1000 = true := by native_decide
def ancV6R6_19_std_2 : G5Anchor := ⟨3, 3, 7, 7, 7, 1323, 4, 4, 32, 5093720064, 262144⟩
private theorem ancV6R6_19_std_2_ok : ancV6R6_19_std_2.ok 10431 1000 = true := by native_decide
def ancV6R6_19_std_3 : G5Anchor := ⟨3, 5, 5, 7, 7, 2233, 2, 8, 32, 5093720064, 262144⟩
private theorem ancV6R6_19_std_3_ok : ancV6R6_19_std_3.ok 10431 1000 = true := by native_decide
def ancV6R6_19_std_4 : G5Anchor := ⟨3, 5, 5, 5, 7, 1323, 2, 16, 32, 2842972160, 143360⟩
private theorem ancV6R6_19_std_4_ok : ancV6R6_19_std_4.ok 10431 1000 = true := by native_decide
def ancV6R6_19_std_list : List G5Anchor := [ancV6R6_19_std_0, ancV6R6_19_std_1, ancV6R6_19_std_2, ancV6R6_19_std_3, ancV6R6_19_std_4]
theorem ancV6R6_19_std_list_ok : ∀ g ∈ ancV6R6_19_std_list, g.ok 10431 1000 = true := by
  intro g hg
  simp only [ancV6R6_19_std_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact ancV6R6_19_std_0_ok
  · exact ancV6R6_19_std_1_ok
  · exact ancV6R6_19_std_2_ok
  · exact ancV6R6_19_std_3_ok
  · exact ancV6R6_19_std_4_ok

def ancV6R6_19_v6_0 : G5AnchorV6 := ⟨3, 5, 5, 5, 5, 1323, 2, 32, 32, 3249111040, 163840⟩
private theorem ancV6R6_19_v6_0_ok : ancV6R6_19_v6_0.ok 10431 1000 = true := by native_decide
def ancV6R6_19_v6_1 : G5AnchorV6 := ⟨5, 5, 5, 5, 5, 1323, 0, 32, 32, 5093720064, 262144⟩
private theorem ancV6R6_19_v6_1_ok : ancV6R6_19_v6_1.ok 10431 1000 = true := by native_decide
def ancV6R6_19_v6_list : List G5AnchorV6 := [ancV6R6_19_v6_0, ancV6R6_19_v6_1]
theorem ancV6R6_19_v6_list_ok : ∀ g ∈ ancV6R6_19_v6_list, g.ok 10431 1000 = true := by
  intro g hg
  simp only [ancV6R6_19_v6_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ancV6R6_19_v6_0_ok
  · exact ancV6R6_19_v6_1_ok

def ancV6G4_19_list : List G4AnchorV6 := [
  ⟨3, 3, 3, 5, 78, 19, 9, [8, 16, 16, 16, 16, 16, 16, 64, 64, 64]⟩,
  ⟨3, 3, 3, 5, 80, 19, 9, [8, 16, 16, 16, 16, 16, 16, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 89, 19, 9, [8, 16, 16, 16, 16, 16, 32, 64, 64, 64]⟩,
  ⟨3, 3, 3, 5, 90, 19, 9, [8, 16, 16, 16, 16, 16, 32, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 90, 19, 9, [8, 16, 16, 16, 16, 16, 64, 64, 64, 64]⟩,
  ⟨3, 3, 3, 5, 102, 19, 9, [8, 16, 16, 16, 16, 16, 64, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 104, 15, 9, [8, 16, 16, 16, 16, 16, 116, 116, 116, 116]⟩,
  ⟨3, 3, 3, 5, 116, 19, 9, [8, 16, 16, 16, 16, 16, 128, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 102, 19, 9, [8, 16, 16, 16, 16, 32, 32, 64, 64, 64]⟩,
  ⟨3, 3, 3, 5, 104, 19, 9, [8, 16, 16, 16, 16, 32, 32, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 104, 19, 9, [8, 16, 16, 16, 16, 32, 64, 64, 64, 64]⟩,
  ⟨3, 3, 3, 5, 118, 19, 9, [8, 16, 16, 16, 16, 32, 64, 64, 128, 128]⟩,
  ⟨3, 3, 3, 5, 118, 17, 9, [8, 16, 16, 16, 16, 32, 64, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 120, 15, 9, [8, 16, 16, 16, 16, 32, 128, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 119, 15, 9, [8, 16, 16, 16, 16, 64, 64, 64, 64, 64]⟩,
  ⟨3, 3, 3, 5, 127, 15, 9, [8, 16, 16, 16, 16, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 121, 19, 9, [8, 16, 16, 16, 32, 32, 32, 32, 64, 64]⟩,
  ⟨3, 3, 3, 5, 121, 17, 9, [8, 16, 16, 16, 32, 32, 32, 64, 64, 64]⟩,
  ⟨3, 3, 3, 5, 123, 19, 9, [8, 16, 16, 16, 32, 32, 32, 64, 128, 128]⟩,
  ⟨3, 3, 3, 5, 123, 17, 9, [8, 16, 16, 16, 32, 32, 32, 128, 128, 128]⟩,
  ⟨3, 3, 3, 5, 122, 15, 9, [8, 16, 16, 16, 32, 32, 64, 64, 64, 64]⟩,
  ⟨3, 3, 3, 7, 148, 19, 7, [8, 8, 16, 32, 32, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 3, 7, 167, 15, 9, [8, 8, 16, 16, 64, 64, 64, 64, 64, 64]⟩,
  ⟨3, 3, 5, 5, 148, 19, 7, [4, 16, 16, 32, 32, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 78, 19, 9, [4, 16, 16, 16, 32, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 7, 249, 15, 7, [4, 8, 16, 64, 64, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 7, 7, 298, 13, 7, [4, 4, 16, 64, 128, 128, 128, 128, 128, 128]⟩,
  ⟨3, 5, 5, 5, 148, 19, 7, [2, 16, 16, 32, 32, 64, 128, 128, 128, 128]⟩,
  ⟨3, 5, 5, 5, 167, 19, 9, [2, 16, 16, 16, 64, 128, 128, 128, 128, 128]⟩
]
private theorem ancV6G4_19_list_all_ok : (ancV6G4_19_list.all fun g => g.ok 10431 1000) = true := by native_decide
theorem ancV6G4_19_list_ok : ∀ g ∈ ancV6G4_19_list, g.ok 10431 1000 = true :=
  List.all_eq_true.mp ancV6G4_19_list_all_ok

def finishV6R6_19 (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t 10431 1000 ancV6R6_19_std_list s ||
  g5Any a t 10431 1000 anchorsV5_19 s ||
  g5V6Any a t 10431 1000 ancV6R6_19_v6_list s ||
  g4V6Any a t ancV6G4_19_list s ||
  exactGram3_v5 a t 10431 1000 s true ||
  exactGram3_v5 a t 10431 1000 s false ||
  exactGram4_3333_v5 a t 10431 1000 s ||
  exactGram4_v5 a t 10431 1000 s

theorem finishV6R6_19_ok (a t : ℕ) : ∀ s : List ℕ, finishV6R6_19 a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t 10431 1000 s := by
  intro s h
  simp only [finishV6R6_19, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact g5Any_refuted (by omega) ancV6R6_19_std_list_ok h
  · exact g5Any_refuted (by omega) anchorsV5_19_ok h
  · exact g5V6Any_refuted (by omega) ancV6R6_19_v6_list_ok h
  · exact g4V6Any_refuted (by omega) ancV6G4_19_list_ok h
  · exact gram3_refuted (by omega) h
  · exact gram3_refuted (by omega) h
  · exact gram4_3333_refuted (by omega) h
  · exact gram4_refuted (by omega) h

def checkV6R6_19 (a t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 a t 10431 1000 (certsV6R6_19 ++ certsV5_19_6_13 ++ certsV5_19_6_15 ++ certsV5_19_6_17 ++ certsV5Hi_19_6_18 ++ certsV5Hi_19_6_19) (finishV6R6_19 a t)

theorem scCapV6R6_19_13_ok : checkV6R6_19 13 20100 = true := by native_decide
theorem scCapV6R6_19_14_ok : checkV6R6_19 14 20100 = true := by native_decide
theorem scCapV6R6_19_15_ok : checkV6R6_19 15 20100 = true := by native_decide
theorem scCapV6R6_19_16_ok : checkV6R6_19 16 20100 = true := by native_decide
theorem scCapV6R6_19_17_ok : checkV6R6_19 17 22500 = true := by native_decide
theorem scCapV6R6_19_18_ok : checkV6R6_19 18 22500 = true := by native_decide
theorem scCapV6R6_19_19_ok : checkV6R6_19 19 25150 = true := by native_decide

def scCapV6R6_19_table (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 13 => 20100
  | 6, 14 => 20100
  | 6, 15 => 20100
  | 6, 16 => 20100
  | 6, 17 => 22500
  | 6, 18 => 22500
  | 6, 19 => 25150
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV6R6_19_sound_of_checks
    (h13 : checkV6R6_19 13 20100 = true)
    (h14 : checkV6R6_19 14 20100 = true)
    (h15 : checkV6R6_19 15 20100 = true)
    (h16 : checkV6R6_19 16 20100 = true)
    (h17 : checkV6R6_19 17 22500 = true)
    (h18 : checkV6R6_19 18 22500 = true)
    (h19 : checkV6R6_19 19 25150 = true) :
    HasCapSoundRange 19 6 6 scCapV6R6_19_table := by
  have hδ_lo : (10431 : ℝ) / (1000 : ℝ) ≤ rieszDelta 19 := by
    have h := rieszDelta_nineteen_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 19 ≤ ((10433 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_nineteen_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV6R6_19_table ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 := by omega
  subst hrc
  by_cases ha13 : a = 13
  · subst ha13
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h13) (finishV6R6_19_ok 13 20100) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha14 : a = 14
  · subst ha14
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h14) (finishV6R6_19_ok 14 20100) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha15 : a = 15
  · subst ha15
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h15) (finishV6R6_19_ok 15 20100) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha16 : a = 16
  · subst ha16
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h16) (finishV6R6_19_ok 16 20100) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha17 : a = 17
  · subst ha17
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h17) (finishV6R6_19_ok 17 22500) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha18 : a = 18
  · subst ha18
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h18) (finishV6R6_19_ok 18 22500) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha19 : a = 19
  · subst ha19
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h19) (finishV6R6_19_ok 19 25150) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV6R6_19_table 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV6R6_19_table; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v6 hra hh_O hh_li

theorem scCapV6R6_19_sound_range : HasCapSoundRange 19 6 6 scCapV6R6_19_table :=
  scCapV6R6_19_sound_of_checks scCapV6R6_19_13_ok scCapV6R6_19_14_ok scCapV6R6_19_15_ok scCapV6R6_19_16_ok scCapV6R6_19_17_ok scCapV6R6_19_18_ok scCapV6R6_19_19_ok

def scCapConeV6R6_19Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV5K20_19Full scCapV6R6_19_table

theorem scCapConeV6R6_19Full_sound : HasCapSound 19 scCapConeV6R6_19Full :=
  hasCapSound_minOnRange scCapConeV5K20_19Full_sound scCapV6R6_19_sound_range

theorem scCapConeV6R6_19Full_le (r a : ℕ) : scCapConeV6R6_19Full r a ≤ scCapConeV5K20_19Full r a :=
  minCapOnRange_le_base _ _ _ _ r a


/-! ## §5. `n = 20` (`k = 21`) `r = 6` Anchors, Sweeps & Soundness -/

def ancV6R6_20_std_0 : G5Anchor := ⟨3, 3, 5, 5, 7, 1131, 4, 16, 32, 2808872960, 133120⟩
private theorem ancV6R6_20_std_0_ok : ancV6R6_20_std_0.ok 12008 1000 = true := by native_decide
def ancV6R6_20_std_1 : G5Anchor := ⟨3, 3, 5, 7, 7, 1131, 4, 8, 32, 3507486720, 163840⟩
private theorem ancV6R6_20_std_1_ok : ancV6R6_20_std_1.ok 12008 1000 = true := by native_decide
def ancV6R6_20_std_2 : G5Anchor := ⟨3, 3, 7, 7, 7, 1745, 4, 4, 32, 5507121152, 262144⟩
private theorem ancV6R6_20_std_2_ok : ancV6R6_20_std_2.ok 12008 1000 = true := by native_decide
def ancV6R6_20_std_3 : G5Anchor := ⟨3, 5, 5, 5, 7, 1131, 2, 16, 32, 2757529600, 131200⟩
private theorem ancV6R6_20_std_3_ok : ancV6R6_20_std_3.ok 12008 1000 = true := by native_decide
def ancV6R6_20_std_4 : G5Anchor := ⟨3, 5, 5, 5, 7, 1223, 2, 16, 32, 3069050880, 143360⟩
private theorem ancV6R6_20_std_4_ok : ancV6R6_20_std_4.ok 12008 1000 = true := by native_decide
def ancV6R6_20_std_list : List G5Anchor := [ancV6R6_20_std_0, ancV6R6_20_std_1, ancV6R6_20_std_2, ancV6R6_20_std_3, ancV6R6_20_std_4]
theorem ancV6R6_20_std_list_ok : ∀ g ∈ ancV6R6_20_std_list, g.ok 12008 1000 = true := by
  intro g hg
  simp only [ancV6R6_20_std_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact ancV6R6_20_std_0_ok
  · exact ancV6R6_20_std_1_ok
  · exact ancV6R6_20_std_2_ok
  · exact ancV6R6_20_std_3_ok
  · exact ancV6R6_20_std_4_ok

def ancV6R6_20_v6_0 : G5AnchorV6 := ⟨3, 3, 3, 7, 7, 1131, 8, 8, 32, 2757529600, 131200⟩
private theorem ancV6R6_20_v6_0_ok : ancV6R6_20_v6_0.ok 12008 1000 = true := by native_decide
def ancV6R6_20_v6_1 : G5AnchorV6 := ⟨3, 5, 5, 5, 5, 1131, 2, 32, 32, 3507486720, 163840⟩
private theorem ancV6R6_20_v6_1_ok : ancV6R6_20_v6_1.ok 12008 1000 = true := by native_decide
def ancV6R6_20_v6_2 : G5AnchorV6 := ⟨5, 5, 5, 5, 5, 1131, 0, 32, 32, 5507121152, 262144⟩
private theorem ancV6R6_20_v6_2_ok : ancV6R6_20_v6_2.ok 12008 1000 = true := by native_decide
def ancV6R6_20_v6_list : List G5AnchorV6 := [ancV6R6_20_v6_0, ancV6R6_20_v6_1, ancV6R6_20_v6_2]
theorem ancV6R6_20_v6_list_ok : ∀ g ∈ ancV6R6_20_v6_list, g.ok 12008 1000 = true := by
  intro g hg
  simp only [ancV6R6_20_v6_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ancV6R6_20_v6_0_ok
  · exact ancV6R6_20_v6_1_ok
  · exact ancV6R6_20_v6_2_ok

def ancV6G4_20_list : List G4AnchorV6 := [
  ⟨3, 3, 3, 5, 126, 19, 7, [8, 16, 16, 32, 32, 32, 32, 32, 64, 64]⟩,
  ⟨3, 3, 3, 5, 65, 19, 9, [8, 16, 16, 16, 32, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 126, 19, 7, [4, 16, 16, 32, 32, 64, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 5, 65, 19, 9, [4, 16, 16, 16, 64, 128, 128, 128, 128, 128]⟩,
  ⟨3, 3, 5, 7, 238, 15, 7, [4, 8, 16, 64, 64, 64, 128, 128, 128, 128]⟩,
  ⟨3, 5, 5, 5, 194, 15, 7, [2, 16, 16, 32, 64, 128, 128, 128, 128, 128]⟩
]
private theorem ancV6G4_20_list_all_ok : (ancV6G4_20_list.all fun g => g.ok 12008 1000) = true := by native_decide
theorem ancV6G4_20_list_ok : ∀ g ∈ ancV6G4_20_list, g.ok 12008 1000 = true :=
  List.all_eq_true.mp ancV6G4_20_list_all_ok

def finishV6R6_20 (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t 12008 1000 ancV6R6_20_std_list s ||
  g5Any a t 12008 1000 anchorsV5_20_k21 s ||
  g5V6Any a t 12008 1000 ancV6R6_20_v6_list s ||
  g4V6Any a t ancV6G4_20_list s ||
  exactGram3_v5 a t 12008 1000 s true ||
  exactGram3_v5 a t 12008 1000 s false ||
  exactGram4_3333_v5 a t 12008 1000 s ||
  exactGram4_v5 a t 12008 1000 s

theorem finishV6R6_20_ok (a t : ℕ) : ∀ s : List ℕ, finishV6R6_20 a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t 12008 1000 s := by
  intro s h
  simp only [finishV6R6_20, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact g5Any_refuted (by omega) ancV6R6_20_std_list_ok h
  · exact g5Any_refuted (by omega) anchorsV5_20_k21_ok h
  · exact g5V6Any_refuted (by omega) ancV6R6_20_v6_list_ok h
  · exact g4V6Any_refuted (by omega) ancV6G4_20_list_ok h
  · exact gram3_refuted (by omega) h
  · exact gram3_refuted (by omega) h
  · exact gram4_3333_refuted (by omega) h
  · exact gram4_refuted (by omega) h

def checkV6R6_20 (a t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra 6 a t 12008 1000 (certsV6R6_20 ++ certsV5_20_6_14) (finishV6R6_20 a t)

theorem scCapV6R6_20_13_ok : checkV6R6_20 13 19200 = true := by native_decide
theorem scCapV6R6_20_14_ok : checkV6R6_20 14 19200 = true := by native_decide
theorem scCapV6R6_20_15_ok : checkV6R6_20 15 19200 = true := by native_decide
theorem scCapV6R6_20_16_ok : checkV6R6_20 16 19200 = true := by native_decide
theorem scCapV6R6_20_17_ok : checkV6R6_20 17 20800 = true := by native_decide
theorem scCapV6R6_20_18_ok : checkV6R6_20 18 20800 = true := by native_decide
theorem scCapV6R6_20_19_ok : checkV6R6_20 19 21500 = true := by native_decide
theorem scCapV6R6_20_20_ok : checkV6R6_20 20 23105 = true := by native_decide

def scCapV6R6_20_table (r a : ℕ) : ℕ :=
  match r, a with
  | 6, 13 => 19200
  | 6, 14 => 19200
  | 6, 15 => 19200
  | 6, 16 => 19200
  | 6, 17 => 20800
  | 6, 18 => 20800
  | 6, 19 => 21500
  | 6, 20 => 23105
  | r, a => (a - 1 + a % 2) ^ r

theorem scCapV6R6_20_sound_of_checks
    (h13 : checkV6R6_20 13 19200 = true)
    (h14 : checkV6R6_20 14 19200 = true)
    (h15 : checkV6R6_20 15 19200 = true)
    (h16 : checkV6R6_20 16 19200 = true)
    (h17 : checkV6R6_20 17 20800 = true)
    (h18 : checkV6R6_20 18 20800 = true)
    (h19 : checkV6R6_20 19 21500 = true)
    (h20 : checkV6R6_20 20 23105 = true) :
    HasCapSoundRange 20 6 6 scCapV6R6_20_table := by
  have hδ_lo : (12008 : ℝ) / (1000 : ℝ) ≤ rieszDelta 20 := by
    have h := rieszDelta_twenty_ge; push_cast at h; exact h
  have hδ_hi : rieszDelta 20 ≤ ((12010 : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := rieszDelta_twenty_le; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV6R6_20_table ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = 6 := by omega
  subst hrc
  by_cases ha13 : a = 13
  · subst ha13
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h13) (finishV6R6_20_ok 13 19200) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha14 : a = 14
  · subst ha14
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h14) (finishV6R6_20_ok 14 19200) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha15 : a = 15
  · subst ha15
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h15) (finishV6R6_20_ok 15 19200) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha16 : a = 16
  · subst ha16
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h16) (finishV6R6_20_ok 16 19200) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha17 : a = 17
  · subst ha17
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h17) (finishV6R6_20_ok 17 20800) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha18 : a = 18
  · subst ha18
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h18) (finishV6R6_20_ok 18 20800) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha19 : a = 19
  · subst ha19
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h19) (finishV6R6_20_ok 19 21500) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  by_cases ha20 : a = 20
  · subst ha20
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h20) (finishV6R6_20_ok 20 23105) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hfb : scCapV6R6_20_table 6 a = (a - 1 + a % 2) ^ 6 := by
    unfold scCapV6R6_20_table; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v6 hra hh_O hh_li

theorem scCapV6R6_20_sound_range : HasCapSoundRange 20 6 6 scCapV6R6_20_table :=
  scCapV6R6_20_sound_of_checks scCapV6R6_20_13_ok scCapV6R6_20_14_ok scCapV6R6_20_15_ok scCapV6R6_20_16_ok scCapV6R6_20_17_ok scCapV6R6_20_18_ok scCapV6R6_20_19_ok scCapV6R6_20_20_ok

def scCapConeV6R6_20Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 6 scCapConeV5K21_20Full scCapV6R6_20_table

theorem scCapConeV6R6_20Full_sound : HasCapSound 20 scCapConeV6R6_20Full :=
  hasCapSound_minOnRange scCapConeV5K21_20Full_sound scCapV6R6_20_sound_range

theorem scCapConeV6R6_20Full_le (r a : ℕ) : scCapConeV6R6_20Full r a ≤ scCapConeV5K21_20Full r a :=
  minCapOnRange_le_base _ _ _ _ r a


end LonelyRunner.RelationCapsSpecConeV6
