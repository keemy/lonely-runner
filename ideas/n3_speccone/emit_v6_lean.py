#!/usr/bin/env python3
"""Emit LonelyRunner/Sieve/SpecConeV6R6.lean and LonelyRunner/Sieve/SpecConeV6R7.lean."""
import json
from pathlib import Path

DNUM = {18: 8956, 19: 10431, 20: 12008}

def is_std_g5(pref):
    jw3 = sum(1 for x in pref if x <= 3)
    jw5 = sum(1 for x in pref if x <= 5)
    return jw3 <= 2 and jw5 <= 4

def split_anchors(raw_anchors, n, is_r6):
    std_list, v6_list = [], []
    for pref, dm, b3, b5, b7, ab, mk in raw_anchors:
        # Fix the one n=18 R6 [3,3,7,7,7] split (s5=9 vs s5>=11)
        if is_r6 and n == 18 and pref == [3, 3, 7, 7, 7] and dm == 1506 and ab == 4707057664:
            std_list.append(([3, 3, 7, 7, 7], 2466, 4, 4, 32, 4707057664, 262144))
            std_list.append(([3, 3, 7, 7, 7], 1506, 4, 4, 32, 3007447040, 163840))
            continue
        if is_std_g5(pref):
            std_list.append((pref, dm, b3, b5, b7, ab, mk))
        else:
            v6_list.append((pref, dm, b3, b5, b7, ab, mk))
    return std_list, v6_list

def fmt_anchor_defs(prefix, kind, dn, anchors):
    lines = []
    names = []
    for i, (pref, dm, b3, b5, b7, ab, mk) in enumerate(anchors):
        nm = f"{prefix}_{i}"
        names.append(nm)
        d0, d1, d2, d3, d4 = pref
        lines.append(
            f"def {nm} : {kind} := ⟨{d0}, {d1}, {d2}, {d3}, {d4}, {dm}, {b3}, {b5}, {b7}, {ab}, {mk}⟩"
        )
        lines.append(f"private theorem {nm}_ok : {nm}.ok {dn} 1000 = true := by native_decide")
    list_nm = f"{prefix}_list"
    lines.append(f"def {list_nm} : List {kind} := [{', '.join(names)}]")
    lines.append(f"theorem {list_nm}_ok : ∀ g ∈ {list_nm}, g.ok {dn} 1000 = true := by")
    lines.append("  intro g hg")
    if not names:
        lines.append("  simp [" + list_nm + "] at hg")
    else:
        lines.append(f"  simp only [{list_nm}, List.mem_cons, List.not_mem_nil, or_false] at hg")
        if len(names) == 1:
            lines.append(f"  subst hg; exact {names[0]}_ok")
        else:
            pat = " | ".join(["rfl"] * len(names))
            lines.append(f"  rcases hg with {pat}")
            for nm in names:
                lines.append(f"  · exact {nm}_ok")
    return "\n".join(lines), list_nm

R6_HEADER = r'''import LonelyRunner.Sieve.SpecConeV5R6K19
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
set_option Elab.async false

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
      simp [Pi.add_apply, Pi.smul_apply]; ring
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
          simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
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
            first | exact hdiff ⟨rfl, rfl, rfl⟩ | norm_num at hci1 hcj1
        · have hj1_ne_i1 : j1 ≠ i1 := hi1_ne_j1.symm
          simp only [↓reduceIte, hj1_ne_i1, h2] at hcj1
          rcases ha1 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> norm_num at hcj1
      · by_cases h1j2 : i1 = j2
        · subst h1j2
          have hi2_ne_j1 : i2 ≠ j1 := fun h => by rw [← h] at hij1; exact absurd (lt_trans hij2 hij1) (lt_irrefl _)
          simp only [↓reduceIte, hi2_ne_j1, hi2_ne_j2, h1.symm] at hci2
          rcases ha2 with rfl | rfl <;> norm_num at hci2
        · simp only [↓reduceIte, hi1_ne_j1, h1, h1j2] at hci1
          rcases ha1 with rfl | rfl <;> norm_num at hci1
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
    · exact hlin 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using heq)
    · exact hlin 1 (-1) (Or.inl rfl) (Or.inr rfl) (by simpa using heq)
    · exact hlin (-1) 1 (Or.inr rfl) (Or.inl rfl) (by simpa using heq)
    · exact hlin (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by simpa using heq)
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
    (hd_mono : d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d3 ≤ d4)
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
    exact hq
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
      have hq_gt2 : 2 < intNormSq (xOf (x0, x1, x2, x3, x4)) := by
        have hge1 : 1 ≤ intNormSq (xOf (x0, x1, x2, x3, x4)) := by
          by_contra hlt; push Not at hlt
          have h0 : intNormSq (xOf (x0, x1, x2, x3, x4)) = 0 := by omega
          exact hne0 (funext fun t => by
            have hsq := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity) |>.mp (show ∑ j : Fin a, (xOf (x0, x1, x2, x3, x4) j) ^ 2 = 0 by exact_mod_cast h0) t (Finset.mem_univ t)
            nlinarith)
        have hne1 : intNormSq (xOf (x0, x1, x2, x3, x4)) ≠ 1 := fun h1 => by
          have horth := linComb_orth_v hh_orth (cVec (x0, x1, x2, x3, x4))
          have hex : ∃ t, (xOf (x0, x1, x2, x3, x4) t).natAbs = 1 ∧ ∀ j ≠ t, xOf (x0, x1, x2, x3, x4) j = 0 := by
            by_contra hno; push Not at hno
            have hall : ∀ t : Fin a, (xOf (x0, x1, x2, x3, x4) t).natAbs ≤ 1 := fun t => by
              have hle : (xOf (x0, x1, x2, x3, x4) t).natAbs ^ 2 ≤ 1 := by
                rw [← h1]; exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ t)
              nlinarith
            have hne' : ∃ t, xOf (x0, x1, x2, x3, x4) t ≠ 0 := by
              by_contra h0; push Not at h0; exact hne0 (funext h0)
            obtain ⟨t, ht⟩ := hne'
            have ht1 : (xOf (x0, x1, x2, x3, x4) t).natAbs = 1 := by have := hall t; omega
            obtain ⟨j, hjt, hjne⟩ := hno t ht1
            have hj1 : 1 ≤ (xOf (x0, x1, x2, x3, x4) j).natAbs ^ 2 := by nlinarith [Int.natAbs_pos.mpr hjne]
            have h2 : (xOf (x0, x1, x2, x3, x4) t).natAbs ^ 2 + (xOf (x0, x1, x2, x3, x4) j).natAbs ^ 2 ≤ intNormSq (xOf (x0, x1, x2, x3, x4)) := by
              unfold intNormSq; rw [← Finset.sum_pair hjt.symm]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            omega
          obtain ⟨t, ht1, ht0⟩ := hex
          have hsum : xOf (x0, x1, x2, x3, x4) t * (v t : ℤ) = 0 := by
            rw [← Finset.sum_eq_single t (fun j _ hjt => by rw [ht0 j hjt, zero_mul]) (fun h => absurd (Finset.mem_univ t) h)]
            exact horth
          have hvpos : (0 : ℤ) < (v t : ℤ) := Int.ofNat_pos.mpr (hv_pos t)
          have hne_z : xOf (x0, x1, x2, x3, x4) t ≠ 0 := Int.natAbs_pos.mp (by omega)
          rcases mul_eq_zero.mp hsum with h | h <;> omega
        have hne2 : intNormSq (xOf (x0, x1, x2, x3, x4)) ≠ 2 := fun h2 =>
          normSq_two_false hv_pos hv_inj (linComb_orth_v hh_orth (cVec (x0, x1, x2, x3, x4))) h2
        omega
      unfold scanOddMasks5Go; dsimp only
      rw [hq_p, if_neg (by omega)]
      split_ifs with hskip hbad
      · have ih' := ih mk3 mk5 mk7 (fun q hq => hnz q (List.mem_cons_of_mem _ hq))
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
            rcases hskip with hgt7 | heven <;> omega
          · exact ih'.2 q hqr hodd hle7
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hbad
        obtain ⟨hq3, hbad_c⟩ := hbad
        have hq3N : intNormSq (xOf (x0, x1, x2, x3, x4)) = 3 := by omega
        have hx3_zero := q3_zero_above_jw3 hv_pos hh_O hh_li hjw3_le hjw3_iff hspan_le3
          (cVec (x0, x1, x2, x3, x4)) hq3N
        have hzero_i : ∀ i : Fin 5, 3 < l1Weight (h i) → cVec (x0, x1, x2, x3, x4) i = 0 := fun i hi =>
          hx3_zero i (by have := (hjw3_iff i).not.mpr (by omega); omega)
        rcases hbad_c with (((⟨hx4, hd4⟩ | ⟨_, hx3, hd3⟩) | ⟨_, _, hx2, hd2⟩) | ⟨_, _, _, hx1, hd1⟩) | hd0'
        · exact absurd (hzero_i 4 (by rw [hh_wt.2.2.2.2]; omega)) hx4
        · exact absurd (hzero_i 3 (by rw [hh_wt.2.2.2.1]; omega)) hx3
        · exact absurd (hzero_i 2 (by rw [hh_wt.2.2.1]; omega)) hx2
        · exact absurd (hzero_i 1 (by rw [hh_wt.2.1]; omega)) hx1
        · have := hzero_i 0 (by rw [hh_wt.1]; omega)
          have h1 := hzero_i 1 (by rw [hh_wt.2.1]; omega)
          have h2 := hzero_i 2 (by rw [hh_wt.2.2.1]; omega)
          have h3 := hzero_i 3 (by rw [hh_wt.2.2.2.1]; omega)
          have h4 := hzero_i 4 (by rw [hh_wt.2.2.2.2]; omega)
          exact hnz _ (List.mem_cons_self ..) (funext fun i => by fin_cases i <;> assumption)
      · set bit := 1 <<< ((x0.natAbs % 2) + 2 * (x1.natAbs % 2) + 4 * (x2.natAbs % 2) +
                          8 * (x3.natAbs % 2) + 16 * (x4.natAbs % 2))
        set in3 := (decide (jw3 ≥ 5) || x4 == 0) && (decide (jw3 ≥ 4) || x3 == 0) && (decide (jw3 ≥ 3) || x2 == 0) && (decide (jw3 ≥ 2) || x1 == 0) && (decide (jw3 ≥ 1) || x0 == 0)
        set in5 := (decide (jw5 ≥ 5) || x4 == 0) && (decide (jw5 ≥ 4) || x3 == 0) && (decide (jw5 ≥ 3) || x2 == 0) && (decide (jw5 ≥ 2) || x1 == 0) && (decide (jw5 ≥ 1) || x0 == 0)
        set mk3n := if decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 3) && in3 then mk3 ||| bit else mk3
        set mk5n := if decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 5) && in5 then mk5 ||| bit else mk5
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
                  simp [hin5, hle5]
                dsimp only [mk5n]; rw [if_pos hcond, hpm]; exact bit_set_self_v6 mk5 _),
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
                  simp [hin3, hle3]
                dsimp only [mk3n]; rw [if_pos hcond, hpm]; exact bit_set_self_v6 mk3 _)⟩
          · exact ih'.2 q hqr hodd hle7
  have hpts_nz : ∀ p ∈ lexPosBox5 b0 b1 b2 b3b b4, cVec p ≠ 0 := fun p hp h0 => by
    have hlp := (mem_lexPosBox5_iff.mp hp).1
    have hc : p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.2.2.1 = 0 ∧ p.2.2.2.2 = 0 :=
      ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3, congrFun h0 4⟩
    rcases hlp with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> omega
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
      let S : Finset ℕ := Finset.univ.filter fun m : Fin 32 => (mk >>> m.1) &&& 1 = 1
        |>.image Fin.val
      have hS_sub : ∀ m ∈ S, m < 32 ∧ (mk >>> m) &&& 1 = 1 := fun m hm => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨k.2, (Finset.mem_filter.mp hk).2⟩
      have hS_le : S.card ≤ popcount32 mk := popcount32_ge_card (fun m hm => (hS_sub m hm).1) (fun m hm => (hS_sub m hm).2)
      have hcard := card_K_le_two_mul_masks h hh_O hK_sub hK_uniq (K.filter fun x => l1Weight x ≤ w)
        (Finset.filter_subset _ _) S (fun x hx => by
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
                ⟨by rcases hlp with ⟨i, hi, hlt⟩
                    fin_cases i
                    · exact Or.inl hi
                    · exact Or.inr (Or.inl ⟨hlt 0 (by decide), hi⟩)
                    · exact Or.inr (Or.inr (Or.inl ⟨hlt 0 (by decide), hlt 1 (by decide), hi⟩))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt 0 (by decide), hlt 1 (by decide), hlt 2 (by decide), hi⟩)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hlt 0 (by decide), hlt 1 (by decide), hlt 2 (by decide), hlt 3 (by decide), hi⟩))),
                 by rw [habs 0]; exact hb0c, by rw [habs 1]; exact hb1c, by rw [habs 2]; exact hb2c,
                 by rw [habs 3]; exact hb3c, by rw [habs 4]; exact hb4c⟩
              have hpm_eq : parMask (cVec p) = parMask c := by
                rw [hcvec]; rcases hce with rfl | rfl; rfl; exact parMask_neg c
              have hxp_eq : xOf p = x ∨ xOf p = -x := by
                show ∑ i : Fin 5, cVec p i • h i = x ∨ ∑ i : Fin 5, cVec p i • h i = -x
                rw [hcvec]; rcases hce with rfl | rfl
                · exact Or.inl hcx.symm
                · right; rw [hcx, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
              have hq_wt : intNormSq (xOf p) = l1Weight x := by
                have htern := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hxK)).1).1
                rcases hxp_eq with h1 | h2
                · rw [h1, intNormSq_eq_l1Weight_of_ternary htern]
                · rw [h2, intNormSq_neg, intNormSq_eq_l1Weight_of_ternary htern]
              have hodd_sum : (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) % 2 = 1 := by
                have ho := linComb_odd_coords hh_O c' (by
                  rcases hxp_eq with h1 | h2
                  · rw [← hcvec]; change Odd (l1Weight (xOf p)); rw [h1]; exact (Finset.mem_filter.mp (hK_sub hxK)).2
                  · rw [← hcvec]; change Odd (l1Weight (xOf p)); rw [h2, l1Weight_neg]; exact (Finset.mem_filter.mp (hK_sub hxK)).2)
                rw [Fin.sum_univ_five] at ho; obtain ⟨m, hm⟩ := ho; omega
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
      · have : w = 3 := by omega; subst this; exact hK3_le
      · have : w = 5 := by obtain ⟨t, ht⟩ := ho; omega; subst this; exact hK5_le
      · have : w = 7 := by obtain ⟨t, ht⟩ := ho; omega; subst this; exact hK7_le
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
    exact dedup_exact_mk_sound (nOdd := 21) ⟨10, rfl⟩ (by omega) hdDen hδ_lo hδ_hi hv_pos hv_inj
      (fun x hx => le_trans (hO_le_nOdd x hx) hnOdd_le21)
      hK_sub hEpos_ge4 hE_sum hdedup hmFull_cap
      (Finset.empty_subset _) (fun _ h => by simp at h) (Nat.zero_le _)
      hE0_6_sub hE0_6_wt hE0_6_card (by simp) (Or.inl ⟨rfl, rfl⟩) hchk_mono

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
  allIntRange 0 (b01 + 1) fun g01 =>
    if (d0i * d1i - g01 * g01) * d2i * d3i * d4i < detMinZ then true
    else
    allIntRange 0 (b02 + 1) fun g02 =>
      let g12Lo : ℤ := if g01 == 0 then 0 else -(b12 : ℤ)
      let g12Cnt : ℕ := if g01 == 0 then b12 + 1 else 2 * b12 + 1
      allIntRange g12Lo g12Cnt fun g12 =>
        let c33 := detSym3 d0i d1i d2i g01 g02 g12
        if c33 ≤ 0 || c33 * d3i * d4i < detMinZ then true
        else
        let g03Lo : ℤ := if sym23 then g02 else 0
        let g03Cnt : ℕ := (b03 : ℤ) + 1 - g03Lo |>.toNat
        allIntRange g03Lo g03Cnt fun g03 =>
          let g13Lo : ℤ := if sym23 && g01 != 0 && g03 == g02 then g12 else -(b13 : ℤ)
          let g13Cnt : ℕ := ((b13 : ℤ) + 1 - g13Lo).toNat
          allIntRange g13Lo g13Cnt fun g13 =>
            let c22 := detSym3 d0i d1i d3i g01 g03 g13
            if c22 ≤ 0 || c22 * d2i * d4i < detMinZ then true
            else
            allIntRange (-(b23 : ℤ)) (2 * b23 + 1) fun g23 =>
              let (det4, a00, a01, a02, a03, a11, a12, a13, a22, a23, a33) :=
                adjSym4 d0i d1i d2i d3i g01 g02 g03 g12 g13 g23
              if det4 < det4MinZ || a00 ≤ 0 || a11 ≤ 0 || a22 ≤ 0 || a33 ≤ 0 then true
              else
              let qLim := d4i * det4 - detMinZ
              let g04Lo : ℤ := if sym34 then g03 else 0
              let g04Cnt : ℕ := ((b04 : ℤ) + 1 - g04Lo).toNat
              allIntRange g04Lo g04Cnt fun g04 =>
                if d0i * d4i - g04 * g04 ≤ 0 then true
                else
                let g14Lo : ℤ := if sym34 && g04 == g03 then g13 else -(b14 : ℤ)
                let g14Cnt : ℕ := ((b14 : ℤ) + 1 - g14Lo).toNat
                allIntRange g14Lo g14Cnt fun g14 =>
                  let c23 := detSym3 d0i d1i d4i g01 g04 g14
                  if c23 ≤ 0 || c23 * d2i * d3i < detMinZ then true
                  else
                  allIntRange (-(b24 : ℤ)) (2 * b24 + 1) fun g24 =>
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
                    allIntRange (-(b34 : ℤ)) (2 * b34 + 1) fun g34 =>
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
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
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

private lemma gramMatZ_det_le_prod_v6 {k a : ℕ} {h : Fin k → Fin a → ℤ}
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
    have hsp := signPermBasis_props h (fun _ => 1) σ (fun _ => Or.inl rfl)
    have heq : signPermBasis h (fun _ => 1) σ = hp := funext fun k => by simp [signPermBasis, hp]
    rw [← heq]; exact hsp.2.2.2.2.1
  have hpos : 0 < (gramMatZ (fun k : Fin 3 => hp ⟨k.1, by omega⟩)).det :=
    gramMatZ_sub_det_pos_v6 (hh_li.comp σ σ.injective) (fun k : Fin 3 => ⟨k.1, by omega⟩)
      (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
  have hfisch := gramMat_det_le_prefix_mul_suffix (r := 5) (k := 3) (by omega) (fun k => vecR (hp k))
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
  have h0 : hp 0 = h i0 := rfl; have h1 : hp 1 = h i1 := rfl; have h2 : hp 2 = h i2 := rfl
  have h3 : hp 3 = h j0 := rfl; have h4 : hp 4 = h j1 := rfl
  simp only [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, h0, h1, h2, h3, h4, hdet_eq] at hpos hleZ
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
  rw [if_neg hgt] at hchk
  by_cases hbad : (decide (d4 > 7) || decide (d0 < 3) || decide (d1 < d0) || decide (d2 < d1) || decide (d3 < d2) || decide (d4 < d3)) = true
  · rw [if_pos hbad] at hchk; cases hchk
  rw [if_neg hbad] at hchk
  have hd_ok : 3 ≤ d0 ∧ d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d3 ≤ d4 ∧ d4 ≤ 7 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  set jw3 := (if d0 ≤ 3 then 1 else 0) + (if d1 ≤ 3 then 1 else 0) + (if d2 ≤ 3 then 1 else 0) +
             (if d3 ≤ 3 then 1 else 0) + (if d4 ≤ 3 then 1 else 0)
  set jw5 := (if d0 ≤ 5 then 1 else 0) + (if d1 ≤ 5 then 1 else 0) + (if d2 ≤ 5 then 1 else 0) +
             (if d3 ≤ 5 then 1 else 0) + (if d4 ≤ 5 then 1 else 0)
  obtain ⟨sgn, σ, hsgn, hσ_wt, _, hn01, hn02, hn03, hn04, hn12, hn23, hn34⟩ := exists_norm_fin5 h
  let h' := signPermBasis h sgn σ
  have hsp := signPermBasis_props h sgn σ hsgn
  have h'_O : ∀ i : Fin 5, h' i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) :=
    fun i => hsp.1 hh_O i
  have h'_li : LinearIndependent ℚ (fun i => vecQ (h' i)) := hsp.2.1 hh_li
  have h'_wt_eq : ∀ i : Fin 5, l1Weight (h' i) = l1Weight (h i) := fun i => (hsp.2.2.1 i).trans (hσ_wt i)
  have h'_wt : l1Weight (h' 0) = d0 ∧ l1Weight (h' 1) = d1 ∧ l1Weight (h' 2) = d2 ∧
      l1Weight (h' 3) = d3 ∧ l1Weight (h' 4) = d4 :=
    ⟨(h'_wt_eq 0).trans hh_wt.1, (h'_wt_eq 1).trans hh_wt.2.1, (h'_wt_eq 2).trans hh_wt.2.2.1,
     (h'_wt_eq 3).trans hh_wt.2.2.2.1, (h'_wt_eq 4).trans hh_wt.2.2.2.2⟩
  have h'_det_ge : (detMin : ℤ) ≤ (gramMatZ h').det := by rw [hsp.2.2.2.2.1]; exact hdet_ge
  have h'_K_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h' i) := fun i => by
    obtain ⟨y, hyK, hys⟩ := hK_h (σ i)
    exact ⟨y, hyK, hys.trans (hsp.2.2.2.1 i).symm⟩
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
          rw [smul_smul, ← mul_assoc]
          rcases hsgn i with h1 | h1 <;> simp [h1]
      rw [this]
      exact Equiv.sum_comp σ (fun j => c j • h j)
    · rw [hc0 (σ i) (by rw [hσ_wt, ← h'_wt_eq]; exact hi), mul_zero]
  have h'_jw3_iff : ∀ i : Fin 5, i.1 < jw3 ↔ l1Weight (h' i) ≤ 3 := fun i => by
    fin_cases i <;> simp only [h'_wt.1, h'_wt.2.1, h'_wt.2.2.1, h'_wt.2.2.2.1, h'_wt.2.2.2.2, jw3] <;> omega
  have h'_jw5_iff : ∀ i : Fin 5, i.1 < jw5 ↔ l1Weight (h' i) ≤ 5 := fun i => by
    fin_cases i <;> simp only [h'_wt.1, h'_wt.2.1, h'_wt.2.2.1, h'_wt.2.2.2.1, h'_wt.2.2.2.2, jw5] <;> omega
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
      (Finset.mem_filter.mp (h'_O i)).1 (Finset.mem_filter.mp (h'_O j)).1
      (fun heq => by
        have hlin : (1 : ℚ) • vecQ (h' i) + (-1 : ℚ) • vecQ (h' j) = 0 := by
          ext t; simp [vecQ, heq]
        have := linearIndependent_iff'.mp h'_li ({i, j} : Finset (Fin 5)) (fun k => if k = i then 1 else -1)
          (by rw [Finset.sum_pair hij]; simpa [hij.symm] using hlin) i (Finset.mem_insert_self ..)
        simp at this)
      (fun heq => by
        have hlin : (1 : ℚ) • vecQ (h' i) + (1 : ℚ) • vecQ (h' j) = 0 := by
          ext t; simp [vecQ, heq]
        have := linearIndependent_iff'.mp h'_li ({i, j} : Finset (Fin 5)) (fun _ => 1)
          (by rw [Finset.sum_pair hij]; simpa using hlin) i (Finset.mem_insert_self ..)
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
    have hfisch := gramMat_det_le_prefix_mul_suffix (r := 5) (k := 2) (by omega) (fun k => vecR (h' k))
    have hnorm : ∀ k : Fin 5, normSq (vecR (h' k)) = (l1Weight (h' k) : ℝ) := fun k => by
      rw [normSq_vecR_eq_intNormSq, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (h'_O k)).1).1]
    simp_rw [hnorm, gramMat_det_eq_int_cast] at hfisch
    have hset : Finset.univ.filter (fun k : Fin 5 => 2 ≤ k.1) = ({2, 3, 4} : Finset (Fin 5)) := by decide
    rw [hset, Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at hfisch
    have h2d : (gramMatZ (fun k : Fin 2 => h' ⟨k.1, by omega⟩)).det = (d0 : ℤ) * (d1 : ℤ) - g01 * g01 := by
      rw [Matrix.det_fin_two]; simp [gramMatZ, hd0', hd1', g01, dotZ, mul_comm]
    rw [h2d, h'_wt.2.2.1, h'_wt.2.2.2.1, h'_wt.2.2.2.2] at hfisch
    have : ((gramMatZ h').det : ℝ) ≤ (((d0 : ℤ) * (d1 : ℤ) - g01 * g01) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have h2_04_pos : 0 < (d0 : ℤ) * (d4 : ℤ) - g04 * g04 := by
    have hpos := gramMatZ_sub_det_pos_v6 h'_li ![0, 4] (by intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | (simp at h))
    rw [Matrix.det_fin_two] at hpos; simp [gramMatZ, hd0', hd4', g04, dotZ, mul_comm] at hpos; exact hpos
  have hcof_pos : ∀ k : Fin 5, 0 < (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det := fun k =>
    gramMatZ_sub_det_pos_v6 h'_li (skipFin k) (skipFin k).injective
  have hcof_le : ∀ k : Fin 5, (gramMatZ h').det ≤ (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det * (l1Weight (h' k) : ℤ) := fun k => by
    have hle := gramMat_det_le_cofactor_mul_diag h' k
    rw [hdiag k] at hle; exact hle
  have hdet5_eq : (gramMatZ h').det = detSym5Schur (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ)
      g01 g02 g03 g04 g12 g13 g14 g23 g24 g34 := by
    rw [gramMatZ_det_fin5, hd0', hd1', hd2', hd3', hd4']
  -- Unroll the 10 `allIntRange` levels cleanly:
  have h1 := allIntRange_spec hchk g01 hn01 (by omega)
  clear hchk
  rw [if_neg (by omega)] at h1
  have h2 := allIntRange_spec h1 g02 hn02 (by omega)
  clear h1
  have h3 := allIntRange_spec h2 g12 (by split_ifs with hg0; exact hn12 (beq_iff_eq.mp hg0); omega)
    (by split_ifs <;> omega)
  clear h2
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨by omega, by omega⟩)] at h3
  have h4 := allIntRange_spec h3 g03
    (by split_ifs with h23; exact (hn23 (by rw [hh_wt.2.2.1, hh_wt.2.2.2.1]; exact beq_iff_eq.mp h23)).1; exact hn03)
    (by split_ifs with h23 <;> omega)
  clear h3
  have h5 := allIntRange_spec h4 g13
    (by split_ifs with hcond
        · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
          exact (hn23 (by rw [hh_wt.2.2.1, hh_wt.2.2.2.1]; exact hcond.1.1)).2 hcond.1.2 hcond.2.symm
        · omega)
    (by split_ifs <;> omega)
  clear h4
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨by omega, by omega⟩)] at h5
  have h6 := allIntRange_spec h5 g23 (by omega) (by omega)
  clear h5
  -- Match `adjSym4` tuple with `det4` and `a00..a33`:
  have hcof4_eq := cof4_of_skip_v6 h' 4
  simp only [hd0', hd1', hd2', hd3', hd4'] at hcof4_eq
  have hdet4_ge : (((detMin + d4 - 1) / d4 : ℕ) : ℤ) ≤
      (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1 := by
    have h4l := hcof_le 4; rw [hcof4_eq, h'_wt.2.2.2.2] at h4l
    have h4p := hcof_pos 4; rw [hcof4_eq] at h4p
    have hle : (detMin : ℤ) ≤ (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1 * (d4 : ℤ) :=
      le_trans h'_det_ge h4l
    have hleN : detMin ≤ (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1.toNat * d4 := by
      omega
    have hdiv : (detMin + d4 - 1) / d4 ≤ (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1.toNat := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
    omega
  rw [if_neg (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    refine ⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact not_le.mpr h3_123.1
    · exact not_le.mpr h3_023.1
    · exact not_le.mpr h3_013.1
    · exact not_le.mpr h3_012.1)] at h6
  have h7 := allIntRange_spec h6 g04
    (by split_ifs with h34; exact (hn34 (by rw [hh_wt.2.2.2.1, hh_wt.2.2.2.2]; exact beq_iff_eq.mp h34)).1; exact hn04)
    (by split_ifs <;> omega)
  clear h6
  rw [if_neg (by omega)] at h7
  have h8 := allIntRange_spec h7 g14
    (by split_ifs with hcond
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact (hn34 (by rw [hh_wt.2.2.2.1, hh_wt.2.2.2.2]; exact hcond.1)).2 hcond.2.symm
        · omega)
    (by split_ifs <;> omega)
  clear h7
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨by omega, by omega⟩)] at h8
  have h9 := allIntRange_spec h8 g24 (by omega) (by omega)
  clear h8
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨by omega, by omega⟩)] at h9
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨by omega, by omega⟩)] at h9
  -- Discriminant check `bq^2 >= a33 * (cq - qLim)` follows from `det5 >= detMin` and `a33 > 0`:
  have hdisc_not : ¬ ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.1 * g04 +
      (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.1 * g14 +
      (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.1 * g24) ^ 2 <
      (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.2 *
      ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.1 * g04 * g04 +
       (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.1 * g14 * g14 +
       (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.1 * g24 * g24 +
       2 * ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.1 * g04 * g14 +
            (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.1 * g04 * g24 +
            (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.1 * g14 * g24) -
       ((d4 : ℤ) * (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1 - (detMin : ℤ))) := by
    have hdet5_ge' := h'_det_ge; rw [hdet5_eq] at hdet5_ge'
    unfold detSym5Schur at hdet5_ge'
    have ha33_pos : 0 < (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.2 := h3_012.1
    nlinarith [sq_nonneg ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.2 * g34 +
      ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.1 * g04 +
       (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.1 * g14 +
       (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.1 * g24))]
  rw [if_neg (by simpa [sq] using hdisc_not)] at h9
  have h10 := allIntRange_spec h9 g34 (by omega) (by omega)
  clear h9
  have hdet5_not : ¬ ((d4 : ℤ) * (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1 -
      ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.2 * g34 * g34 +
       2 * ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.1 * g04 +
            (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.1 * g14 +
            (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.1 * g24) * g34 +
       ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.1 * g04 * g04 +
        (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.1 * g14 * g14 +
        (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.1 * g24 * g24 +
        2 * ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.1 * g04 * g14 +
             (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.1 * g04 * g24 +
             (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.1 * g14 * g24))) < (detMin : ℤ)) := by
    have := h'_det_ge; rw [hdet5_eq] at this; unfold detSym5Schur at this; omega
  rw [if_neg hdet5_not] at h10
  have hc0_eq := cof4_of_skip_v6 h' 0; simp only [hd0', hd1', hd2', hd3', hd4'] at hc0_eq
  have hc1_eq := cof4_of_skip_v6 h' 1; simp only [hd0', hd1', hd2', hd3', hd4'] at hc1_eq
  have hc2_eq := cof4_of_skip_v6 h' 2; simp only [hd0', hd1', hd2', hd3', hd4'] at hc2_eq
  have hc3_eq := cof4_of_skip_v6 h' 3; simp only [hd0', hd1', hd2', hd3', hd4'] at hc3_eq
  have hc0p := hcof_pos 0; have hc0l := hcof_le 0; rw [hc0_eq, h'_wt.1] at hc0l; rw [hc0_eq] at hc0p
  have hc1p := hcof_pos 1; have hc1l := hcof_le 1; rw [hc1_eq, h'_wt.2.1] at hc1l; rw [hc1_eq] at hc1p
  have hc2p := hcof_pos 2; have hc2l := hcof_le 2; rw [hc2_eq, h'_wt.2.2.1] at hc2l; rw [hc2_eq] at hc2p
  have hc3p := hcof_pos 3; have hc3l := hcof_le 3; rw [hc3_eq, h'_wt.2.2.2.1] at hc3l; rw [hc3_eq] at hc3p
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega)] at h10
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega)] at h10
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega)] at h10
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega)] at h10
  -- Cramer box bounds for `h'`:
  have hdet5_pos : 0 < (gramMatZ h').det := gramMatZ_det_pos_v6 h'_li
  have hdet5_val : (gramMatZ h').det =
      (d4 : ℤ) * (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1 -
      ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.2 * g34 * g34 +
       2 * ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.1 * g04 +
            (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.1 * g14 +
            (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.2.1 * g24) * g34 +
       ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.1 * g04 * g04 +
        (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.1 * g14 * g14 +
        (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.2.2.1 * g24 * g24 +
        2 * ((adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.1 * g04 * g14 +
             (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.1 * g04 * g24 +
             (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).2.2.2.2.2.2.1 * g14 * g24))) := by
    rw [hdet5_eq]; rfl
  have hK_box : ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
      x = ∑ i : Fin 5, c i • h' i ∧
      (c 0).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g12 g13 g14 g23 g24 g34).1.toNat / (gramMatZ h').det.toNat) ∧
      (c 1).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g02 g03 g04 g23 g24 g34).1.toNat / (gramMatZ h').det.toNat) ∧
      (c 2).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) (d4 : ℤ) g01 g03 g04 g13 g14 g34).1.toNat / (gramMatZ h').det.toNat) ∧
      (c 3).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g01 g02 g04 g12 g14 g24).1.toNat / (gramMatZ h').det.toNat) ∧
      (c 4).natAbs ≤ Nat.sqrt (7 * (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01 g02 g03 g12 g13 g23).1.toNat / (gramMatZ h').det.toNat) ∧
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
      have hcrN : (c k).natAbs ^ 2 * (gramMatZ h').det.toNat ≤
          7 * (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det.toNat := by
        have h1 : ((c k).natAbs : ℤ) ^ 2 * (gramMatZ h').det ≤
            (intNormSq (∑ i : Fin 5, c i • h' i) : ℤ) * (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det := by
          simpa [Int.sq_natAbs] using hcr
        have h2 : (intNormSq (∑ i : Fin 5, c i • h' i) : ℤ) * (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det ≤
            7 * (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hx_nsq) (le_of_lt (hcof_pos k))
        have h3 : ((c k).natAbs : ℤ) ^ 2 * (gramMatZ h').det ≤ 7 * (gramMatZ (fun i : Fin 4 => h' (skipFin k i))).det :=
          le_trans h1 h2
        omega
      exact natAbs_le_sqrt_of_sq_mul_le (by omega) hcrN
    refine ⟨c, hcx, by simpa [hc0_eq] using hcb 0, by simpa [hc1_eq] using hcb 1,
      by simpa [hc2_eq] using hcb 2, by simpa [hc3_eq] using hcb 3, by simpa [hcof4_eq] using hcb 4,
      fun hx3 i hi => hc0 i (by have := (h'_jw3_iff i).not.mp (by omega); omega),
      fun hx5 i hi => hc0 i (by have := (h'_jw5_iff i).not.mp (by omega); omega)⟩
  rw [← hdet5_val] at h10
  split_ifs at h10 with horth3
  · simp only [Bool.and_eq_true, beq_iff_eq] at horth3
    obtain ⟨⟨⟨⟨⟨hd0e, hd1e⟩, hd2e⟩, hg01e⟩, hg02e⟩, hg12e⟩ := horth3
    exact checkBox5Orth3_sound hnOdd_odd hnOdd_ge7 hnOdd_le21 hdDen hδ_lo hδ_hi hv_pos hv_inj
      hO_le_nOdd h'_O h'_li h'_wt ⟨hd_ok.2.1, hd_ok.2.2.1, hd_ok.2.2.2.1, hd_ok.2.2.2.2.1⟩
      ⟨hd0e, hd1e, hd2e⟩ hg01e hg02e hg12e h'_jw3_le h'_jw3_iff h'_span_le3
      hK_sub hK_uniq hEpos_ge4 hEpos_cover hE_sum hdedup hK_box
      hcap_base hb3 hb5 hb7 habTail hmkTail h10
  · exact checkBox5General_sound hnOdd_odd hnOdd_ge7 hnOdd_le21 hdDen hδ_lo hδ_hi hv_pos hv_inj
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
'''

def emit_rank_sections(r, targets_by_n, anchors_json_path, certs_inc_path, base_caps_by_n, out_path, is_r6):
    anchors_data = json.load(open(anchors_json_path))
    certs_txt = open(certs_inc_path).read()

    parts = []
    if is_r6:
        parts.append(R6_HEADER)
    else:
        parts.append(r'''import LonelyRunner.Sieve.SpecConeV6R6

/-!
# `SpecConeV6` `r = 7` Caps (`n = 18, 19, 20`; `k = 19, 20, 21`)

Additive drop-in strengthening of `scCapConeV6R6_{18,19,20}Full` on `r = 7`, extending
`SpecConeV5` (`G₃/G₄/G₅` + `G5AnchorV6` `jw5 = 5` + `branchA` cert pools) across:
- **`k = 19` (`n = 18`)**: `a = 11..18` (`300200, 328100, 328100, 345000, 360000, 405000, 455000, 535000`,
  down from `302583..993003`, `-4.265` r=7 nats).
- **`k = 20` (`n = 19`)**: `a = 10..19` (`239500, 265000, 305000, 305000, 315000, 320000, 350000, 390000, 390000, 435000`,
  down from `252717..909667`, `-6.527` r=7 nats).
- **`k = 21` (`n = 20`)**: `a = 10..20` (`235500, 265000, 295000, 295000, 295000, 295000, 335000, 360000, 360000, 405000, 445000`,
  down from `240151..1136296`, `-6.927` r=7 nats).

## Trust / Axiom Boundary
- All analytic reductions (`HasCapSoundRange` / `HasCapSound`) are 100% pure-kernel
  (`[propext, Classical.choice, Quot.sound]`).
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
set_option Elab.async false
''')

    parts.append(f"\n/-! ## §2. `r = {r}` `branchA` Certificate Pools (`n = 18, 19, 20`) -/\n")
    parts.append(certs_txt)

    riesz_names = {
        18: ("rieszDelta_eighteen_ge", "rieszDelta_eighteen_le", 8956, 8958),
        19: ("rieszDelta_nineteen_ge", "rieszDelta_nineteen_le", 10431, 10433),
        20: ("rieszDelta_twenty_ge", "rieszDelta_twenty_le", 12008, 12010),
    }

    for n in (18, 19, 20):
        ge_nm, le_nm, dn, dn_hi = riesz_names[n]
        std_a, v6_a = split_anchors(anchors_data[str(n)], n, is_r6)
        std_code, std_list_nm = fmt_anchor_defs(f"ancV6R{r}_{n}_std", "G5Anchor", dn, std_a)
        v6_code, v6_list_nm = fmt_anchor_defs(f"ancV6R{r}_{n}_v6", "G5AnchorV6", dn, v6_a)

        t_list = targets_by_n[n]
        base_def, base_sound = base_caps_by_n[n]
        tag = f"V6R{r}_{n}"
        full_def = f"scCapConeV6R{r}_{n}Full" if is_r6 else f"scCapConeV6_{n}Full"

        sec = [f"\n/-! ## §{n - 15}. `n = {n}` (`k = {n + 1}`) `r = {r}` Anchors, Sweeps & Soundness -/\n"]
        sec.append(std_code)
        sec.append("")
        sec.append(v6_code)
        sec.append(f"""
def finish{tag} (a t : ℕ) (s : List ℕ) : Bool :=
  g5Any a t {dn} 1000 {std_list_nm} s ||
  g5V6Any a t {dn} 1000 {v6_list_nm} s ||
  exactGram3_v5 a t {dn} 1000 s true ||
  exactGram3_v5 a t {dn} 1000 s false ||
  exactGram4_3333_v5 a t {dn} 1000 s ||
  exactGram4_v5 a t {dn} 1000 s

theorem finish{tag}_ok (a t : ℕ) : ∀ s : List ℕ, finish{tag} a t s = true →
    s.prod ≤ 4 * t ∧ ProfileRefuted a t {dn} 1000 s := by
  intro s h
  simp only [finish{tag}, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact g5Any_refuted (by omega) {std_list_nm}_ok h
  · exact g5V6Any_refuted (by omega) {v6_list_nm}_ok h
  · exact gram3_refuted (by omega) h
  · exact gram3_refuted (by omega) h
  · exact gram4_3333_refuted (by omega) h
  · exact gram4_refuted (by omega) h

def check{tag} (a t : ℕ) : Bool :=
  checkProfileSCConeV5Ultra {r} a t {dn} 1000 certsV6R{r}_{n} (finish{tag} a t)
""")
        for a, T in t_list:
            sec.append(f"theorem scCap{tag}_{a}_ok : check{tag} {a} {T} = true := by native_decide")

        # Overlay cap table
        sec.append(f"\ndef scCap{tag}_table (r a : ℕ) : ℕ :=")
        sec.append("  match r, a with")
        for a, T in t_list:
            sec.append(f"  | {r}, {a} => {T}")
        sec.append("  | r, a => (a - 1 + a % 2) ^ r")

        # Soundness theorem
        args_sig = "\n".join(f"    (h{a} : check{tag} {a} {T} = true)" for a, T in t_list)
        sec.append(f"""
theorem scCap{tag}_sound_of_checks
{args_sig} :
    HasCapSoundRange {n} {r} {r} scCap{tag}_table := by
  have hδ_lo : ({dn} : ℝ) / (1000 : ℝ) ≤ rieszDelta {n} := by
    have h := {ge_nm}; push_cast at h; exact h
  have hδ_hi : rieszDelta {n} ≤ (({dn_hi} : ℕ) : ℝ) / (1000 : ℝ) := by
    have h := {le_nm}; push_cast at h; exact h
  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCap{tag}_table ?_
  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full
  have hrc : r = {r} := by omega
  subst hrc""")
        for a, T in t_list:
            sec.append(f"""  by_cases ha{a} : a = {a}
  · subst ha{a}
    exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega)
      (checkProfileSCConeV5_of_ultra h{a}) (finish{tag}_ok {a} {T}) hδ_lo hδ_hi hv_pos hv_inj hriesz
      hh_O hh_li hh_mono hh_span hh_greedy hh_full""")
        sec.append(f"""  have hfb : scCap{tag}_table {r} a = (a - 1 + a % 2) ^ {r} := by
    unfold scCap{tag}_table; split <;> first | rfl | omega
  rw [hfb]; exact rankR_det_hadamard_v6 hra hh_O hh_li

theorem scCap{tag}_sound_range : HasCapSoundRange {n} {r} {r} scCap{tag}_table :=
  scCap{tag}_sound_of_checks {' '.join(f'scCap{tag}_{a}_ok' for a, _ in t_list)}

def {full_def} : ℕ → ℕ → ℕ :=
  minCapOnRange {r} {r} {base_def} scCap{tag}_table

theorem {full_def}_sound : HasCapSound {n} {full_def} :=
  hasCapSound_minOnRange {base_sound} scCap{tag}_sound_range

theorem {full_def}_le (r a : ℕ) : {full_def} r a ≤ {base_def} r a :=
  minCapOnRange_le_base _ _ _ _ r a
""")
        parts.append("\n".join(sec))

    parts.append("\nend LonelyRunner.RelationCapsSpecConeV6\n")
    Path(out_path).write_text("\n".join(parts))
    print(f"Wrote {out_path} ({len(Path(out_path).read_text().splitlines())} lines)")

if __name__ == "__main__":
    r6_targets = {
        18: [(12, 22200), (13, 22500), (14, 22500), (15, 22600), (16, 24400), (17, 27600), (18, 31300)],
        19: [(13, 20100), (14, 20100), (15, 20100), (16, 20100), (17, 22500), (18, 22500), (19, 25150)],
        20: [(13, 19200), (14, 19200), (15, 19200), (16, 19200), (17, 20800), (18, 20800), (19, 21500), (20, 23105)],
    }
    r7_targets = {
        18: [(11, 300200), (12, 328100), (13, 328100), (14, 345000), (15, 360000), (16, 405000), (17, 455000), (18, 535000)],
        19: [(10, 239500), (11, 265000), (12, 305000), (13, 305000), (14, 315000), (15, 320000), (16, 350000), (17, 390000), (18, 390000), (19, 435000)],
        20: [(10, 235500), (11, 265000), (12, 295000), (13, 295000), (14, 295000), (15, 295000), (16, 335000), (17, 360000), (18, 360000), (19, 405000), (20, 445000)],
    }
    emit_rank_sections(
        6, r6_targets,
        "ideas/n3_speccone/v6_r6_anchors.json",
        "ideas/n3_speccone/v6_r6_certs.lean.inc",
        {
            18: ("scCapConeV5K19_18Full", "scCapConeV5K19_18Full_sound"),
            19: ("scCapConeV5K20_19Full", "scCapConeV5K20_19Full_sound"),
            20: ("scCapConeV5K21_20Full", "scCapConeV5K21_20Full_sound"),
        },
        "LonelyRunner/Sieve/SpecConeV6R6.lean",
        is_r6=True,
    )
    emit_rank_sections(
        7, r7_targets,
        "ideas/n3_speccone/v6_r7_anchors.json",
        "ideas/n3_speccone/v6_r7_certs.lean.inc",
        {
            18: ("scCapConeV6R6_18Full", "scCapConeV6R6_18Full_sound"),
            19: ("scCapConeV6R6_19Full", "scCapConeV6R6_19Full_sound"),
            20: ("scCapConeV6R6_20Full", "scCapConeV6R6_20Full_sound"),
        },
        "LonelyRunner/Sieve/SpecConeV6R7.lean",
        is_r6=False,
    )
