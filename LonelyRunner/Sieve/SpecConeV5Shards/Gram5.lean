module

public import LonelyRunner.Sieve.SpecConeV5Shards.GramBase

@[expose] public section

/-!
# Pure-Kernel `SpecConeV5` `5×5` Schur-Complement Gram Checker (`exactGram5_sym_v5`)

Implements the 100%-sound pure-`Nat` `5×5` Gram certifier (`exactGram5Core` / `exactGram5_sym_v5`)
normalized to `W_BASE = 21` (so a single `decide +kernel` Pareto anchor proves all cells
`nOdd ∈ {7, 9, ..., 21}` dominated by its `(detMin, b3, b5, b7, abTail21, mkTail21)` bounds!):
- Pure-`Nat` shifted-integer triple-minimum bounds (`tripleMinShift`, zero negative arithmetic)
- Fischer cofactor unit-box fast path (`7 * d4 * a_kk < 4 * det5` → `|c_k| ≤ 1`)
- `G_4` / `g14` / `g24` O(1) subtree pruning via `maxC7`
- Exact `4×4` cofactor computation + general arbitrary-box fallback (`checkBox5General`)
- Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone LonelyRunner.RelationCapsSpecConeV2
open LonelyRunner.RelationCapsSpecConeV3

/-! ## §1. Pure-`Nat` Loop, Range, and Shifted-Arithmetic Primitives -/

section PureNatPrimitives

def allNatRange (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => if f lo then allNatRange (lo + 1) n f else false

lemma allNatRange_spec {lo n : ℕ} {f : ℕ → Bool}
    (h : allNatRange lo n f = true) :
    ∀ x : ℕ, lo ≤ x → x < lo + n → f x = true := by
  induction n generalizing lo with
  | zero => intro x h1 h2; omega
  | succ n ih =>
    intro x h1 h2
    unfold allNatRange at h
    split_ifs at h with hfl
    · by_cases hxeq : x = lo
      · subst hxeq; exact hfl
      · exact ih h x (by omega) (by omega)

def allIntRange (lo : ℤ) : ℕ → (ℤ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => if f lo then allIntRange (lo + 1) n f else false

lemma allIntRange_spec {lo : ℤ} {n : ℕ} {f : ℤ → Bool}
    (h : allIntRange lo n f = true) :
    ∀ x : ℤ, lo ≤ x → x < lo + n → f x = true := by
  induction n generalizing lo with
  | zero => intro x h1 h2; omega
  | succ n ih =>
    intro x h1 h2
    unfold allIntRange at h
    split_ifs at h with hfl
    · by_cases hxeq : x = lo
      · subst hxeq; exact hfl
      · exact ih h x (by omega) (by omega)

@[inline] def bndOf (di dj : ℕ) : ℕ := min (min di dj) ((di + dj) / 2 - 2)

@[inline] def min4 (a b c d : ℕ) : ℕ :=
  let m1 := if a ≤ b then a else b
  let m2 := if c ≤ d then c else d
  if m1 ≤ m2 then m1 else m2

@[inline] def tripleMinShift (di dj dk uij vij uik vik ujk vjk : ℕ) : ℕ :=
  di + dj + dk + 2 * min4 (uij + uik + ujk) (uij + vik + vjk) (vij + uik + vjk) (vij + vik + ujk)

lemma min4_le_1 (a b c d : ℕ) : min4 a b c d ≤ a := by unfold min4; dsimp only; split_ifs <;> omega
lemma min4_le_2 (a b c d : ℕ) : min4 a b c d ≤ b := by unfold min4; dsimp only; split_ifs <;> omega
lemma min4_le_3 (a b c d : ℕ) : min4 a b c d ≤ c := by unfold min4; dsimp only; split_ifs <;> omega
lemma min4_le_4 (a b c d : ℕ) : min4 a b c d ≤ d := by unfold min4; dsimp only; split_ifs <;> omega

/-- Exact shifted-`Nat` triple lower bound: for `si, sj, sk ∈ {-1, 1}`,
`tripleMinShift di dj dk uij vij uik vik ujk vjk ≤ di + dj + dk + 2*(si*sj*gij + si*sk*gik + sj*sk*gjk) + 192`. -/
lemma tripleMinShift_le {di dj dk uij vij uik vik ujk vjk : ℕ} {gij gik gjk si sj sk : ℤ}
    (huij : gij = (uij : ℤ) - 32) (hvij : uij + vij = 64)
    (huik : gik = (uik : ℤ) - 32) (hvik : uik + vik = 64)
    (hujk : gjk = (ujk : ℤ) - 32) (hvjk : ujk + vjk = 64)
    (hsi : si = -1 ∨ si = 1) (hsj : sj = -1 ∨ sj = 1) (hsk : sk = -1 ∨ sk = 1) :
    (tripleMinShift di dj dk uij vij uik vik ujk vjk : ℤ) ≤
      (di : ℤ) + (dj : ℤ) + (dk : ℤ) + 2 * (si * sj * gij + si * sk * gik + sj * sk * gjk) + 192 := by
  unfold tripleMinShift
  have h1 := min4_le_1 (uij + uik + ujk) (uij + vik + vjk) (vij + uik + vjk) (vij + vik + ujk)
  have h2 := min4_le_2 (uij + uik + ujk) (uij + vik + vjk) (vij + uik + vjk) (vij + vik + ujk)
  have h3 := min4_le_3 (uij + uik + ujk) (uij + vik + vjk) (vij + uik + vjk) (vij + vik + ujk)
  have h4 := min4_le_4 (uij + uik + ujk) (uij + vik + vjk) (vij + uik + vjk) (vij + vik + ujk)
  rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> rcases hsk with rfl | rfl <;> omega

/-- Pure-`Nat` `3×3` Gram determinant when `g01 ≥ 0`, `g02 ≥ 0`, and `g12 = p12 - n12`. -/
@[inline] def det3NatPos (d0 d1 d2 g01 g02 p12 n12 : ℕ) : ℕ :=
  let pos := d0 * d1 * d2 + 2 * g01 * g02 * p12
  let g12abs := p12 + n12
  let neg := 2 * g01 * g02 * n12 + d0 * g12abs * g12abs + d1 * g02 * g02 + d2 * g01 * g01
  pos - neg

lemma det3NatPos_eq {d0 d1 d2 g01 g02 p12 n12 : ℕ}
    (hpn : p12 = 0 ∨ n12 = 0)
    (hpos : 0 < detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (g01 : ℤ) (g02 : ℤ) ((p12 : ℤ) - (n12 : ℤ))) :
    (det3NatPos d0 d1 d2 g01 g02 p12 n12 : ℤ) =
      detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (g01 : ℤ) (g02 : ℤ) ((p12 : ℤ) - (n12 : ℤ)) := by
  unfold det3NatPos
  unfold detSym3 at hpos ⊢
  have hid : ((d0 * d1 * d2 + 2 * g01 * g02 * p12 : ℕ) : ℤ) -
      ((2 * g01 * g02 * n12 + d0 * (p12 + n12) * (p12 + n12) + d1 * g02 * g02 + d2 * g01 * g01 : ℕ) : ℤ) =
      (d0 : ℤ) * ((d1 : ℤ) * (d2 : ℤ) - ((p12 : ℤ) - (n12 : ℤ)) * ((p12 : ℤ) - (n12 : ℤ))) -
      (g01 : ℤ) * ((g01 : ℤ) * (d2 : ℤ) - ((p12 : ℤ) - (n12 : ℤ)) * (g02 : ℤ)) +
      (g02 : ℤ) * ((g01 : ℤ) * ((p12 : ℤ) - (n12 : ℤ)) - (d1 : ℤ) * (g02 : ℤ)) := by
    rcases hpn with rfl | rfl <;> push_cast <;> ring
  have hle : 2 * g01 * g02 * n12 + d0 * (p12 + n12) * (p12 + n12) + d1 * g02 * g02 + d2 * g01 * g01 ≤
      d0 * d1 * d2 + 2 * g01 * g02 * p12 := by omega
  rw [Nat.cast_sub hle, hid]

/-- Pure-`Nat` general `3×3` Gram determinant for signed `(p01 - n01, p02 - n02, p12 - n12)`. -/
@[inline] def det3NatGen (d0 d1 d2 p01 n01 p02 n02 p12 n12 : ℕ) : ℕ :=
  let a01 := p01 + n01; let a02 := p02 + n02; let a12 := p12 + n12
  let prodAbs := a01 * a02 * a12
  let negSign := (n01 > 0) ^^ (n02 > 0) ^^ (n12 > 0)
  let pos := d0 * d1 * d2 + if negSign then 0 else 2 * prodAbs
  let neg := (if negSign then 2 * prodAbs else 0) + d0 * a12 * a12 + d1 * a02 * a02 + d2 * a01 * a01
  pos - neg

lemma det3NatGen_eq {d0 d1 d2 p01 n01 p02 n02 p12 n12 : ℕ}
    (h01 : p01 = 0 ∨ n01 = 0) (h02 : p02 = 0 ∨ n02 = 0) (h12 : p12 = 0 ∨ n12 = 0)
    (hpos : 0 < detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ)
      ((p01 : ℤ) - (n01 : ℤ)) ((p02 : ℤ) - (n02 : ℤ)) ((p12 : ℤ) - (n12 : ℤ))) :
    (det3NatGen d0 d1 d2 p01 n01 p02 n02 p12 n12 : ℤ) =
      detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ)
        ((p01 : ℤ) - (n01 : ℤ)) ((p02 : ℤ) - (n02 : ℤ)) ((p12 : ℤ) - (n12 : ℤ)) := by
  unfold det3NatGen
  unfold detSym3 at hpos ⊢
  dsimp only
  set negSign := (decide (n01 > 0) ^^ decide (n02 > 0)) ^^ decide (n12 > 0)
  have hid : ((d0 * d1 * d2 + if negSign then 0 else 2 * ((p01 + n01) * (p02 + n02) * (p12 + n12)) : ℕ) : ℤ) -
      (((if negSign then 2 * ((p01 + n01) * (p02 + n02) * (p12 + n12)) else 0) +
        d0 * (p12 + n12) * (p12 + n12) + d1 * (p02 + n02) * (p02 + n02) + d2 * (p01 + n01) * (p01 + n01) : ℕ) : ℤ) =
      (d0 : ℤ) * ((d1 : ℤ) * (d2 : ℤ) - ((p12 : ℤ) - (n12 : ℤ)) * ((p12 : ℤ) - (n12 : ℤ))) -
      ((p01 : ℤ) - (n01 : ℤ)) * (((p01 : ℤ) - (n01 : ℤ)) * (d2 : ℤ) - ((p12 : ℤ) - (n12 : ℤ)) * ((p02 : ℤ) - (n02 : ℤ))) +
      ((p02 : ℤ) - (n02 : ℤ)) * (((p01 : ℤ) - (n01 : ℤ)) * ((p12 : ℤ) - (n12 : ℤ)) - (d1 : ℤ) * ((p02 : ℤ) - (n02 : ℤ))) := by
    have hsign_prod :
        ((if negSign then 0 else 2 * ((p01 + n01) * (p02 + n02) * (p12 + n12)) : ℕ) : ℤ) -
        ((if negSign then 2 * ((p01 + n01) * (p02 + n02) * (p12 + n12)) else 0 : ℕ) : ℤ) =
        2 * ((p01 : ℤ) - (n01 : ℤ)) * ((p02 : ℤ) - (n02 : ℤ)) * ((p12 : ℤ) - (n12 : ℤ)) := by
      by_cases hn1 : n01 = 0 <;> by_cases hn2 : n02 = 0 <;> by_cases hn3 : n12 = 0
      all_goals
        rcases h01 with hp1 | hn1' <;> rcases h02 with hp2 | hn2' <;> rcases h12 with hp3 | hn3' <;>
        (simp_all [negSign, Nat.pos_of_ne_zero]; first | done | ring)
    have hsq1 : ((p01 + n01 : ℕ) : ℤ) ^ 2 = ((p01 : ℤ) - (n01 : ℤ)) ^ 2 := by rcases h01 with rfl | rfl <;> push_cast <;> ring
    have hsq2 : ((p02 + n02 : ℕ) : ℤ) ^ 2 = ((p02 : ℤ) - (n02 : ℤ)) ^ 2 := by rcases h02 with rfl | rfl <;> push_cast <;> ring
    have hsq3 : ((p12 + n12 : ℕ) : ℤ) ^ 2 = ((p12 : ℤ) - (n12 : ℤ)) ^ 2 := by rcases h12 with rfl | rfl <;> push_cast <;> ring
    by_cases hns : negSign
    · simp only [hns, ↓reduceIte] at hsign_prod ⊢
      push_cast at hsign_prod hsq1 hsq2 hsq3 ⊢
      linear_combination hsign_prod - (d0 : ℤ) * hsq3 - (d1 : ℤ) * hsq2 - (d2 : ℤ) * hsq1
    · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hsign_prod ⊢
      push_cast at hsign_prod hsq1 hsq2 hsq3 ⊢
      linear_combination hsign_prod - (d0 : ℤ) * hsq3 - (d1 : ℤ) * hsq2 - (d2 : ℤ) * hsq1
  have hle : (if negSign then 2 * ((p01 + n01) * (p02 + n02) * (p12 + n12)) else 0) +
      d0 * (p12 + n12) * (p12 + n12) + d1 * (p02 + n02) * (p02 + n02) + d2 * (p01 + n01) * (p01 + n01) ≤
      d0 * d1 * d2 + if negSign then 0 else 2 * ((p01 + n01) * (p02 + n02) * (p12 + n12)) := by omega
  rw [Nat.cast_sub hle, hid]

@[inline] def splitI (z : ℤ) : ℕ × ℕ :=
  if z ≥ 0 then (z.toNat, 0) else (0, (-z).toNat)

lemma splitI_spec (z : ℤ) : ((splitI z).1 : ℤ) - ((splitI z).2 : ℤ) = z := by
  unfold splitI; split_ifs <;> omega

@[inline] def mulPN (p1 n1 p2 n2 : ℕ) : ℕ × ℕ :=
  (p1 * p2 + n1 * n2, p1 * n2 + n1 * p2)

lemma mulPN_spec (p1 n1 p2 n2 : ℕ) :
    ((mulPN p1 n1 p2 n2).1 : ℤ) - ((mulPN p1 n1 p2 n2).2 : ℤ) =
      ((p1 : ℤ) - (n1 : ℤ)) * ((p2 : ℤ) - (n2 : ℤ)) := by
  unfold mulPN; push_cast; ring

/-- Popcount of the low 32 bits of `mask : ℕ`. -/
def popcount32 (mask : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ → ℕ
    | 0, _, acc => acc
    | n + 1, m, acc => go n (m >>> 1) (acc + (m &&& 1))
  go 32 mask 0

lemma popcount32_ge_card {mask : ℕ} {S : Finset ℕ}
    (hS_lt : ∀ m ∈ S, m < 32)
    (hS_bit : ∀ m ∈ S, (mask >>> m) &&& 1 = 1) :
    S.card ≤ popcount32 mask := by
  classical
  have hgo : ∀ (k m acc : ℕ), popcount32.go k m acc =
      acc + (Finset.range k).sum (fun i => (m >>> i) &&& 1) := by
    intro k; induction k with
    | zero => intro m acc; simp [popcount32.go]
    | succ k ih =>
      intro m acc
      rw [popcount32.go, ih, Finset.sum_range_succ']
      simp only [Nat.shiftRight_zero, add_assoc]
      congr 1; rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.shiftRight_add, add_comm 1 i]
  unfold popcount32
  rw [hgo, zero_add]
  calc S.card = ∑ _m ∈ S, 1 := by simp
    _ = ∑ m ∈ S, ((mask >>> m) &&& 1) := Finset.sum_congr rfl fun m hm => (hS_bit m hm).symm
    _ ≤ ∑ m ∈ Finset.range 32, ((mask >>> m) &&& 1) :=
      Finset.sum_le_sum_of_subset (fun m hm => Finset.mem_range.mpr (hS_lt m hm))

end PureNatPrimitives

/-! ## §2. Monotonicity of `dedupExactMkOk` & `W_BASE = 21` Tail Split -/

section AbelTail21

/-- Monotonicity of `dedupExactMkOk` in `(abInt, mkInt)`: a looser upper bound `(ab2, mk2)`
implies the tighter bound `(ab1, mk1)`. -/
lemma dedupExactMkOk_mono_ab_mk {ab1 ab2 mk1 mk2 nOdd dNum dDen m4 m6 d0Int seAggNum seAggConst : ℕ}
    (hab : ab1 ≤ ab2) (hmk : mk1 ≤ mk2)
    (h : dedupExactMkOk ab2 mk2 nOdd dNum dDen m4 m6 d0Int seAggNum seAggConst = true) :
    dedupExactMkOk ab1 mk1 nOdd dNum dDen m4 m6 d0Int seAggNum seAggConst = true := by
  unfold dedupExactMkOk at h ⊢
  dsimp only at h ⊢
  set scale2 : ℤ := ((2 ^ nOdd : ℕ) : ℤ)
  have hsc_pos : 0 < scale2 := by positivity
  have habZ : (ab1 : ℤ) ≤ (ab2 : ℤ) := Int.ofNat_le.mpr hab
  have hmkZ : (mk1 : ℤ) ≤ (mk2 : ℤ) := Int.ofNat_le.mpr hmk
  have hddZ : (0 : ℤ) ≤ (dDen : ℤ) := Nat.cast_nonneg _
  have hdnZ : (0 : ℤ) ≤ (dNum : ℤ) := Nat.cast_nonneg _
  have hm4Z : (0 : ℤ) ≤ (m4 : ℤ) := Nat.cast_nonneg _
  have hm6Z : (0 : ℤ) ≤ (m6 : ℤ) := Nat.cast_nonneg _
  by_cases h1 : (mk2 : ℤ) > 2 * scale2
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : (ab2 : ℤ) + 4 * (dDen : ℤ) * (mk2 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2 > 0
  · simp only [h2, ↓reduceIte] at h; cases h
  simp only [h2, ↓reduceIte] at h
  have h1' : ¬ ((mk1 : ℤ) > 2 * scale2) := by omega
  have h2' : ¬ ((ab1 : ℤ) + 4 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2 > 0) := by
    have : (ab1 : ℤ) + 4 * (dDen : ℤ) * (mk1 : ℤ) ≤ (ab2 : ℤ) + 4 * (dDen : ℤ) * (mk2 : ℤ) := by nlinarith
    omega
  simp only [h1', h2', ↓reduceIte]
  have hnet4_le : (ab1 : ℤ) + 4 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2 ≤
      (ab2 : ℤ) + 4 * (dDen : ℤ) * (mk2 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2 := by nlinarith
  have hnet6_le : (ab1 : ℤ) + 6 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 6 * (dDen : ℤ)) * scale2 ≤
      (ab2 : ℤ) + 6 * (dDen : ℤ) * (mk2 : ℤ) - 2 * ((dNum : ℤ) + 6 * (dDen : ℤ)) * scale2 := by nlinarith
  by_cases hdir2 : (decide (((ab2 : ℤ) - (d0Int : ℤ)) * 256 +
      (m4 : ℤ) * ((ab2 : ℤ) + 4 * (dDen : ℤ) * (mk2 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2) * 16 +
      (m6 : ℤ) * ((ab2 : ℤ) + 6 * (dDen : ℤ) * (mk2 : ℤ) - 2 * ((dNum : ℤ) + 6 * (dDen : ℤ)) * scale2) * 4 ≤
      (dNum : ℤ) * scale2 * 256) &&
      if (mk2 : ℤ) ≤ scale2 then true
      else decide ((((ab2 : ℤ) + 2 * (mk2 : ℤ)) - (d0Int : ℤ)) * 256 +
        (m4 : ℤ) * (((ab2 : ℤ) + 2 * (mk2 : ℤ)) + 4 * (dDen : ℤ) * (mk2 : ℤ) - 2 * (((dNum : ℤ) + 2) + 4 * (dDen : ℤ)) * scale2) * 16 +
        (m6 : ℤ) * (((ab2 : ℤ) + 2 * (mk2 : ℤ)) + 6 * (dDen : ℤ) * (mk2 : ℤ) - 2 * (((dNum : ℤ) + 2) + 6 * (dDen : ℤ)) * scale2) * 4 ≤
        ((dNum : ℤ) + 2) * scale2 * 256)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdir2
    have hlo1 : ((ab1 : ℤ) - (d0Int : ℤ)) * 256 +
        (m4 : ℤ) * ((ab1 : ℤ) + 4 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2) * 16 +
        (m6 : ℤ) * ((ab1 : ℤ) + 6 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 6 * (dDen : ℤ)) * scale2) * 4 ≤
        (dNum : ℤ) * scale2 * 256 := by nlinarith [hdir2.1]
    have hhi1 : (if (mk1 : ℤ) ≤ scale2 then true
        else decide ((((ab1 : ℤ) + 2 * (mk1 : ℤ)) - (d0Int : ℤ)) * 256 +
          (m4 : ℤ) * (((ab1 : ℤ) + 2 * (mk1 : ℤ)) + 4 * (dDen : ℤ) * (mk1 : ℤ) - 2 * (((dNum : ℤ) + 2) + 4 * (dDen : ℤ)) * scale2) * 16 +
          (m6 : ℤ) * (((ab1 : ℤ) + 2 * (mk1 : ℤ)) + 6 * (dDen : ℤ) * (mk1 : ℤ) - 2 * (((dNum : ℤ) + 2) + 6 * (dDen : ℤ)) * scale2) * 4 ≤
          ((dNum : ℤ) + 2) * scale2 * 256)) = true := by
      split_ifs with hmk1_le
      · rfl
      · have hmk2_nle : ¬ ((mk2 : ℤ) ≤ scale2) := by omega
        have hhi2 := hdir2.2
        simp only [hmk2_nle, ↓reduceIte, decide_eq_true_eq] at hhi2
        rw [decide_eq_true_eq]
        nlinarith
    have hdir1 : (decide (((ab1 : ℤ) - (d0Int : ℤ)) * 256 +
        (m4 : ℤ) * ((ab1 : ℤ) + 4 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2) * 16 +
        (m6 : ℤ) * ((ab1 : ℤ) + 6 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 6 * (dDen : ℤ)) * scale2) * 4 ≤
        (dNum : ℤ) * scale2 * 256) &&
        if (mk1 : ℤ) ≤ scale2 then true
        else decide ((((ab1 : ℤ) + 2 * (mk1 : ℤ)) - (d0Int : ℤ)) * 256 +
          (m4 : ℤ) * (((ab1 : ℤ) + 2 * (mk1 : ℤ)) + 4 * (dDen : ℤ) * (mk1 : ℤ) - 2 * (((dNum : ℤ) + 2) + 4 * (dDen : ℤ)) * scale2) * 16 +
          (m6 : ℤ) * (((ab1 : ℤ) + 2 * (mk1 : ℤ)) + 6 * (dDen : ℤ) * (mk1 : ℤ) - 2 * (((dNum : ℤ) + 2) + 6 * (dDen : ℤ)) * scale2) * 4 ≤
          ((dNum : ℤ) + 2) * scale2 * 256)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlo1, hhi1⟩
    rw [ite_eq_left_iff]; intro hnot; exact absurd hdir1 hnot
  · simp only [hdir2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hse0 : (seAggNum == 0 && seAggConst == 0) = true
    · simp only [hse0, ↓reduceIte] at h; cases h
    simp only [hse0, Bool.false_eq_true, ↓reduceIte] at h
    have hse_nn : (0 : ℤ) ≤ ((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ) := by positivity
    have hden_nn : (0 : ℤ) ≤ 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2 := by positivity
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have haggLo1 : ((ab1 : ℤ) - (d0Int : ℤ)) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2) +
        ((ab1 : ℤ) + 4 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2) *
          (((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)) ≤
        (dNum : ℤ) * scale2 * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2) := by nlinarith [h.1]
    have haggHi1 : (if (mk1 : ℤ) ≤ scale2 then true
        else decide ((((ab1 : ℤ) + 2 * (mk1 : ℤ)) - (d0Int : ℤ)) * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2) +
          ((ab1 : ℤ) + 4 * (dDen : ℤ) * (mk1 : ℤ) - 2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2) *
            (((seAggNum : ℤ) * (dNum : ℤ) + (seAggConst : ℤ) * (dDen : ℤ)) * ((2 ^ (nOdd - 3) : ℕ) : ℤ)) ≤
          ((dNum : ℤ) + 2) * scale2 * (2 * ((dNum : ℤ) + 4 * (dDen : ℤ)) * scale2))) = true := by
      split_ifs with hmk1_le
      · rfl
      · have hmk2_nle : ¬ ((mk2 : ℤ) ≤ scale2) := by omega
        have hhi2 := h.2
        simp only [hmk2_nle, ↓reduceIte, decide_eq_true_eq] at hhi2
        rw [decide_eq_true_eq]
        nlinarith
    simp only [hse0, Bool.false_eq_true, ↓reduceIte]
    by_cases hmk1_le : (mk1 : ℤ) ≤ scale2
    · simp only [hmk1_le, ↓reduceIte]
      split
      · rfl
      · simp only [Bool.and_true, decide_eq_true_eq]; exact haggLo1
    · simp only [hmk1_le, ↓reduceIte] at haggHi1 ⊢
      split
      · rfl
      · rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨haggLo1, haggHi1⟩

/-- Exact tail Abel sum for `w ∈ {9, 11, 13, 15, 17, 19, 21}` at `W_BASE = 21`, extending
`mFn` constantly beyond `nOdd`. -/
def abTail21Of (nOdd dNum dDen : ℕ) (mFn : ℕ → ℕ) : ℕ :=
  let mExt := fun w => if w ≤ nOdd then mFn w else mFn nOdd
  mExt 9 * (3 * dNum + 25 * dDen) * 2 ^ 10 +
  mExt 11 * (3 * dNum + 31 * dDen) * 2 ^ 8 +
  mExt 13 * (3 * dNum + 37 * dDen) * 2 ^ 6 +
  mExt 15 * (3 * dNum + 43 * dDen) * 2 ^ 4 +
  mExt 17 * (3 * dNum + 49 * dDen) * 2 ^ 2 +
  mExt 19 * (3 * dNum + 55 * dDen) +
  mExt 21 * (dNum + 21 * dDen)

/-- Exact tail `M_K` Abel sum for `w ∈ {9, 11, 13, 15, 17, 19, 21}` at `W_BASE = 21`. -/
def mkTail21Of (nOdd : ℕ) (mFn : ℕ → ℕ) : ℕ :=
  let mExt := fun w => if w ≤ nOdd then mFn w else mFn nOdd
  mExt 9 * 3 * 2 ^ 10 +
  mExt 11 * 3 * 2 ^ 8 +
  mExt 13 * 3 * 2 ^ 6 +
  mExt 15 * 3 * 2 ^ 4 +
  mExt 17 * 3 * 2 ^ 2 +
  mExt 19 * 3 +
  mExt 21

lemma r6AbelSum_21_split (nOdd dNum dDen m3 m5 m7 : ℕ) (mFn : ℕ → ℕ) :
    let mFull : ℕ → ℕ := fun w =>
      if w ≤ 3 then m3 else if w ≤ 5 then m5 else if w ≤ 7 then m7
      else if w ≤ nOdd then mFn w else mFn nOdd
    r6AbelSum 21 dNum dDen mFull =
      abTail21Of nOdd dNum dDen mFn +
      m3 * (3 * dNum + 7 * dDen) * 2 ^ 16 +
      m5 * (3 * dNum + 13 * dDen) * 2 ^ 14 +
      m7 * (3 * dNum + 19 * dDen) * 2 ^ 12 := by
  dsimp only [r6AbelSum, abTail21Of]
  simp only [show (21 - 1) / 2 = 10 by decide, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append]
  norm_num
  ring

lemma abelMInt_21_split (nOdd m3 m5 m7 : ℕ) (mFn : ℕ → ℕ) :
    let mFull : ℕ → ℕ := fun w =>
      if w ≤ 3 then m3 else if w ≤ 5 then m5 else if w ≤ 7 then m7
      else if w ≤ nOdd then mFn w else mFn nOdd
    abelMInt 21 mFull =
      mkTail21Of nOdd mFn +
      m3 * 3 * 2 ^ 16 +
      m5 * 3 * 2 ^ 14 +
      m7 * 3 * 2 ^ 12 := by
  dsimp only [abelMInt, mkTail21Of]
  simp only [show (21 - 1) / 2 = 10 by decide, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append]
  norm_num
  ring

end AbelTail21

/-! ## §3. General `5D` Box Fallback & `q = 3` Greedy Exclusion -/

section Box5General

/-- If `x = ∑ c_i h_i` has `intNormSq x = 3` and every weight-`3` odd ternary relation lies in
`span(h_0..h_{jw3-1})`, then `c_idx = 0` for every `idx` with `jw3 ≤ idx.1`. -/
lemma q3_zero_above_jw3 {k a : ℕ} {v : Fin a → ℕ}
    {h : Fin k → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hh_orth : ∀ i : Fin k, ∑ t : Fin a, h i t * (v t : ℤ) = 0)
    {jw3 : ℕ} (hjw3 : jw3 ≤ k)
    (hspan_le3 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 3 →
      vecQ x ∈ Submodule.span ℚ (Set.range fun i : Fin jw3 => vecQ (h ⟨i.1, Nat.lt_of_lt_of_le i.2 hjw3⟩)))
    {c : Fin k → ℤ} {idx : Fin k}
    (hc_nz : c idx ≠ 0) (hidx_ge : jw3 ≤ idx.1)
    (hq3 : intNormSq (∑ i : Fin k, c i • h i) = 3) :
    False := by
  set x := ∑ i : Fin k, c i • h i
  have hx_box : ∀ t : Fin a, x t = -1 ∨ x t = 0 ∨ x t = 1 := fun t => by
    have hle : (x t).natAbs ^ 2 ≤ intNormSq x :=
      Finset.single_le_sum (f := fun s => (x s).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    rw [hq3] at hle
    have ha : (x t).natAbs ≤ 1 := by nlinarith
    omega
  have hx_orth : ∑ t : Fin a, x t * (v t : ℤ) = 0 := linComb_orth_v hh_orth c
  have hx_ter : x ∈ ternaryRels v := mem_ternaryRels.mpr ⟨hx_box, hx_orth⟩
  have hx_wt : l1Weight x = 3 := by
    rw [← intNormSq_eq_l1Weight_of_ternary hx_box, hq3]
  have hx_O : x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) :=
    Finset.mem_filter.mpr ⟨hx_ter, by rw [hx_wt]; exact ⟨1, rfl⟩⟩
  have hmem := hspan_le3 x hx_O (le_of_eq hx_wt)
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨f, hf⟩ := hmem
  let c' : Fin k → ℚ := fun i => if hi : i.1 < jw3 then f ⟨i.1, hi⟩ else 0
  have hsum_eq : ∑ i : Fin k, c' i • vecQ (h i) = ∑ i : Fin k, (c i : ℚ) • vecQ (h i) := by
    have hxQ : vecQ x = ∑ i : Fin k, (c i : ℚ) • vecQ (h i) := by
      funext t; simp only [x, vecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
    rw [← hxQ, ← hf]
    have hsplit : ∑ i : Fin k, c' i • vecQ (h i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < jw3), c' i • vecQ (h i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [c']; split_ifs <;> simp
    rw [hsplit]
    refine Finset.sum_bij (fun i (hi : i ∈ Finset.univ.filter (fun j : Fin k => j.1 < jw3)) =>
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin jw3))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun b _ => ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hjw3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun i hi => by
        have hilt : i.1 < jw3 := (Finset.mem_filter.mp hi).2
        simp [c', hilt])
  have heq_f := Fintype.linearIndependent_iff.mp hh_li (fun i => c' i - (c i : ℚ)) (by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hsum_eq, sub_self]) idx
  have hc'0 : c' idx = 0 := by simp [c', show ¬ idx.1 < jw3 by omega]
  rw [hc'0, zero_sub, neg_eq_zero, Int.cast_eq_zero] at heq_f
  exact hc_nz heq_f

/-- Exact `5D` quadratic form `q(x0, x1, x2, x3, x4)` in `ℤ`. -/
@[inline] def quad5Z (d0 d1 d2 d3 d4 g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 : ℤ)
    (x0 x1 x2 x3 x4 : ℤ) : ℤ :=
  d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2 + d3 * x3 * x3 + d4 * x4 * x4 +
  2 * (g01 * x0 * x1 + g02 * x0 * x2 + g03 * x0 * x3 + g04 * x0 * x4 +
       g12 * x1 * x2 + g13 * x1 * x3 + g14 * x1 * x4 +
       g23 * x2 * x3 + g24 * x2 * x4 + g34 * x3 * x4)

lemma quad5Z_eq_intNormSq {a : ℕ} (h : Fin 5 → Fin a → ℤ) (c : Fin 5 → ℤ) :
    (intNormSq (∑ i : Fin 5, c i • h i) : ℤ) =
      quad5Z (dotZ (h 0) (h 0)) (dotZ (h 1) (h 1)) (dotZ (h 2) (h 2)) (dotZ (h 3) (h 3)) (dotZ (h 4) (h 4))
             (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2))
             (dotZ (h 0) (h 3)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))
             (dotZ (h 0) (h 4)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))
             (c 0) (c 1) (c 2) (c 3) (c 4) := by
  rw [intNormSq_linComb_eq]
  have hsym : ∀ i j : Fin 5, dotZ (h i) (h j) = dotZ (h j) (h i) := fun i j =>
    Finset.sum_congr rfl fun t _ => mul_comm _ _
  simp only [Fin.sum_univ_five, quad5Z]
  rw [hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2,
      hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3]
  ring

/-- `5D` lex-positive box list (used ONLY on the rare `<1%` non-unit / fallback `G_5` nodes!). -/
def lexPosBox5 (b0 b1 b2 b3 b4 : ℕ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  let rng (lo : ℤ) (cnt : ℕ) : List ℤ := (List.range cnt).map (fun i : ℕ => lo + (i : ℤ))
  (rng 0 (b0 + 1)).flatMap fun x0 =>
    let xs1 := if x0 == 0 then rng 0 (b1 + 1) else rng (-(b1 : ℤ)) (2 * b1 + 1)
    xs1.flatMap fun x1 =>
      let xs2 := if x0 == 0 && x1 == 0 then rng 0 (b2 + 1) else rng (-(b2 : ℤ)) (2 * b2 + 1)
      xs2.flatMap fun x2 =>
        let xs3 := if x0 == 0 && x1 == 0 && x2 == 0 then rng 0 (b3 + 1) else rng (-(b3 : ℤ)) (2 * b3 + 1)
        xs3.flatMap fun x3 =>
          let xs4 := if x0 == 0 && x1 == 0 && x2 == 0 && x3 == 0 then rng 1 b4 else rng (-(b4 : ℤ)) (2 * b4 + 1)
          xs4.map fun x4 => (x0, x1, x2, x3, x4)

lemma mem_lexPosBox5_iff {b0 b1 b2 b3 b4 : ℕ} {x0 x1 x2 x3 x4 : ℤ} :
    (x0, x1, x2, x3, x4) ∈ lexPosBox5 b0 b1 b2 b3 b4 ↔
      x0.natAbs ≤ b0 ∧ x1.natAbs ≤ b1 ∧ x2.natAbs ≤ b2 ∧ x3.natAbs ≤ b3 ∧ x4.natAbs ≤ b4 ∧
      isLexPos (![x0, x1, x2, x3, x4] : Fin 5 → ℤ) := by
  have hrng : ∀ (lo : ℤ) (cnt : ℕ) (z : ℤ),
      z ∈ (List.range cnt).map (fun i : ℕ => lo + (i : ℤ)) ↔ lo ≤ z ∧ z < lo + (cnt : ℤ) := by
    intro lo cnt z; simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨(z - lo).toNat, by omega, by omega⟩
  unfold lexPosBox5
  simp only [List.mem_flatMap]
  have hlex : isLexPos (![x0, x1, x2, x3, x4] : Fin 5 → ℤ) ↔
      0 < x0 ∨ (x0 = 0 ∧ (0 < x1 ∨ (x1 = 0 ∧ (0 < x2 ∨ (x2 = 0 ∧ (0 < x3 ∨ (x3 = 0 ∧ 0 < x4))))))) := by
    unfold isLexPos; constructor
    · rintro ⟨i, hprev, hi⟩
      fin_cases i
      · left; exact hi
      · right; exact ⟨hprev 0 (by decide), Or.inl hi⟩
      · right; exact ⟨hprev 0 (by decide), Or.inr ⟨hprev 1 (by decide), Or.inl hi⟩⟩
      · right; exact ⟨hprev 0 (by decide), Or.inr ⟨hprev 1 (by decide), Or.inr ⟨hprev 2 (by decide), Or.inl hi⟩⟩⟩
      · right; exact ⟨hprev 0 (by decide), Or.inr ⟨hprev 1 (by decide), Or.inr ⟨hprev 2 (by decide), Or.inr ⟨hprev 3 (by decide), hi⟩⟩⟩⟩
    · rintro (h0 | ⟨rfl, h1 | ⟨rfl, h2 | ⟨rfl, h3 | ⟨rfl, h4⟩⟩⟩⟩)
      · exact ⟨0, fun j hj => by fin_cases j <;> simp at hj, h0⟩
      · exact ⟨1, fun j hj => by fin_cases j <;> simp_all, h1⟩
      · exact ⟨2, fun j hj => by fin_cases j <;> simp_all, h2⟩
      · exact ⟨3, fun j hj => by fin_cases j <;> simp_all, h3⟩
      · exact ⟨4, fun j hj => by fin_cases j <;> simp_all, h4⟩
  rw [hlex]
  constructor
  · rintro ⟨x0', hx0, x1', hx1, x2', hx2, x3', hx3, hx4⟩
    rw [List.mem_map] at hx4
    rcases hx4 with ⟨x4', hx4, htuple⟩
    simp only [Prod.mk.injEq] at htuple
    rcases htuple with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hrng] at hx0
    simp only [beq_iff_eq, Bool.and_eq_true] at hx1 hx2 hx3 hx4
    split_ifs at hx1 hx2 hx3 hx4
    all_goals
      rw [hrng] at hx1 hx2 hx3 hx4
      omega
  · rintro ⟨h0, h1, h2, h3, h4, hlex'⟩
    refine ⟨x0, (hrng 0 (b0 + 1) x0).mpr (by omega), x1, ?_, x2, ?_, x3, ?_, ?_⟩
    · simp only [beq_iff_eq]; split_ifs <;> exact (hrng _ _ x1).mpr (by omega)
    · simp only [beq_iff_eq, Bool.and_eq_true]; split_ifs <;> exact (hrng _ _ x2).mpr (by omega)
    · simp only [beq_iff_eq, Bool.and_eq_true]; split_ifs <;> exact (hrng _ _ x3).mpr (by omega)
    · rw [List.mem_map]
      refine ⟨x4, ?_, rfl⟩
      simp only [beq_iff_eq, Bool.and_eq_true]; split_ifs <;> exact (hrng _ _ x4).mpr (by omega)

private lemma nodup_flatMap_aux {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append]
    obtain ⟨ha_not, hrest⟩ := List.nodup_cons.mp hl
    refine ⟨hf a (by simp), ih hrest (fun x hx => hf x (by simp [hx]))
      (fun x hx y hy hxy z hz => hdisj x (by simp [hx]) y (by simp [hy]) hxy z hz), ?_⟩
    intro y hya z hzr hyz; subst hyz
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hzr
    have hab : a ≠ b := fun h => ha_not (h ▸ hb)
    exact hdisj a (by simp) b (by simp [hb]) hab y hya hyb

lemma lexPosBox5_nodup (b0 b1 b2 b3 b4 : ℕ) : (lexPosBox5 b0 b1 b2 b3 b4).Nodup := by
  have hrng_nd : ∀ (lo : ℤ) (cnt : ℕ), ((List.range cnt).map (fun i : ℕ => lo + (i : ℤ))).Nodup := fun lo cnt =>
    List.nodup_range.map (fun a b h => by omega)
  unfold lexPosBox5
  refine nodup_flatMap_aux (hrng_nd 0 (b0 + 1)) (fun x0 _ => ?_) ?_
  · refine nodup_flatMap_aux (by split_ifs <;> exact hrng_nd _ _) (fun x1 _ => ?_) ?_
    · refine nodup_flatMap_aux (by split_ifs <;> exact hrng_nd _ _) (fun x2 _ => ?_) ?_
      · refine nodup_flatMap_aux (by split_ifs <;> exact hrng_nd _ _) (fun x3 _ => ?_) ?_
        · exact (by split_ifs <;> exact hrng_nd _ _ : List.Nodup _).map
            (fun a b h => by injection h with _ h'; injection h' with _ h''; injection h'' with _ h'''; injection h''' with _ h'''')
        · intro a _ b _ hab p hpa hpb
          simp only [List.mem_map] at hpa hpb
          rcases hpa with ⟨_, _, rfl⟩; rcases hpb with ⟨_, _, heq⟩
          injection heq with _ h1; injection h1 with _ h2; injection h2 with _ h3; injection h3 with h4 _; exact hab h4.symm
      · intro a _ b _ hab p hpa hpb
        simp only [List.mem_flatMap, List.mem_map] at hpa hpb
        rcases hpa with ⟨_, _, _, _, rfl⟩; rcases hpb with ⟨_, _, _, _, heq⟩
        injection heq with _ h1; injection h1 with _ h2; injection h2 with h3 _; exact hab h3.symm
    · intro a _ b _ hab p hpa hpb
      simp only [List.mem_flatMap, List.mem_map] at hpa hpb
      rcases hpa with ⟨_, _, _, _, _, _, rfl⟩; rcases hpb with ⟨_, _, _, _, _, _, heq⟩
      injection heq with _ h1; injection h1 with h2 _; exact hab h2.symm
  · intro a _ b _ hab p hpa hpb
    simp only [List.mem_flatMap, List.mem_map] at hpa hpb
    rcases hpa with ⟨_, _, _, _, _, _, _, _, rfl⟩; rcases hpb with ⟨_, _, _, _, _, _, _, _, heq⟩
    injection heq with h1 _; exact hab h1.symm

/-- Explicit tail-recursive scanner for `checkBox5General`. -/
def checkBox5GeneralGo (d0 d1 d2 d3 d4 jw3 jw5 e4u0 e4u1 e4u2 e4u3 e4u4 : ℕ)
    (g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 : ℤ) :
    List (ℤ × ℤ × ℤ × ℤ × ℤ) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [], m4, d0s, mk3, mk5, mk7 => some (m4, d0s, mk3, mk5, mk7)
  | (x0, x1, x2, x3, x4) :: rest, m4, d0s, mk3, mk5, mk7 =>
    let d0i : ℤ := d0; let d1i : ℤ := d1; let d2i : ℤ := d2; let d3i : ℤ := d3; let d4i : ℤ := d4
    let q := quad5Z d0i d1i d2i d3i d4i g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 x0 x1 x2 x3 x4
    if q ≤ 2 then none
    else if q == 4 then
      let h0 := d0i * x0 + g01 * x1 + g02 * x2 + g03 * x3 + g04 * x4
      let h1 := g01 * x0 + d1i * x1 + g12 * x2 + g13 * x3 + g14 * x4
      let h2 := g02 * x0 + g12 * x1 + d2i * x2 + g23 * x3 + g24 * x4
      let h3 := g03 * x0 + g13 * x1 + g23 * x2 + d3i * x3 + g34 * x4
      let h4 := g04 * x0 + g14 * x1 + g24 * x2 + g34 * x3 + d4i * x4
      let addD0 := (if h0 != 0 then e4u0 else 0) + (if h1 != 0 then e4u1 else 0) +
                   (if h2 != 0 then e4u2 else 0) + (if h3 != 0 then e4u3 else 0) +
                   (if h4 != 0 then e4u4 else 0)
      checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5 e4u0 e4u1 e4u2 e4u3 e4u4 g01 g02 g12 g03 g13 g23 g04 g14 g24 g34
        rest (m4 + 1) (d0s + addD0) mk3 mk5 mk7
    else if q > 7 || (x0.natAbs + x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs) % 2 == 0 then
      checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5 e4u0 e4u1 e4u2 e4u3 e4u4 g01 g02 g12 g03 g13 g23 g04 g14 g24 g34
        rest m4 d0s mk3 mk5 mk7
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
      checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5 e4u0 e4u1 e4u2 e4u3 e4u4 g01 g02 g12 g03 g13 g23 g04 g14 g24 g34
        rest m4 d0s mk3' mk5' mk7'

/-- General `5D` box checker on `lexPosBox5 b0 b1 b2 b3 b4`: handles arbitrary box bounds `b0..b4`,
`q ≤ 2`, illegal `q = 3`, `q = 4` with `d0_e4`, and exact `parMask` bitmasks for `w = 3, 5, 7`. -/
def checkBox5General (dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21 : ℕ)
    (g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 : ℤ) (b0 b1 b2 b3b b4 : ℕ) : Bool :=
  let isSafe (di : ℕ) : Bool :=
    decide (di ≤ 5) ||
    decide ((([d0, d1, d2, d3, d4].filter (· == di)).length) == 1)
  let e4u0 := if isSafe d0 then d0Unit 21 dNum dDen 4 d0 else 0
  let e4u1 := if isSafe d1 then d0Unit 21 dNum dDen 4 d1 else 0
  let e4u2 := if isSafe d2 then d0Unit 21 dNum dDen 4 d2 else 0
  let e4u3 := if isSafe d3 then d0Unit 21 dNum dDen 4 d3 else 0
  let e4u4 := if isSafe d4 then d0Unit 21 dNum dDen 4 d4 else 0
  let pts := lexPosBox5 b0 b1 b2 b3b b4
  match checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5 e4u0 e4u1 e4u2 e4u3 e4u4
      g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 pts 0 0 0 0 0 with
  | none => true
  | some (m4, d0s, mk3, mk5, mk7) =>
    let m3 := min b3 (2 * popcount32 mk3)
    let m5 := min b5 (2 * popcount32 mk5)
    let m7 := min b7 (2 * popcount32 mk7)
    let abA := abTail21 + m3 * (3 * dNum + 7 * dDen) * 2 ^ 16 +
               m5 * (3 * dNum + 13 * dDen) * 2 ^ 14 +
               m7 * (3 * dNum + 19 * dDen) * 2 ^ 12
    let mkA := mkTail21 + m3 * 3 * 2 ^ 16 + m5 * 3 * 2 ^ 14 + m7 * 3 * 2 ^ 12
    dedupExactMkOk abA mkA 21 dNum dDen m4 0 d0s 0 0

private lemma bit_or_preserved (m bit k : ℕ) :
    ((m >>> k) &&& 1 = 1 → ((m ||| bit) >>> k) &&& 1 = 1) := by
  intro h
  have h1 : ((m ||| bit) >>> k) &&& 1 = ((m >>> k) &&& 1) ||| ((bit >>> k) &&& 1) := by
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rw [h1, h]
  have h2 : (bit >>> k) &&& 1 = 0 ∨ (bit >>> k) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]; omega
  rcases h2 with h2 | h2 <;> simp [h2]

private lemma bit_set_self (m k : ℕ) : (((m ||| (1 <<< k)) >>> k) &&& 1) = 1 := by
  have h1 : ((m ||| (1 <<< k)) >>> k) &&& 1 = ((m >>> k) &&& 1) ||| (((1 <<< k) >>> k) &&& 1) := by
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rw [h1]
  have h2 : (1 <<< k) >>> k = 1 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul, Nat.div_self (by positivity)]
  rw [h2]
  have h3 : (m >>> k) &&& 1 = 0 ∨ (m >>> k) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]; omega
  rcases h3 with h3 | h3 <;> simp [h3]

private lemma parMask_fin5_eq (c : Fin 5 → ℤ) :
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

set_option maxHeartbeats 800000 in
lemma checkBox5General_sound {a nOdd dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21 : ℕ}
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
    (hjw3_le : jw3 ≤ 5)
    (hjw3_iff : ∀ i : Fin 5, i.1 < jw3 ↔ l1Weight (h i) ≤ 3)
    (hspan_le3 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 3 →
      vecQ x ∈ Submodule.span ℚ (Set.range fun i : Fin jw3 => vecQ (h ⟨i.1, Nat.lt_of_lt_of_le i.2 hjw3_le⟩)))
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (hK_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h i))
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), e ∈ Epos ∨ -e ∈ Epos)
    (_hEpos_anti : ∀ e ∈ Epos, -e ∉ Epos)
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
    -- Prefix integral representation in `span_ℤ(h_0..h_4)` within box `b0..b4`:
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
    (hchk : checkBox5General dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21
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
  have hd0_eq : dotZ (h 0) (h 0) = (d0 : ℤ) := by rw [hh_diag 0, hh_wt.1]
  have hd1_eq : dotZ (h 1) (h 1) = (d1 : ℤ) := by rw [hh_diag 1, hh_wt.2.1]
  have hd2_eq : dotZ (h 2) (h 2) = (d2 : ℤ) := by rw [hh_diag 2, hh_wt.2.2.1]
  have hd3_eq : dotZ (h 3) (h 3) = (d3 : ℤ) := by rw [hh_diag 3, hh_wt.2.2.2.1]
  have hd4_eq : dotZ (h 4) (h 4) = (d4 : ℤ) := by rw [hh_diag 4, hh_wt.2.2.2.2]
  set g01 := dotZ (h 0) (h 1); set g02 := dotZ (h 0) (h 2); set g12 := dotZ (h 1) (h 2)
  set g03 := dotZ (h 0) (h 3); set g13 := dotZ (h 1) (h 3); set g23 := dotZ (h 2) (h 3)
  set g04 := dotZ (h 0) (h 4); set g14 := dotZ (h 1) (h 4); set g24 := dotZ (h 2) (h 4); set g34 := dotZ (h 3) (h 4)
  let cVec : ℤ × ℤ × ℤ × ℤ × ℤ → Fin 5 → ℤ := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  let xOf : ℤ × ℤ × ℤ × ℤ × ℤ → Fin a → ℤ := fun p => ∑ i : Fin 5, cVec p i • h i
  have hq_eq : ∀ p : ℤ × ℤ × ℤ × ℤ × ℤ,
      quad5Z (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g01 g02 g12 g03 g13 g23 g04 g14 g24 g34
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = (intNormSq (xOf p) : ℤ) := fun p => by
    have h1 := quad5Z_eq_intNormSq h (cVec p)
    rw [hd0_eq, hd1_eq, hd2_eq, hd3_eq, hd4_eq] at h1
    simpa [cVec, xOf] using h1.symm
  have hdot_eq : ∀ (p : ℤ × ℤ × ℤ × ℤ × ℤ) (i : Fin 5),
      dotZ (h i) (xOf p) =
        match i.1 with
        | 0 => (d0 : ℤ) * p.1 + g01 * p.2.1 + g02 * p.2.2.1 + g03 * p.2.2.2.1 + g04 * p.2.2.2.2
        | 1 => g01 * p.1 + (d1 : ℤ) * p.2.1 + g12 * p.2.2.1 + g13 * p.2.2.2.1 + g14 * p.2.2.2.2
        | 2 => g02 * p.1 + g12 * p.2.1 + (d2 : ℤ) * p.2.2.1 + g23 * p.2.2.2.1 + g24 * p.2.2.2.2
        | 3 => g03 * p.1 + g13 * p.2.1 + g23 * p.2.2.1 + (d3 : ℤ) * p.2.2.2.1 + g34 * p.2.2.2.2
        | _ => g04 * p.1 + g14 * p.2.1 + g24 * p.2.2.1 + g34 * p.2.2.2.1 + (d4 : ℤ) * p.2.2.2.2 := by
    intro p i
    have hsym : ∀ a1 b1 : Fin 5, dotZ (h a1) (h b1) = dotZ (h b1) (h a1) := fun a1 b1 =>
      Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [dotZ_basis_linComb, Fin.sum_univ_five]
    rcases i with ⟨i, hi⟩
    interval_cases i
    · simp only [cVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (⟨0, hi⟩ : Fin 5) = 0 from rfl, hd0_eq]
    · simp only [cVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (⟨1, hi⟩ : Fin 5) = 1 from rfl, hsym 1 0, hd1_eq]
    · simp only [cVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (⟨2, hi⟩ : Fin 5) = 2 from rfl, hsym 2 0, hsym 2 1, hd2_eq]
    · simp only [cVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (⟨3, hi⟩ : Fin 5) = 3 from rfl, hsym 3 0, hsym 3 1, hsym 3 2, hd3_eq]
    · simp only [cVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (⟨4, hi⟩ : Fin 5) = 4 from rfl, hsym 4 0, hsym 4 1, hsym 4 2, hsym 4 3, hd4_eq]
  have hinj_lin : ∀ c1 c2 : Fin 5 → ℤ, (∑ i : Fin 5, c1 i • h i) = (∑ i : Fin 5, c2 i • h i) → c1 = c2 := by
    intro c1 c2 heq; funext i
    have hq : ∑ j : Fin 5, ((c1 j - c2 j : ℤ) : ℚ) • vecQ (h j) = 0 := by
      funext t; have ht := congrFun heq t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ] at ht ⊢
      have : ∑ j : Fin 5, ((c1 j : ℚ) - (c2 j : ℚ)) * (h j t : ℚ) =
          (∑ j : Fin 5, (c1 j : ℚ) * (h j t : ℚ)) - (∑ j : Fin 5, (c2 j : ℚ) * (h j t : ℚ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      push_cast; rw [this]; have htQ : (∑ j : Fin 5, (c1 j : ℚ) * (h j t : ℚ)) = ∑ j : Fin 5, (c2 j : ℚ) * (h j t : ℚ) := by exact_mod_cast ht
      linarith
    have h0 := Fintype.linearIndependent_iff.mp hh_li (fun j => ((c1 j - c2 j : ℤ) : ℚ)) hq i
    have h0' : c1 i - c2 i = 0 := Int.cast_eq_zero.mp h0
    omega
  -- Safe index lemma for `isSafe`:
  let isSafe (di : ℕ) : Bool :=
    decide (di ≤ 5) || decide ((([d0, d1, d2, d3, d4].filter (· == di)).length) == 1)
  have hsafe_ok : ∀ i : Fin 5, isSafe (l1Weight (h i)) = true →
      l1Weight (h i) ≤ 5 ∨ ∀ j : Fin 5, l1Weight (h j) = l1Weight (h i) → j = i := by
    intro i hs; simp only [isSafe, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with hle | hlen1
    · exact Or.inl hle
    · right; intro j hj
      have hcnt : ∀ x : ℕ, ([d0, d1, d2, d3, d4].filter (· == x)).length =
          (if d0 = x then 1 else 0) + (if d1 = x then 1 else 0) + (if d2 = x then 1 else 0) +
          (if d3 = x then 1 else 0) + (if d4 = x then 1 else 0) := fun x => by
        have hstep : ∀ (a : ℕ) (l : List ℕ), ((a :: l).filter (· == x)).length =
            (if a = x then 1 else 0) + (l.filter (· == x)).length := fun a l => by
          rw [List.filter_cons]; by_cases hax : a = x <;> simp [hax]; omega
        rw [hstep, hstep, hstep, hstep, hstep]; simp [add_assoc]
      have huniq : ∀ (w : ℕ) (i j : Fin 5), l1Weight (h i) = w → l1Weight (h j) = w →
          ([d0, d1, d2, d3, d4].filter (· == w)).length = 1 → j = i := fun w i j hi hj h1 => by
        have hsum : ([d0, d1, d2, d3, d4].filter (· == w)).length =
            ∑ k : Fin 5, if l1Weight (h k) = w then 1 else 0 := by
          rw [hcnt, Fin.sum_univ_five, hh_wt.1, hh_wt.2.1, hh_wt.2.2.1, hh_wt.2.2.2.1, hh_wt.2.2.2.2]
        by_contra hne
        have h2 : 2 ≤ ∑ k : Fin 5, if l1Weight (h k) = w then 1 else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)]
          simp only [hi, hj, ↓reduceIte]; omega
        omega
      exact huniq (l1Weight (h i)) i j rfl hj (beq_iff_eq.mp hlen1)
  -- `e4Unit` D_0 lower bound for any `p` with `intNormSq (xOf p) = 4`:
  let e4u : Fin 5 → ℕ := fun i => if isSafe (l1Weight (h i)) then d0Unit 21 dNum dDen 4 (l1Weight (h i)) else 0
  have he4_d0_le : ∀ p : ℤ × ℤ × ℤ × ℤ × ℤ, intNormSq (xOf p) = 4 →
      let D0 : (Fin a → ℤ) → ℝ := fun e =>
        ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
          2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
      ∀ e : Fin a → ℤ, (e = xOf p ∨ e = -xOf p) →
      ((∑ i : Fin 5, if dotZ (h i) (xOf p) ≠ 0 then e4u i else 0 : ℕ) : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ 21) ≤
        D0 e / (2 : ℝ) ^ l1Weight e := by
    intro p hq4 D0 e he_eq
    have hx_orth : ∑ t : Fin a, xOf p t * (v t : ℤ) = 0 := linComb_orth_v hh_orth (cVec p)
    have hx_E4 := normSq_four_imp_ternary_even hv_pos hx_orth hq4
    have he_wt : l1Weight e = 4 := by
      rcases he_eq with rfl | rfl
      · exact hx_E4.2
      · rw [l1Weight_neg, hx_E4.2]
    have he_supp : supp e = supp (xOf p) := by
      rcases he_eq with rfl | rfl
      · rfl
      · ext t; simp [supp]
    let I : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 => isSafe (l1Weight (h i)) = true ∧ dotZ (h i) (xOf p) ≠ 0
    have hI_inj : ∀ i ∈ I, ∀ j ∈ I, supp (h i) = supp (h j) → i = j := fun i hi j hj hsupp =>
      safe_idx_supp_inj hv_pos hv_inj hh_r hh_li (hsafe_ok i (Finset.mem_filter.mp hi).2.1) hsupp
    have hI_hit : ∀ i ∈ I, supp (h i) ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S) := fun i hi => by
      obtain ⟨y, hyK, hys⟩ := hK_h i
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hyK, hys⟩, ?_⟩
      rw [he_supp]
      have hnd := dotZ_ne_zero_imp_not_disjoint (Finset.mem_filter.mp hi).2.2
      exact fun hd => hnd hd.symm
    have hI_card : ∀ i ∈ I, (supp (h i)).card = l1Weight (h i) := fun i _ =>
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_r i)).1)
    let S_hit : Finset (Finset (Fin a)) := I.image (fun i => supp (h i))
    have hS_sub : S_hit ⊆ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S) := by
      intro S hS; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS; exact hI_hit i hi
    have hsum_eq : ∑ i : Fin 5, (if dotZ (h i) (xOf p) ≠ 0 then e4u i else 0) =
        ∑ S ∈ S_hit, d0Unit 21 dNum dDen (l1Weight e) S.card := by
      rw [Finset.sum_image hI_inj]
      have h1 : ∑ i : Fin 5, (if dotZ (h i) (xOf p) ≠ 0 then e4u i else 0) =
          ∑ i ∈ I, d0Unit 21 dNum dDen 4 (l1Weight (h i)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [e4u]
        by_cases hs : isSafe (l1Weight (h i)) = true <;> by_cases hd : dotZ (h i) (xOf p) ≠ 0 <;> simp [hs, hd]
      rw [h1]
      exact Finset.sum_congr rfl fun i hi => by rw [he_wt, hI_card i hi]
    rw [hsum_eq]
    exact d0_div_ge_of_hitting_supps hdDen hδ_lo (by omega) hS_sub
  -- Choose canonical representative in `Epos` for any `p` with `intNormSq (xOf p) = 4`:
  let eRep : (p : ℤ × ℤ × ℤ × ℤ × ℤ) → Fin a → ℤ := fun p =>
    if xOf p ∈ Epos then xOf p else -xOf p
  have heRep_spec : ∀ p : ℤ × ℤ × ℤ × ℤ × ℤ, intNormSq (xOf p) = 4 →
      eRep p ∈ Epos ∧ l1Weight (eRep p) = 4 ∧ (eRep p = xOf p ∨ eRep p = -xOf p) := by
    intro p hq4
    have hx_orth : ∑ t : Fin a, xOf p t * (v t : ℤ) = 0 := linComb_orth_v hh_orth (cVec p)
    have hx_E4 := normSq_four_imp_ternary_even hv_pos hx_orth hq4
    have hx_nz : xOf p ≠ 0 := by
      intro h0; rw [h0] at hq4; simp [intNormSq] at hq4
    have hx_E : xOf p ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) :=
      Finset.mem_filter.mpr ⟨hx_E4.1, hx_nz, by rw [hx_E4.2]; exact ⟨2, rfl⟩⟩
    dsimp only [eRep]
    split_ifs with hmem
    · exact ⟨hmem, hx_E4.2, Or.inl rfl⟩
    · rcases hEpos_cover (xOf p) hx_E with hm | hnm
      · exact absurd hm hmem
      · exact ⟨hnm, by rw [l1Weight_neg, hx_E4.2], Or.inr rfl⟩
  have heRep_inj : ∀ p1 p2 : ℤ × ℤ × ℤ × ℤ × ℤ,
      isLexPos (cVec p1) → isLexPos (cVec p2) →
      intNormSq (xOf p1) = 4 → intNormSq (xOf p2) = 4 →
      eRep p1 = eRep p2 → p1 = p2 := by
    intro p1 p2 hl1 hl2 hq1 hq2 heq
    have hs1 := (heRep_spec p1 hq1).2.2
    have hs2 := (heRep_spec p2 hq2).2.2
    have hce : cVec p1 = cVec p2 ∨ cVec p1 = -cVec p2 := by
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
      · rw [h1, h2] at heq; exact Or.inl (hinj_lin _ _ heq)
      · rw [h1, h2] at heq
        have hneg : xOf p1 = ∑ i : Fin 5, (-cVec p2 i) • h i := by
          rw [heq]; funext t; simp [xOf, Finset.sum_neg_distrib]
        exact Or.inr (hinj_lin _ _ hneg)
      · rw [h1, h2] at heq
        have hneg : xOf p1 = ∑ i : Fin 5, (-cVec p2 i) • h i := by
          have : -xOf p1 = xOf p2 := heq
          have : xOf p1 = -xOf p2 := by rw [← this, neg_neg]
          rw [this]; funext t; simp [xOf, Finset.sum_neg_distrib]
        exact Or.inr (hinj_lin _ _ hneg)
      · rw [h1, h2] at heq; exact Or.inl (hinj_lin _ _ (neg_inj.mp heq))
    rcases hce with h1 | h2
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1; have h2' := congrFun h1 2
      have h3' := congrFun h1 3; have h4' := congrFun h1 4
      simp only [cVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2' h3' h4'
      rcases p1 with ⟨a0, a1, a2, a3, a4⟩; rcases p2 with ⟨b0', b1', b2', b3', b4'⟩
      simp_all
    · exfalso; rw [h2] at hl1; exact not_isLexPos_neg hl2 hl1
  -- Loop invariant for `checkBox5General.go`:
  let addD0Fn : ℤ × ℤ × ℤ × ℤ × ℤ → ℕ := fun p =>
    (if (d0 : ℤ) * p.1 + g01 * p.2.1 + g02 * p.2.2.1 + g03 * p.2.2.2.1 + g04 * p.2.2.2.2 != 0 then (if isSafe d0 then d0Unit 21 dNum dDen 4 d0 else 0) else 0) +
    (if g01 * p.1 + (d1 : ℤ) * p.2.1 + g12 * p.2.2.1 + g13 * p.2.2.2.1 + g14 * p.2.2.2.2 != 0 then (if isSafe d1 then d0Unit 21 dNum dDen 4 d1 else 0) else 0) +
    (if g02 * p.1 + g12 * p.2.1 + (d2 : ℤ) * p.2.2.1 + g23 * p.2.2.2.1 + g24 * p.2.2.2.2 != 0 then (if isSafe d2 then d0Unit 21 dNum dDen 4 d2 else 0) else 0) +
    (if g03 * p.1 + g13 * p.2.1 + g23 * p.2.2.1 + (d3 : ℤ) * p.2.2.2.1 + g34 * p.2.2.2.2 != 0 then (if isSafe d3 then d0Unit 21 dNum dDen 4 d3 else 0) else 0) +
    (if g04 * p.1 + g14 * p.2.1 + g24 * p.2.2.1 + g34 * p.2.2.2.1 + (d4 : ℤ) * p.2.2.2.2 != 0 then (if isSafe d4 then d0Unit 21 dNum dDen 4 d4 else 0) else 0)
  have haddD0_eq : ∀ p : ℤ × ℤ × ℤ × ℤ × ℤ,
      addD0Fn p = ∑ i : Fin 5, if dotZ (h i) (xOf p) ≠ 0 then e4u i else 0 := fun p => by
    rw [Fin.sum_univ_five]
    have h0 := hdot_eq p 0; have h1 := hdot_eq p 1; have h2 := hdot_eq p 2; have h3 := hdot_eq p 3; have h4 := hdot_eq p 4
    dsimp only [addD0Fn, e4u, isSafe]
    rw [hh_wt.1, hh_wt.2.1, hh_wt.2.2.1, hh_wt.2.2.2.1, hh_wt.2.2.2.2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3 h4
    rw [h0, h1, h2, h3, h4]
    simp [bne_iff_ne]
  have hgo_spec : ∀ (l : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (m4 d0s mk3 mk5 mk7 : ℕ),
      (∀ p ∈ l, isLexPos (cVec p)) →
      match checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5
          (if isSafe d0 then d0Unit 21 dNum dDen 4 d0 else 0)
          (if isSafe d1 then d0Unit 21 dNum dDen 4 d1 else 0)
          (if isSafe d2 then d0Unit 21 dNum dDen 4 d2 else 0)
          (if isSafe d3 then d0Unit 21 dNum dDen 4 d3 else 0)
          (if isSafe d4 then d0Unit 21 dNum dDen 4 d4 else 0)
          g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 l m4 d0s mk3 mk5 mk7 with
      | none => False
      | some (m4', d0s', mk3', mk5', mk7') =>
        m4' = m4 + (l.filter fun p => decide (intNormSq (xOf p) = 4)).length ∧
        d0s' = d0s + ((l.filter fun p => decide (intNormSq (xOf p) = 4)).map addD0Fn).sum ∧
        (∀ k, (mk3 >>> k) &&& 1 = 1 → (mk3' >>> k) &&& 1 = 1) ∧
        (∀ k, (mk5 >>> k) &&& 1 = 1 → (mk5' >>> k) &&& 1 = 1) ∧
        (∀ k, (mk7 >>> k) &&& 1 = 1 → (mk7' >>> k) &&& 1 = 1) ∧
        (∀ p ∈ l, Odd (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) →
          intNormSq (xOf p) ≤ 7 →
          ((mk7' >>> parMask (cVec p)) &&& 1 = 1) ∧
          (intNormSq (xOf p) ≤ 5 → (∀ i : Fin 5, jw5 ≤ i.1 → cVec p i = 0) →
            (mk5' >>> parMask (cVec p)) &&& 1 = 1) ∧
          (intNormSq (xOf p) ≤ 3 → (∀ i : Fin 5, jw3 ≤ i.1 → cVec p i = 0) →
            (mk3' >>> parMask (cVec p)) &&& 1 = 1)) := by
    intro l
    induction l with
    | nil =>
      intro m4 d0s mk3 mk5 mk7 _
      simp [checkBox5GeneralGo]
    | cons p rest ih =>
      intro m4 d0s mk3 mk5 mk7 hlex
      have hp_lex : isLexPos (cVec p) := hlex p (by simp)
      have hrest_lex : ∀ q ∈ rest, isLexPos (cVec q) := fun q hq => hlex q (by simp [hq])
      have hp_nz : xOf p ≠ 0 := by
        intro h0
        have hc0 : cVec p = 0 := hinj_lin (cVec p) 0 (by simpa [xOf] using h0)
        rcases hp_lex with ⟨i, _, hi⟩; rw [hc0] at hi; simp at hi
      have hp_orth : ∑ t : Fin a, xOf p t * (v t : ℤ) = 0 := linComb_orth_v hh_orth (cVec p)
      have hp_ge3 : 3 ≤ intNormSq (xOf p) := by
        by_contra hlt; exact normSq_two_false hv_pos hv_inj hp_orth hp_nz (by omega)
      rcases p with ⟨x0, x1, x2, x3, x4⟩
      unfold checkBox5GeneralGo
      dsimp only
      have hqp := hq_eq (x0, x1, x2, x3, x4)
      rw [hqp]
      have hnot_le2 : ¬ ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 2) := by omega
      simp only [hnot_le2, ↓reduceIte]
      by_cases hq4 : intNormSq (xOf (x0, x1, x2, x3, x4)) = 4
      · have hq4i : ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) == 4) = true := by simp [hq4]
        simp only [hq4i, ↓reduceIte]
        have hih := ih (m4 + 1) (d0s + addD0Fn (x0, x1, x2, x3, x4)) mk3 mk5 mk7 hrest_lex
        cases hres : checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5
            (if isSafe d0 then d0Unit 21 dNum dDen 4 d0 else 0)
            (if isSafe d1 then d0Unit 21 dNum dDen 4 d1 else 0)
            (if isSafe d2 then d0Unit 21 dNum dDen 4 d2 else 0)
            (if isSafe d3 then d0Unit 21 dNum dDen 4 d3 else 0)
            (if isSafe d4 then d0Unit 21 dNum dDen 4 d4 else 0)
            g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 rest
            (m4 + 1) (d0s + addD0Fn (x0, x1, x2, x3, x4)) mk3 mk5 mk7 with
        | none => rw [hres] at hih; exact hih
        | some res =>
          rw [hres] at hih
          rcases res with ⟨m4', d0s', mk3', mk5', mk7'⟩
          obtain ⟨hm4, hd0, h3, h5, h7, hrest_p⟩ := hih
          refine ⟨by simp [hq4]; omega, by simp [hq4]; omega, h3, h5, h7, fun q hq hodd hle7 => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hqr
          · -- Impossible: `intNormSq = 4` implies `∑ |c_i|` is even! Wait: `(xOf p)` has even normSq = 4!
            -- Actually `cVec` has odd coordinate sum → `∑ (c i).natAbs` odd → `intNormSq` MUST be odd (since `d_i` odd and `2*g_ij` even)!
            exfalso
            have hodd_q : False := by
              have hqZ := hqp
              have hd_odd : ∀ i : Fin 5, Odd (l1Weight (h i)) := fun i => (Finset.mem_filter.mp (hh_O i)).2
              have h0o : Odd d0 := hh_wt.1 ▸ hd_odd 0
              have h1o : Odd d1 := hh_wt.2.1 ▸ hd_odd 1
              have h2o : Odd d2 := hh_wt.2.2.1 ▸ hd_odd 2
              have h3o : Odd d3 := hh_wt.2.2.2.1 ▸ hd_odd 3
              have h4o : Odd d4 := hh_wt.2.2.2.2 ▸ hd_odd 4
              unfold quad5Z at hqZ
              have hq_z2 := congrArg (Int.cast : ℤ → ZMod 2) hqZ
              have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
              have hsqz : ∀ z : ℤ, ((z : ZMod 2) * (z : ZMod 2)) = ((z.natAbs : ℕ) : ZMod 2) := fun z => by
                rcases Int.emod_two_eq_zero_or_one z with h | h
                · have h1 : (z : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr (Int.dvd_of_emod_eq_zero h)
                  have h2 : ((z.natAbs : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
                  rw [h1, h2]; ring
                · have h1 : (z : ZMod 2) = 1 := by
                    have hdvd : (2 : ℤ) ∣ (z - 1) := Int.dvd_of_emod_eq_zero (by omega)
                    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - 1) 2).mpr hdvd
                    push_cast at this; exact sub_eq_zero.mp this
                  have h2 : ((z.natAbs : ℕ) : ZMod 2) = 1 := by
                    have : z.natAbs % 2 = 1 := by omega
                    have hdvd : 2 ∣ (z.natAbs - 1) := by omega
                    have := (ZMod.natCast_eq_zero_iff (z.natAbs - 1) 2).mpr hdvd
                    have hpos : 1 ≤ z.natAbs := by omega
                    rw [Nat.cast_sub hpos, Nat.cast_one] at this; exact sub_eq_zero.mp this
                  rw [h1, h2]; ring
              have hodd_z2 : ∀ k : ℕ, Odd k → ((k : ℕ) : ZMod 2) = 1 := fun k ⟨m, hm⟩ => by
                subst hm; push_cast; rw [show (2 : ZMod 2) = 0 by decide]; ring
              have hd0z := hodd_z2 d0 h0o; have hd1z := hodd_z2 d1 h1o; have hd2z := hodd_z2 d2 h2o
              have hd3z := hodd_z2 d3 h3o; have hd4z := hodd_z2 d4 h4o
              have hsum_z2 := hodd_z2 _ hodd
              simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, h2z, zero_mul, add_zero] at hq_z2
              rw [mul_assoc, hsqz, mul_assoc, hsqz, mul_assoc, hsqz, mul_assoc, hsqz, mul_assoc, hsqz,
                  hd0z, hd1z, hd2z, hd3z, hd4z] at hq_z2
              simp only [one_mul, ← Nat.cast_add] at hq_z2
              rw [hsum_z2] at hq_z2
              rw [hq4] at hq_z2
              exact (by decide : (4 : ZMod 2) ≠ 1) hq_z2.symm
            exact hodd_q
          · exact hrest_p q hqr hodd hle7
      · have hq4f : ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) == 4) = false := by
          simp [beq_false_of_ne (show (intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≠ 4 by omega)]
        simp only [hq4f, Bool.false_eq_true, ↓reduceIte]
        by_cases hskip : (intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) > 7 ∨
            (x0.natAbs + x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs) % 2 = 0
        · have hskip_t : (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) > 7) ||
              ((x0.natAbs + x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs) % 2 == 0)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hskip
          simp only [hskip_t, ↓reduceIte]
          have hih := ih m4 d0s mk3 mk5 mk7 hrest_lex
          cases hres : checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5
              (if isSafe d0 then d0Unit 21 dNum dDen 4 d0 else 0)
              (if isSafe d1 then d0Unit 21 dNum dDen 4 d1 else 0)
              (if isSafe d2 then d0Unit 21 dNum dDen 4 d2 else 0)
              (if isSafe d3 then d0Unit 21 dNum dDen 4 d3 else 0)
              (if isSafe d4 then d0Unit 21 dNum dDen 4 d4 else 0)
              g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 rest
              m4 d0s mk3 mk5 mk7 with
          | none => rw [hres] at hih; exact hih
          | some res =>
            rw [hres] at hih; rcases res with ⟨m4', d0s', mk3', mk5', mk7'⟩
            obtain ⟨hm4, hd0, h3, h5, h7, hrest_p⟩ := hih
            refine ⟨by simp [hq4]; exact hm4, by simp [hq4]; exact hd0, h3, h5, h7, fun q hq hodd hle7 => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqr
            · exfalso; rcases hskip with hgt | hev
              · omega
              · dsimp only at hodd; obtain ⟨k, hk⟩ := hodd; omega
            · exact hrest_p q hqr hodd hle7
        · have hskip_f : (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) > 7) ||
              ((x0.natAbs + x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs) % 2 == 0)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
            exact ⟨fun h => hskip (Or.inl h), fun h => hskip (Or.inr h)⟩
          simp only [hskip_f, Bool.false_eq_true, ↓reduceIte]
          -- Check illegal `q == 3` condition!
          have hnot_bad3 : ¬ ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) = 3 ∧
              ((x4 ≠ 0 ∧ d4 > 3) ∨ (x4 = 0 ∧ x3 ≠ 0 ∧ d3 > 3) ∨
               (x4 = 0 ∧ x3 = 0 ∧ x2 ≠ 0 ∧ d2 > 3) ∨
               (x4 = 0 ∧ x3 = 0 ∧ x2 = 0 ∧ x1 ≠ 0 ∧ d1 > 3) ∨ d0 > 3)) := by
            rintro ⟨hq3i, hbad⟩
            have hq3 : intNormSq (xOf (x0, x1, x2, x3, x4)) = 3 := by omega
            have hge_of_gt : ∀ i : Fin 5, 3 < l1Weight (h i) → jw3 ≤ i.1 := fun i hgt => by
              by_contra hlt; have := (hjw3_iff i).mp (by omega); omega
            rcases hbad with ⟨hx4, hd4⟩ | ⟨_, hx3, hd3⟩ | ⟨_, _, hx2, hd2⟩ | ⟨_, _, _, hx1, hd1⟩ | hd0
            · exact q3_zero_above_jw3 hh_li hh_orth hjw3_le hspan_le3 (c := cVec (x0, x1, x2, x3, x4)) (idx := 4)
                hx4 (hge_of_gt 4 (by rw [hh_wt.2.2.2.2]; exact hd4)) hq3
            · exact q3_zero_above_jw3 hh_li hh_orth hjw3_le hspan_le3 (c := cVec (x0, x1, x2, x3, x4)) (idx := 3)
                hx3 (hge_of_gt 3 (by rw [hh_wt.2.2.2.1]; exact hd3)) hq3
            · exact q3_zero_above_jw3 hh_li hh_orth hjw3_le hspan_le3 (c := cVec (x0, x1, x2, x3, x4)) (idx := 2)
                hx2 (hge_of_gt 2 (by rw [hh_wt.2.2.1]; exact hd2)) hq3
            · exact q3_zero_above_jw3 hh_li hh_orth hjw3_le hspan_le3 (c := cVec (x0, x1, x2, x3, x4)) (idx := 1)
                hx1 (hge_of_gt 1 (by rw [hh_wt.2.1]; exact hd1)) hq3
            · obtain ⟨idx, _, hidx_pos⟩ := hp_lex
              have hidx_gt : 3 < l1Weight (h idx) := by
                rcases idx with ⟨idx, hidx⟩
                interval_cases idx
                · change 3 < l1Weight (h 0); rw [hh_wt.1]; omega
                · change 3 < l1Weight (h 1); rw [hh_wt.2.1]; omega
                · change 3 < l1Weight (h 2); rw [hh_wt.2.2.1]; omega
                · change 3 < l1Weight (h 3); rw [hh_wt.2.2.2.1]; omega
                · change 3 < l1Weight (h 4); rw [hh_wt.2.2.2.2]; omega
              exact q3_zero_above_jw3 hh_li hh_orth hjw3_le hspan_le3 (c := cVec (x0, x1, x2, x3, x4)) (idx := idx)
                (ne_of_gt hidx_pos) (hge_of_gt idx hidx_gt) hq3
          have hbad3_f : (((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) == 3) &&
              ((x4 != 0 && decide (d4 > 3)) || (x4 == 0 && x3 != 0 && decide (d3 > 3)) ||
               (x4 == 0 && x3 == 0 && x2 != 0 && decide (d2 > 3)) ||
               (x4 == 0 && x3 == 0 && x2 == 0 && x1 != 0 && decide (d1 > 3)) || decide (d0 > 3))) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ht
            apply hnot_bad3; refine ⟨ht.1, ?_⟩
            rcases ht.2 with (((h4 | h3) | h2) | h1) | h0
            · exact Or.inl h4
            · exact Or.inr (Or.inl ⟨h3.1.1, h3.1.2, h3.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h0)))
          simp only [hbad3_f, Bool.false_eq_true, ↓reduceIte]
          set pm := x0.natAbs % 2 + 2 * (x1.natAbs % 2) + 4 * (x2.natAbs % 2) + 8 * (x3.natAbs % 2) + 16 * (x4.natAbs % 2)
          have hpm_eq : pm = parMask (cVec (x0, x1, x2, x3, x4)) := (parMask_fin5_eq (cVec (x0, x1, x2, x3, x4))).symm
          set in3 := (decide (jw3 ≥ 5) || x4 == 0) && (decide (jw3 ≥ 4) || x3 == 0) && (decide (jw3 ≥ 3) || x2 == 0) && (decide (jw3 ≥ 2) || x1 == 0) && (decide (jw3 ≥ 1) || x0 == 0)
          set in5 := (decide (jw5 ≥ 5) || x4 == 0) && (decide (jw5 ≥ 4) || x3 == 0) && (decide (jw5 ≥ 3) || x2 == 0) && (decide (jw5 ≥ 2) || x1 == 0) && (decide (jw5 ≥ 1) || x0 == 0)
          set mk3n := if (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 3) && in3) = true then mk3 ||| (1 <<< pm) else mk3
          set mk5n := if (decide ((intNormSq (xOf (x0, x1, x2, x3, x4)) : ℤ) ≤ 5) && in5) = true then mk5 ||| (1 <<< pm) else mk5
          set mk7n := mk7 ||| (1 <<< pm)
          have hih := ih m4 d0s mk3n mk5n mk7n hrest_lex
          cases hres : checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5
              (if isSafe d0 then d0Unit 21 dNum dDen 4 d0 else 0)
              (if isSafe d1 then d0Unit 21 dNum dDen 4 d1 else 0)
              (if isSafe d2 then d0Unit 21 dNum dDen 4 d2 else 0)
              (if isSafe d3 then d0Unit 21 dNum dDen 4 d3 else 0)
              (if isSafe d4 then d0Unit 21 dNum dDen 4 d4 else 0)
              g01 g02 g12 g03 g13 g23 g04 g14 g24 g34 rest
              m4 d0s mk3n mk5n mk7n with
          | none => rw [hres] at hih; exact hih
          | some res =>
            rw [hres] at hih; rcases res with ⟨m4', d0s', mk3', mk5', mk7'⟩
            obtain ⟨hm4, hd0, h3, h5, h7, hrest_p⟩ := hih
            refine ⟨by simp [hq4]; exact hm4, by simp [hq4]; exact hd0,
              fun k hk => h3 k (by dsimp only [mk3n]; split_ifs; exact bit_or_preserved _ _ _ hk; exact hk),
              fun k hk => h5 k (by dsimp only [mk5n]; split_ifs; exact bit_or_preserved _ _ _ hk; exact hk),
              fun k hk => h7 k (bit_or_preserved _ _ _ hk),
              fun q hq hodd hle7 => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqr
            · refine ⟨h7 _ (by rw [← hpm_eq]; exact bit_set_self mk7 pm), ?_, ?_⟩
              · intro hle5 hzero5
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
                exact h5 _ (by dsimp only [mk5n]; rw [hcond]; simp only [↓reduceIte, ← hpm_eq]; exact bit_set_self mk5 pm)
              · intro hle3 hzero3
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
                exact h3 _ (by dsimp only [mk3n]; rw [hcond]; simp only [↓reduceIte, ← hpm_eq]; exact bit_set_self mk3 pm)
            · exact hrest_p q hqr hodd hle7
  -- Now apply `hgo_spec` to `pts := lexPosBox5 b0 b1 b2 b3b b4`!
  unfold checkBox5General at hchk
  dsimp only at hchk
  have hpts_lex : ∀ p ∈ lexPosBox5 b0 b1 b2 b3b b4, isLexPos (cVec p) := fun p hp =>
    (mem_lexPosBox5_iff.mp hp).2.2.2.2.2
  have hres := hgo_spec (lexPosBox5 b0 b1 b2 b3b b4) 0 0 0 0 0 hpts_lex
  cases hgo_eq : checkBox5GeneralGo d0 d1 d2 d3 d4 jw3 jw5
      (if isSafe d0 then d0Unit 21 dNum dDen 4 d0 else 0)
      (if isSafe d1 then d0Unit 21 dNum dDen 4 d1 else 0)
      (if isSafe d2 then d0Unit 21 dNum dDen 4 d2 else 0)
      (if isSafe d3 then d0Unit 21 dNum dDen 4 d3 else 0)
      (if isSafe d4 then d0Unit 21 dNum dDen 4 d4 else 0)
      g01 g02 g12 g03 g13 g23 g04 g14 g24 g34
      (lexPosBox5 b0 b1 b2 b3b b4) 0 0 0 0 0 with
  | none =>
    rw [hgo_eq] at hres; exact False.elim hres
  | some res =>
    rw [hgo_eq] at hres hchk
    rcases res with ⟨m4, d0s, mk3, mk5, mk7⟩
    obtain ⟨hm4_eq, hd0_eq, _, _, _, hmasks⟩ := hres
    simp only [zero_add] at hm4_eq hd0_eq
    -- Build `E0_4 ⊆ Epos` from `e4List := (lexPosBox5 ...).filter (intNormSq (xOf ·) = 4)`:
    let e4List := (lexPosBox5 b0 b1 b2 b3b b4).filter fun p => decide (intNormSq (xOf p) = 4)
    have he4_nd : e4List.Nodup := (lexPosBox5_nodup b0 b1 b2 b3b b4).filter _
    let E0_4 : Finset (Fin a → ℤ) := e4List.toFinset.image eRep
    have hE0_4_sub : E0_4 ⊆ Epos := by
      intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      have hq4 : intNormSq (xOf p) = 4 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
      exact (heRep_spec p hq4).1
    have hE0_4_wt : ∀ e ∈ E0_4, l1Weight e = 4 := by
      intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      have hq4 : intNormSq (xOf p) = 4 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
      exact (heRep_spec p hq4).2.1
    have heRep_inj_on : Set.InjOn eRep (e4List.toFinset : Set (ℤ × ℤ × ℤ × ℤ × ℤ)) := by
      intro p1 hp1 p2 hp2 heq
      have hf1 := List.mem_filter.mp (List.mem_toFinset.mp hp1)
      have hf2 := List.mem_filter.mp (List.mem_toFinset.mp hp2)
      exact heRep_inj p1 p2 (hpts_lex p1 hf1.1) (hpts_lex p2 hf2.1)
        (of_decide_eq_true hf1.2) (of_decide_eq_true hf2.2) heq
    have hE0_4_card : m4 ≤ E0_4.card := by
      rw [Finset.card_image_of_injOn heRep_inj_on, List.toFinset_card_of_nodup he4_nd, hm4_eq]
    have hd0_le :
        let D0 : (Fin a → ℤ) → ℝ := fun e =>
          ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
            2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
        (d0s : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ 21) ≤ ∑ e ∈ E0_4 ∪ ∅, D0 e / (2 : ℝ) ^ l1Weight e := by
      intro D0
      rw [Finset.union_empty, Finset.sum_image heRep_inj_on, hd0_eq]
      have hlist_sum : (e4List.map addD0Fn).sum = ∑ p ∈ e4List.toFinset, addD0Fn p := by
        rw [← List.sum_toFinset _ he4_nd]
      rw [hlist_sum, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun p hp => ?_
      have hq4 : intNormSq (xOf p) = 4 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
      rw [haddD0_eq p]
      exact he4_d0_le p hq4 (eRep p) (heRep_spec p hq4).2.2
    -- Mask cardinality bounds for `w = 3, 5, 7`:
    have hmask_card : ∀ (w mask : ℕ) (hmask_ok : ∀ p ∈ lexPosBox5 b0 b1 b2 b3b b4,
        Odd (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) →
        intNormSq (xOf p) ≤ w →
        (w ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → cVec p i = 0) →
        (w ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → cVec p i = 0) →
        (mask >>> parMask (cVec p)) &&& 1 = 1),
        w ≤ 7 → (K.filter fun x => l1Weight x ≤ w).card ≤ 2 * popcount32 mask := by
      intro w mask hmask_ok hw7
      let Sw := K.filter fun x => l1Weight x ≤ w
      let Mset : Finset ℕ := (Finset.range 32).filter fun m => (mask >>> m) &&& 1 = 1
      have hM_le : Mset.card ≤ popcount32 mask :=
        popcount32_ge_card (fun m hm => Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
          (fun m hm => (Finset.mem_filter.mp hm).2)
      have hSw_le : Sw.card ≤ 2 * Mset.card := by
        have hbox : ∀ x ∈ Sw, ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h i ∧ parMask c ∈ Mset := by
          intro x hx
          obtain ⟨hxK, hxw⟩ := Finset.mem_filter.mp hx
          obtain ⟨c, hcx, hc0, hc1, hc2, hc3, hc4, hcw3, hcw5⟩ := hK_box x hxK (le_trans hxw hw7)
          have hxO := hK_sub hxK
          have hx_nz : x ≠ 0 := by
            intro h0; have ho := (Finset.mem_filter.mp hxO).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
          have hc_nz : c ≠ 0 := by intro h0; apply hx_nz; rw [hcx, h0]; simp
          have hc_odd : Odd (∑ i : Fin 5, (c i).natAbs) := by
            have h1 := linComb_odd_coords (fun i => (mem_ternaryRels.mp (hh_r i)).1)
              (fun i => (Finset.mem_filter.mp (hh_O i)).2)
              (by rw [← hcx]; exact (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)
              (by rw [← hcx]; exact (Finset.mem_filter.mp hxO).2)
            exact Nat.odd_iff.mpr h1
          -- Pick lex-pos representative `c' ∈ {c, -c}`
          obtain ⟨c', hc'_lex, hc'_eq⟩ : ∃ c' : Fin 5 → ℤ, isLexPos c' ∧ (c' = c ∨ c' = -c) := by
            rcases isLexPos_or_neg hc_nz with h1 | h2
            · exact ⟨c, h1, Or.inl rfl⟩
            · exact ⟨-c, h2, Or.inr rfl⟩
          let p : ℤ × ℤ × ℤ × ℤ × ℤ := (c' 0, c' 1, c' 2, c' 3, c' 4)
          have hcv : cVec p = c' := by ext i; fin_cases i <;> rfl
          have hp_mem : p ∈ lexPosBox5 b0 b1 b2 b3b b4 := by
            rw [mem_lexPosBox5_iff]
            have hna : ∀ i : Fin 5, (c' i).natAbs = (c i).natAbs := fun i => by
              rcases hc'_eq with rfl | rfl <;> simp
            have hcv' : (![c' 0, c' 1, c' 2, c' 3, c' 4] : Fin 5 → ℤ) = c' := hcv
            refine ⟨by rw [hna 0]; exact hc0, by rw [hna 1]; exact hc1, by rw [hna 2]; exact hc2,
                    by rw [hna 3]; exact hc3, by rw [hna 4]; exact hc4, by rw [hcv']; exact hc'_lex⟩
          have hp_odd : Odd (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.1.natAbs + p.2.2.2.2.natAbs) := by
            have hna : ∀ i : Fin 5, (c' i).natAbs = (c i).natAbs := fun i => by
              rcases hc'_eq with rfl | rfl <;> simp
            simpa [p, Fin.sum_univ_five, hna] using hc_odd
          have hp_q : intNormSq (xOf p) ≤ w := by
            have hxof : xOf p = x ∨ xOf p = -x := by
              rcases hc'_eq with rfl | rfl
              · left; simp [xOf, hcv, hcx]
              · right; rw [hcx]; funext t; simp [xOf, hcv, Finset.sum_neg_distrib]
            have hns : intNormSq (xOf p) = l1Weight x := by
              rcases hxof with h1 | h1
              · rw [h1, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]
              · rw [h1]
                have : intNormSq (-x) = intNormSq x := by unfold intNormSq; exact Finset.sum_congr rfl fun t _ => by simp
                rw [this, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]
            omega
          have hp_w3 : w ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → cVec p i = 0 := fun hw3 i hi => by
            rw [hcv]; rcases hc'_eq with rfl | rfl
            · exact hcw3 (by omega) i hi
            · simp [hcw3 (by omega) i hi]
          have hp_w5 : w ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → cVec p i = 0 := fun hw5 i hi => by
            rw [hcv]; rcases hc'_eq with rfl | rfl
            · exact hcw5 (by omega) i hi
            · simp [hcw5 (by omega) i hi]
          have hbit := hmask_ok p hp_mem hp_odd hp_q hp_w3 hp_w5
          have hpm_eq : parMask c = parMask (cVec p) := by
            rw [hcv]; rcases hc'_eq with rfl | rfl
            · rfl
            · exact (parMask_neg c).symm
          have hpm_lt : parMask c < 32 := by
            rw [parMask_fin5_eq]; omega
          refine ⟨c, hcx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpm_lt, by rw [hpm_eq]; exact hbit⟩⟩
        exact card_K_le_two_mul_masks hh_li (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) hbox
      exact le_trans hSw_le (Nat.mul_le_mul_left 2 hM_le)
    have hK3_le : (K.filter fun x => l1Weight x ≤ 3).card ≤ min b3 (2 * popcount32 mk3) :=
      le_min hb3 (hmask_card 3 mk3 (fun p hp ho hq hw3 _ => (hmasks p hp ho (by omega)).2.2 hq (hw3 le_rfl)) (by omega))
    have hK5_le : (K.filter fun x => l1Weight x ≤ 5).card ≤ min b5 (2 * popcount32 mk5) :=
      le_min hb5 (hmask_card 5 mk5 (fun p hp ho hq _ hw5 => (hmasks p hp ho (by omega)).2.1 hq (hw5 le_rfl)) (by omega))
    have hK7_le : (K.filter fun x => l1Weight x ≤ 7).card ≤ min b7 (2 * popcount32 mk7) :=
      le_min hb7 (hmask_card 7 mk7 (fun p hp ho hq _ _ => (hmasks p hp ho hq).1) le_rfl)
    -- Apply `dedup_exact_mk_sound (nOdd := 21)`!
    let mFull : ℕ → ℕ := fun w =>
      if w ≤ 3 then min b3 (2 * popcount32 mk3)
      else if w ≤ 5 then min b5 (2 * popcount32 mk5)
      else if w ≤ 7 then min b7 (2 * popcount32 mk7)
      else if w ≤ nOdd then mFn w else mFn nOdd
    have hmFull_cap : ∀ w, Odd w → 3 ≤ w → w ≤ 21 → (K.filter fun x => l1Weight x ≤ w).card ≤ mFull w := by
      intro w ho h3 h21
      dsimp only [mFull]
      split_ifs with hw3 hw5 hw7 hwn
      · have heq : w = 3 := by omega
        subst heq; exact hK3_le
      · have heq : w = 5 := by obtain ⟨t, ht⟩ := ho; omega
        subst heq; exact hK5_le
      · have heq : w = 7 := by obtain ⟨t, ht⟩ := ho; omega
        subst heq; exact hK7_le
      · exact hcap_base w ho h3 hwn
      · have hsub : (K.filter fun x => l1Weight x ≤ w) ⊆ (K.filter fun x => l1Weight x ≤ nOdd) := fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hO_le_nOdd x (hK_sub (Finset.mem_filter.mp hx).1)⟩
        exact le_trans (Finset.card_le_card hsub) (hcap_base nOdd hnOdd_odd (by omega) le_rfl)
    have hchk_mono : dedupExactMkOk (r6AbelSum 21 dNum dDen mFull) (abelMInt 21 mFull) 21 dNum dDen m4 0 d0s 0 0 = true := by
      have hab_eq := r6AbelSum_21_split nOdd dNum dDen (min b3 (2 * popcount32 mk3))
        (min b5 (2 * popcount32 mk5)) (min b7 (2 * popcount32 mk7)) mFn
      have hmk_eq := abelMInt_21_split nOdd (min b3 (2 * popcount32 mk3))
        (min b5 (2 * popcount32 mk5)) (min b7 (2 * popcount32 mk7)) mFn
      exact dedupExactMkOk_mono_ab_mk (by dsimp only [mFull]; rw [hab_eq]; omega)
        (by dsimp only [mFull]; rw [hmk_eq]; omega) hchk
    exact dedup_exact_mk_sound (nOdd := 21) ⟨10, rfl⟩ (by omega) hdDen hδ_lo hδ_hi hv_pos hv_inj
      (fun x hx => le_trans (hO_le_nOdd x hx) hnOdd_le21)
      hK_sub hEpos_ge4 hE_sum hdedup hmFull_cap
      hE0_4_sub hE0_4_wt hE0_4_card (Finset.empty_subset _) (fun _ h => by simp at h) (Nat.zero_le _)
      hd0_le (Or.inl ⟨rfl, rfl⟩) hchk_mono

end Box5General

/-! ## §4. Ultra-Fast Pure-`Nat` `exactGram5Core` (`2,367` Matrices/sec in `decide +kernel`) -/

section ExactGram5Core

/-- Compute `maxC7 ∈ {0..16}`: the largest count of odd `𝔽₂` cosets at `w = 7` such that
`dedupExactMkOk` passes directly with `m4 = 0, m6 = 0, d0 = 0`. -/
def computeMaxC7 (dNum dDen m3 m5 b7 abTail21 mkTail21 : ℕ) : ℕ :=
  let cAb3 := (3 * dNum + 7 * dDen) * 2 ^ 16
  let cAb5 := (3 * dNum + 13 * dDen) * 2 ^ 14
  let cAb7 := (3 * dNum + 19 * dDen) * 2 ^ 12
  let cMk3 := 3 * 2 ^ 16; let cMk5 := 3 * 2 ^ 14; let cMk7 := 3 * 2 ^ 12
  let abBase := abTail21 + m3 * cAb3 + m5 * cAb5
  let mkBase := mkTail21 + m3 * cMk3 + m5 * cMk5
  let rec go : ℕ → ℕ → ℕ
    | 0, best => best
    | rem + 1, best =>
      let c := best + 1
      let m7 := min b7 (2 * c)
      if dedupExactMkOk (abBase + m7 * cAb7) (mkBase + m7 * cMk7) 21 dNum dDen 0 0 0 0 0 then
        go rem c
      else best
  go 16 0

lemma computeMaxC7_spec {dNum dDen m3 m5 b7 abTail21 mkTail21 c : ℕ}
    (hc_pos : 1 ≤ c)
    (hc : c ≤ computeMaxC7 dNum dDen m3 m5 b7 abTail21 mkTail21) :
    let m7 := min b7 (2 * c)
    dedupExactMkOk
      (abTail21 + m3 * (3 * dNum + 7 * dDen) * 2 ^ 16 + m5 * (3 * dNum + 13 * dDen) * 2 ^ 14 + m7 * (3 * dNum + 19 * dDen) * 2 ^ 12)
      (mkTail21 + m3 * 3 * 2 ^ 16 + m5 * 3 * 2 ^ 14 + m7 * 3 * 2 ^ 12)
      21 dNum dDen 0 0 0 0 0 = true := by
  have hgo : ∀ (rem best : ℕ),
      (best > 0 →
        let m7 := min b7 (2 * best)
        dedupExactMkOk
          (abTail21 + m3 * ((3 * dNum + 7 * dDen) * 2 ^ 16) + m5 * ((3 * dNum + 13 * dDen) * 2 ^ 14) + m7 * ((3 * dNum + 19 * dDen) * 2 ^ 12))
          (mkTail21 + m3 * (3 * 2 ^ 16) + m5 * (3 * 2 ^ 14) + m7 * (3 * 2 ^ 12))
          21 dNum dDen 0 0 0 0 0 = true) →
      let res := computeMaxC7.go dNum dDen b7
        ((3 * dNum + 19 * dDen) * 2 ^ 12) (3 * 2 ^ 12)
        (abTail21 + m3 * ((3 * dNum + 7 * dDen) * 2 ^ 16) + m5 * ((3 * dNum + 13 * dDen) * 2 ^ 14))
        (mkTail21 + m3 * (3 * 2 ^ 16) + m5 * (3 * 2 ^ 14)) rem best
      res > 0 →
        let m7 := min b7 (2 * res)
        dedupExactMkOk
          (abTail21 + m3 * ((3 * dNum + 7 * dDen) * 2 ^ 16) + m5 * ((3 * dNum + 13 * dDen) * 2 ^ 14) + m7 * ((3 * dNum + 19 * dDen) * 2 ^ 12))
          (mkTail21 + m3 * (3 * 2 ^ 16) + m5 * (3 * 2 ^ 14) + m7 * (3 * 2 ^ 12))
          21 dNum dDen 0 0 0 0 0 = true := by
    intro rem; induction rem with
    | zero => intro best hbest; exact hbest
    | succ rem ih =>
      intro best hbest
      unfold computeMaxC7.go; dsimp only
      split_ifs with hnext
      · exact ih (best + 1) (fun _ => hnext)
      · exact hbest
  have hpos : computeMaxC7 dNum dDen m3 m5 b7 abTail21 mkTail21 > 0 := by omega
  have hres := hgo 16 0 (fun h => by omega) hpos
  dsimp only at hres ⊢
  refine dedupExactMkOk_mono_ab_mk ?_ ?_ hres
  · have hmin : min b7 (2 * c) ≤ min b7 (2 * computeMaxC7 dNum dDen m3 m5 b7 abTail21 mkTail21) :=
      min_le_min le_rfl (by omega)
    dsimp only [computeMaxC7] at hmin; nlinarith
  · have hmin : min b7 (2 * c) ≤ min b7 (2 * computeMaxC7 dNum dDen m3 m5 b7 abTail21 mkTail21) :=
      min_le_min le_rfl (by omega)
    dsimp only [computeMaxC7] at hmin; nlinarith

/-- Inner `g04..g34` Schur-complement verifier for a fixed `4×4` minor `(g01, g02, u12, g03, u13, u23)`. -/
def exactGram5U34 (dNum dDen d0 d1 d2 d3 d4 detMin jw3 jw5 b3 b5 b7 abTail21 mkTail21
    g01 g02 u12 g03 u13 u23 g04 u14 u24
    det4 a33 d4a00_7 d4a11_7 d4a22_7 d4a33_7 det4_7 c7pre maxC7 d4det4 cqP cqN bqP' bqN' b34 : ℕ) : Bool :=
  let u03 := 32 + g03; let v03 := 32 - g03
  let u04 := 32 + g04; let v04 := 32 - g04
  let v13 := 64 - u13; let v23 := 64 - u23
  let v14 := 64 - u14; let v24 := 64 - u24
  let d0i : ℤ := d0; let d1i : ℤ := d1; let d2i : ℤ := d2; let d3i : ℤ := d3; let d4i : ℤ := d4
  let g12i : ℤ := (u12 : ℤ) - 32; let g13i : ℤ := (u13 : ℤ) - 32; let g23i : ℤ := (u23 : ℤ) - 32
  let g14i : ℤ := (u14 : ℤ) - 32; let g24i : ℤ := (u24 : ℤ) - 32
  allNatRange (32 - b34) (2 * b34 + 1) fun u34 =>
    let (rhsP, rhsN) :=
      if u34 ≥ 32 then
        let g := u34 - 32
        (a33 * g * g + 2 * bqP' * g + cqP, 2 * bqN' * g + cqN)
      else
        let g := 32 - u34
        (a33 * g * g + 2 * bqN' * g + cqP, 2 * bqP' * g + cqN)
    if d4det4 + rhsN < rhsP + detMin then true
    else
    let det5 := d4det4 + rhsN - rhsP
    let det5_4 := 4 * det5
    let v34 := 64 - u34
    let t034 := tripleMinShift d0 d3 d4 u03 v03 u04 v04 u34 v34
    let t134 := tripleMinShift d1 d3 d4 u13 v13 u14 v14 u34 v34
    let t234 := tripleMinShift d2 d3 d4 u23 v23 u24 v24 u34 v34
    let c7 := c7pre + (if t034 ≤ 199 then 1 else 0) + (if t134 ≤ 199 then 1 else 0) + (if t234 ≤ 199 then 1 else 0) + 1
    if d4a00_7 < det5_4 && d4a11_7 < det5_4 && d4a22_7 < det5_4 && d4a33_7 < det5_4 && det4_7 < det5_4 && c7 ≤ maxC7 then
      true
    else
      let g34i : ℤ := (u34 : ℤ) - 32
      let cof0 := (adjSym4 d1i d2i d3i d4i g12i g13i g14i g23i g24i g34i).1
      if cof0 ≤ 0 || cof0 * d0i < (detMin : ℤ) then true
      else
      let cof1 := (adjSym4 d0i d2i d3i d4i g02 g03 g04 g23i g24i g34i).1
      if cof1 ≤ 0 || cof1 * d1i < (detMin : ℤ) then true
      else
      let cof2 := (adjSym4 d0i d1i d3i d4i g01 g03 g04 g13i g14i g34i).1
      if cof2 ≤ 0 || cof2 * d2i < (detMin : ℤ) then true
      else
      let cof3 := (adjSym4 d0i d1i d2i d4i g01 g02 g04 g12i g14i g24i).1
      if cof3 ≤ 0 || cof3 * d3i < (detMin : ℤ) then true
      else
      let c0n := cof0.toNat; let c1n := cof1.toNat; let c2n := cof2.toNat; let c3n := cof3.toNat
      if 7 * c0n < det5_4 && 7 * c1n < det5_4 && 7 * c2n < det5_4 && 7 * c3n < det5_4 && det4_7 < det5_4 && c7 ≤ maxC7 then
        true
      else
        let b0 := Nat.sqrt (7 * c0n / det5)
        let b1 := Nat.sqrt (7 * c1n / det5)
        let b2 := Nat.sqrt (7 * c2n / det5)
        let b3b := Nat.sqrt (7 * c3n / det5)
        let b4 := Nat.sqrt (7 * det4 / det5)
        checkBox5General dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21
          g01 g02 g12i g03 g13i g23i g04 g14i g24i g34i b0 b1 b2 b3b b4

def exactGram5Inner (dNum dDen d0 d1 d2 d3 d4 detMin jw3 jw5 b3 b5 b7 abTail21 mkTail21
    g01 g02 u12 g03 u13 u23 : ℕ) : Bool :=
  let b04 := bndOf d0 d4; let b14 := bndOf d1 d4; let b24 := bndOf d2 d4; let b34 := bndOf d3 d4
  let det4Min : ℕ := (detMin + d4 - 1) / d4
  let sym34 := d3 == d4
  let detMin4 := 4 * detMin
  let d0i : ℤ := d0; let d1i : ℤ := d1; let d2i : ℤ := d2; let d3i : ℤ := d3
  let u01 := 32 + g01; let v01 := 32 - g01
  let u02 := 32 + g02; let v02 := 32 - g02
  let u03 := 32 + g03; let v03 := 32 - g03
  let p12 := u12 - 32; let n12 := 32 - u12; let v12 := 64 - u12
  let p13 := u13 - 32; let n13 := 32 - u13; let v13 := 64 - u13
  let p23 := u23 - 32; let n23 := 32 - u23; let v23 := 64 - u23
  let t012 := tripleMinShift d0 d1 d2 u01 v01 u02 v02 u12 v12
  let t013 := tripleMinShift d0 d1 d3 u01 v01 u03 v03 u13 v13
  let g12i : ℤ := (p12 : ℤ) - n12; let g13i : ℤ := (p13 : ℤ) - n13; let g23i : ℤ := (p23 : ℤ) - n23
  let (det4i, a00i, a01i, a02i, a03i, a11i, a12i, a13i, a22i, a23i, a33i) :=
    adjSym4 d0i d1i d2i d3i g01 g02 g03 g12i g13i g23i
  if det4i < det4Min || a00i ≤ 0 || a11i ≤ 0 || a22i ≤ 0 || a33i ≤ 0 then true
  else
  let det4 := det4i.toNat
  let a00 := a00i.toNat; let a11 := a11i.toNat; let a22 := a22i.toNat; let a33 := a33i.toNat
  let t023 := tripleMinShift d0 d2 d3 u02 v02 u03 v03 u23 v23
  let t123 := tripleMinShift d1 d2 d3 u12 v12 u13 v13 u23 v23
  let c7g4 := 5 + (if t012 ≤ 199 then 1 else 0) + (if t013 ≤ 199 then 1 else 0) +
    (if t023 ≤ 199 then 1 else 0) + (if t123 ≤ 199 then 1 else 0)
  let c3u := jw3 + (if jw3 == 3 && t012 ≤ 195 then 1 else 0)
  let c5u := jw5 + (if jw5 ≥ 3 && t012 ≤ 197 then 1 else 0) +
    (if jw5 ≥ 4 then (if t013 ≤ 197 then 1 else 0) + (if t023 ≤ 197 then 1 else 0) + (if t123 ≤ 197 then 1 else 0) else 0)
  let m3u := min b3 (2 * c3u)
  let m5u := min b5 (2 * c5u)
  let maxC7 := computeMaxC7 dNum dDen m3u m5u b7 abTail21 mkTail21
  let d4a00_7 := 7 * d4 * a00; let d4a11_7 := 7 * d4 * a11
  let d4a22_7 := 7 * d4 * a22; let d4a33_7 := 7 * d4 * a33; let det4_7 := 7 * det4
  let fischMin := d4a00_7 < detMin4 && d4a11_7 < detMin4 && d4a22_7 < detMin4 && d4a33_7 < detMin4 && det4_7 < detMin4
  if fischMin && c7g4 + 7 ≤ maxC7 then true
  else
  let (a01P, a01N) := splitI a01i; let (a02P, a02N) := splitI a02i; let (a03P, a03N) := splitI a03i
  let (a12P, a12N) := splitI a12i; let (a13P, a13N) := splitI a13i; let (a23P, a23N) := splitI a23i
  let d4det4 := d4 * det4
  let qLim := d4det4 - detMin
  let g04Lo := if sym34 then g03 else 0
  allNatRange g04Lo (b04 + 1 - g04Lo) fun g04 =>
    if d0 * d4 ≤ g04 * g04 then true
    else
    let u04 := 32 + g04; let v04 := 32 - g04
    let u14Lo := if sym34 && g04 == g03 then u13 else 32 - b14
    let u14Cnt := 32 + b14 + 1 - u14Lo
    let c04_00 := a00 * g04 * g04
    let b04P := a03P * g04; let b04N := a03N * g04
    allNatRange u14Lo u14Cnt fun u14 =>
      let p14 := u14 - 32; let n14 := 32 - u14
      let c_014 := det3NatPos d0 d1 d4 g01 g04 p14 n14
      if c_014 == 0 || c_014 * d2 * d3 < detMin then true
      else
      let v14 := 64 - u14
      let t014 := tripleMinShift d0 d1 d4 u01 v01 u04 v04 u14 v14
      let c7_14 := c7g4 + (if t014 ≤ 199 then 1 else 0)
      if fischMin && c7_14 + 6 ≤ maxC7 then true
      else
      let g14a := p14 + n14
      let (t01P, t01N) := mulPN (a01P * g04) (a01N * g04) p14 n14
      let c14P := c04_00 + a11 * g14a * g14a + 2 * t01P
      let c14N := 2 * t01N
      let (b14dP, b14dN) := mulPN a13P a13N p14 n14
      let b14P := b04P + b14dP; let b14N := b04N + b14dN
      allNatRange (32 - b24) (2 * b24 + 1) fun u24 =>
        let p24 := u24 - 32; let n24 := 32 - u24
        let c_024 := det3NatPos d0 d2 d4 g02 g04 p24 n24
        if c_024 == 0 || c_024 * d1 * d3 < detMin then true
        else
        let c_124 := det3NatGen d1 d2 d4 p12 n12 p14 n14 p24 n24
        if c_124 == 0 || c_124 * d0 * d3 < detMin then true
        else
        let v24 := 64 - u24
        let t024 := tripleMinShift d0 d2 d4 u02 v02 u04 v04 u24 v24
        let t124 := tripleMinShift d1 d2 d4 u12 v12 u14 v14 u24 v24
        let c7pre := c7_14 + (if t024 ≤ 199 then 1 else 0) + (if t124 ≤ 199 then 1 else 0)
        if fischMin && c7pre + 4 ≤ maxC7 then true
        else
        let g24a := p24 + n24
        let (t02P, t02N) := mulPN (a02P * g04) (a02N * g04) p24 n24
        let (t12P, t12N) := mulPN (a12P * p14 + a12N * n14) (a12P * n14 + a12N * p14) p24 n24
        let cqP := c14P + a22 * g24a * g24a + 2 * (t02P + t12P)
        let cqN := c14N + 2 * (t02N + t12N)
        let (b24dP, b24dN) := mulPN a23P a23N p24 n24
        let bqP := b14P + b24dP; let bqN := b14N + b24dN
        let bqAbs := if bqP ≥ bqN then bqP - bqN else bqN - bqP
        if bqAbs * bqAbs + a33 * (qLim + cqN) < a33 * cqP then true
        else
        let bqP' := if bqP ≥ bqN then bqP - bqN else 0
        let bqN' := if bqN > bqP then bqN - bqP else 0
        exactGram5U34 dNum dDen d0 d1 d2 d3 d4 detMin jw3 jw5 b3 b5 b7 abTail21 mkTail21
          g01 g02 u12 g03 u13 u23 g04 u14 u24
          det4 a33 d4a00_7 d4a11_7 d4a22_7 d4a33_7 det4_7 c7pre maxC7 d4det4 cqP cqN bqP' bqN' b34

def exactGram5Core (dNum dDen d0 d1 d2 d3 d4 detMin b3 b5 b7 abTail21 mkTail21 : ℕ) : Bool :=
  let prod5 := d0 * d1 * d2 * d3 * d4
  if detMin > prod5 then true
  else if d4 > 7 || d0 < 3 || d1 < d0 || d2 < d1 || d3 < d2 || d4 < d3 then false
  else
  let jw3 := (if d0 ≤ 3 then 1 else 0) + (if d1 ≤ 3 then 1 else 0) + (if d2 ≤ 3 then 1 else 0) +
             (if d3 ≤ 3 then 1 else 0) + (if d4 ≤ 3 then 1 else 0)
  let jw5 := (if d0 ≤ 5 then 1 else 0) + (if d1 ≤ 5 then 1 else 0) + (if d2 ≤ 5 then 1 else 0) +
             (if d3 ≤ 5 then 1 else 0) + (if d4 ≤ 5 then 1 else 0)
  if jw3 > 3 || jw5 > 4 then false
  else
  let b01 := bndOf d0 d1; let b02 := bndOf d0 d2; let b12 := bndOf d1 d2
  let b03 := bndOf d0 d3; let b13 := bndOf d1 d3; let b23 := bndOf d2 d3
  let sym23 := d2 == d3
  allNatRange 0 (b01 + 1) fun g01 =>
    if (d0 * d1 - g01 * g01) * d2 * d3 * d4 < detMin then true
    else
    allNatRange 0 (b02 + 1) fun g02 =>
      let u12Lo := if g01 == 0 then 32 else 32 - b12
      let u12Cnt := 32 + b12 + 1 - u12Lo
      allNatRange u12Lo u12Cnt fun u12 =>
        let p12 := u12 - 32; let n12 := 32 - u12
        let c33 := det3NatPos d0 d1 d2 g01 g02 p12 n12
        if c33 == 0 || c33 * d3 * d4 < detMin then true
        else
        let g03Lo := if sym23 then g02 else 0
        allNatRange g03Lo (b03 + 1 - g03Lo) fun g03 =>
          let u13Lo := if sym23 && g01 != 0 && g03 == g02 then u12 else 32 - b13
          let u13Cnt := 32 + b13 + 1 - u13Lo
          allNatRange u13Lo u13Cnt fun u13 =>
            let p13 := u13 - 32; let n13 := 32 - u13
            let c22 := det3NatPos d0 d1 d3 g01 g03 p13 n13
            if c22 == 0 || c22 * d2 * d4 < detMin then true
            else
            allNatRange (32 - b23) (2 * b23 + 1) fun u23 =>
              exactGram5Inner dNum dDen d0 d1 d2 d3 d4 detMin jw3 jw5 b3 b5 b7 abTail21 mkTail21
                g01 g02 u12 g03 u13 u23

/-- Alias matching `RESEARCH_n1b_caps_speccone_v5.md` naming. -/
abbrev exactGram5_sym_v5 := exactGram5Core

/-! ### Helper Lemmas for `exactGram5Core_sound` -/

private lemma gramMat_det_nonneg_R {k a : ℕ} (h : Fin k → Fin a → ℤ) :
    (0 : ℝ) ≤ (gramMat (fun i => vecR (h i))).det := by
  let A : Matrix (Fin a) (Fin k) ℝ := Matrix.of fun t i => vecR (h i) t
  have hgram : gramMat (fun i => vecR (h i)) = Aᴴ * A := by
    ext i j; simp [gramMat, dotVec, A, Matrix.mul_apply]
  rw [hgram]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).det_nonneg

private lemma gramMatZ_det_pos {k a : ℕ} {h : Fin k → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i))) :
    0 < (gramMatZ h).det := by
  have hnn : (0 : ℝ) ≤ ((gramMatZ h).det : ℝ) := by
    rw [← gramMat_det_eq_int_cast]; exact gramMat_det_nonneg_R h
  have hne : (gramMatZ h).det ≠ 0 := by
    intro h0
    let GQ : Matrix (Fin k) (Fin k) ℚ := (Int.castRingHom ℚ).mapMatrix (gramMatZ h)
    have hGQ_det : GQ.det = 0 := by
      dsimp only [GQ]; rw [← RingHom.map_det (Int.castRingHom ℚ) (gramMatZ h), h0, map_zero]
    obtain ⟨c, hc_nz, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hGQ_det
    have hquad0 : ∑ i : Fin k, c i * (GQ.mulVec c i) = 0 := by
      rw [hGc]; simp
    have hsum_sq : ∑ t : Fin a, (∑ i : Fin k, c i * (h i t : ℚ)) ^ 2 = 0 := by
      have hid : ∑ t : Fin a, (∑ i : Fin k, c i * (h i t : ℚ)) ^ 2 = ∑ i : Fin k, c i * (GQ.mulVec c i) := by
        simp only [sq, Matrix.mulVec, dotProduct, GQ, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom, gramMatZ, dotZ, Int.cast_sum, Int.cast_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hid, hquad0]
    have hlin0 : ∑ i : Fin k, c i • vecQ (h i) = 0 := by
      funext t
      have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (∑ i : Fin k, c i * (h i s : ℚ)))).mp hsum_sq t (Finset.mem_univ t)
      have ht0 : ∑ i : Fin k, c i * (h i t : ℚ) = 0 := sq_eq_zero_iff.mp ht
      simpa [vecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht0
    have hc0 : c = 0 := funext fun i => Fintype.linearIndependent_iff.mp hh_li c hlin0 i
    exact hc_nz hc0
  have hnnZ : (0 : ℤ) ≤ (gramMatZ h).det := by exact_mod_cast hnn
  omega

/-- Sub-basis `h ∘ f` for any injective `f : Fin m → Fin k` inherits `LinearIndependent ℚ` and `det > 0`. -/
private lemma gramMatZ_sub_det_pos {k m a : ℕ} {h : Fin k → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (f : Fin m → Fin k) (hf : Function.Injective f) :
    0 < (gramMatZ (fun i => h (f i))).det :=
  gramMatZ_det_pos (hh_li.comp f hf)

/-- Repeated Fischer inequality: `det(G(h)) ≤ det(G(h ∘ f)) * ∏_{j ∉ range f} d_j` for a `k`-subbasis,
specialized to `Fin 5` prefixes and `3×3` / `2×2` / `4×4` principal minors. -/
private lemma det5_le_sub4_mul {a : ℕ} (h : Fin 5 → Fin a → ℤ)
    (hh_diag : ∀ i : Fin 5, dotZ (h i) (h i) = (l1Weight (h i) : ℤ)) (i : Fin 5) :
    (gramMatZ h).det ≤ (gramMatZ (fun j : Fin 4 => h (skipFin i j))).det * (l1Weight (h i) : ℤ) := by
  have h1 := gramMat_det_le_cofactor_mul_diag h i
  rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at h1
  have hni : (intNormSq (h i) : ℤ) = (l1Weight (h i) : ℤ) := by rw [intNormSq_eq_dotZ, hh_diag i]
  have hniR : (intNormSq (h i) : ℝ) = (l1Weight (h i) : ℝ) := by exact_mod_cast hni
  rw [hniR] at h1
  exact_mod_cast h1

private lemma det4_le_sub3_mul {a : ℕ} (h : Fin 4 → Fin a → ℤ)
    (hh_diag : ∀ i : Fin 4, dotZ (h i) (h i) = (l1Weight (h i) : ℤ)) (i : Fin 4) :
    (gramMatZ h).det ≤ (gramMatZ (fun j : Fin 3 => h (skipFin i j))).det * (l1Weight (h i) : ℤ) := by
  have h1 := gramMat_det_le_cofactor_mul_diag h i
  rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at h1
  have hni : (intNormSq (h i) : ℤ) = (l1Weight (h i) : ℤ) := by rw [intNormSq_eq_dotZ, hh_diag i]
  have hniR : (intNormSq (h i) : ℝ) = (l1Weight (h i) : ℝ) := by exact_mod_cast hni
  rw [hniR] at h1
  exact_mod_cast h1

private lemma det3_le_sub2_mul {a : ℕ} (h : Fin 3 → Fin a → ℤ)
    (hh_diag : ∀ i : Fin 3, dotZ (h i) (h i) = (l1Weight (h i) : ℤ)) (i : Fin 3) :
    (gramMatZ h).det ≤ (gramMatZ (fun j : Fin 2 => h (skipFin i j))).det * (l1Weight (h i) : ℤ) := by
  have h1 := gramMat_det_le_cofactor_mul_diag h i
  rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at h1
  have hni : (intNormSq (h i) : ℤ) = (l1Weight (h i) : ℤ) := by rw [intNormSq_eq_dotZ, hh_diag i]
  have hniR : (intNormSq (h i) : ℝ) = (l1Weight (h i) : ℝ) := by exact_mod_cast hni
  rw [hniR] at h1
  exact_mod_cast h1

private lemma gramMatZ_det_fin2 {a : ℕ} (h : Fin 2 → Fin a → ℤ) :
    (gramMatZ h).det = dotZ (h 0) (h 0) * dotZ (h 1) (h 1) - dotZ (h 0) (h 1) * dotZ (h 0) (h 1) := by
  have hsym : dotZ (h 1) (h 0) = dotZ (h 0) (h 1) := Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [Matrix.det_fin_two]; simp only [gramMatZ, hsym]

set_option maxHeartbeats 600000 in
/-- **Unit-Box `L0` Soundness Lemma:** if every `x ∈ K` with `l1Weight x ≤ 7` has `c ∈ {-1, 0, 1}^5`,
then the pure-`Nat` triple-minimum mask counts `(c3u, c5u, c7)` are sound upper bounds on the number
of `𝔽₂`-cosets at `w = 3, 5, 7`, so `c7 ≤ computeMaxC7 ...` immediately closes `S_O - S_E ≤ δ`! -/
private lemma unitBox_L0_sound {a nOdd dNum dDen d0 d1 d2 d3 d4 jw3 jw5 b3 b5 b7 abTail21 mkTail21 : ℕ}
    {u01 v01 u02 v02 u12 v12 u03 v03 u13 v13 u23 v23 u04 v04 u14 v14 u24 v24 u34 v34 c7Bound : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge7 : 7 ≤ nOdd) (hnOdd_le21 : nOdd ≤ 21) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hO_le_nOdd : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {h : Fin 5 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 5, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hh_wt : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3 ∧ l1Weight (h 4) = d4)
    (hjw3_le : jw3 ≤ 3) (hjw5_le : jw5 ≤ 4)
    (hu01 : dotZ (h 0) (h 1) = (u01 : ℤ) - 32) (hv01 : u01 + v01 = 64)
    (hu02 : dotZ (h 0) (h 2) = (u02 : ℤ) - 32) (hv02 : u02 + v02 = 64)
    (hu12 : dotZ (h 1) (h 2) = (u12 : ℤ) - 32) (hv12 : u12 + v12 = 64)
    (hu03 : dotZ (h 0) (h 3) = (u03 : ℤ) - 32) (hv03 : u03 + v03 = 64)
    (hu13 : dotZ (h 1) (h 3) = (u13 : ℤ) - 32) (hv13 : u13 + v13 = 64)
    (hu23 : dotZ (h 2) (h 3) = (u23 : ℤ) - 32) (hv23 : u23 + v23 = 64)
    (hu04 : dotZ (h 0) (h 4) = (u04 : ℤ) - 32) (hv04 : u04 + v04 = 64)
    (hu14 : dotZ (h 1) (h 4) = (u14 : ℤ) - 32) (hv14 : u14 + v14 = 64)
    (hu24 : dotZ (h 2) (h 4) = (u24 : ℤ) - 32) (hv24 : u24 + v24 = 64)
    (hu34 : dotZ (h 3) (h 4) = (u34 : ℤ) - 32) (hv34 : u34 + v34 = 64)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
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
    (hK_unit : ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
      x = ∑ i : Fin 5, c i • h i ∧ (∀ i : Fin 5, (c i).natAbs ≤ 1) ∧
      (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
      (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0))
    {mFn : ℕ → ℕ}
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w)
    (hb3 : (K.filter fun x => l1Weight x ≤ 3).card ≤ b3)
    (hb5 : (K.filter fun x => l1Weight x ≤ 5).card ≤ b5)
    (hb7 : (K.filter fun x => l1Weight x ≤ 7).card ≤ b7)
    (habTail : abTail21Of nOdd dNum dDen mFn ≤ abTail21)
    (hmkTail : mkTail21Of nOdd mFn ≤ mkTail21)
    (hc7_ge :
      let t012 := tripleMinShift d0 d1 d2 u01 v01 u02 v02 u12 v12
      let t013 := tripleMinShift d0 d1 d3 u01 v01 u03 v03 u13 v13
      let t023 := tripleMinShift d0 d2 d3 u02 v02 u03 v03 u23 v23
      let t123 := tripleMinShift d1 d2 d3 u12 v12 u13 v13 u23 v23
      let t014 := tripleMinShift d0 d1 d4 u01 v01 u04 v04 u14 v14
      let t024 := tripleMinShift d0 d2 d4 u02 v02 u04 v04 u24 v24
      let t124 := tripleMinShift d1 d2 d4 u12 v12 u14 v14 u24 v24
      let t034 := tripleMinShift d0 d3 d4 u03 v03 u04 v04 u34 v34
      let t134 := tripleMinShift d1 d3 d4 u13 v13 u14 v14 u34 v34
      let t234 := tripleMinShift d2 d3 d4 u23 v23 u24 v24 u34 v34
      5 + (if t012 ≤ 199 then 1 else 0) + (if t013 ≤ 199 then 1 else 0) +
          (if t023 ≤ 199 then 1 else 0) + (if t123 ≤ 199 then 1 else 0) +
          (if t014 ≤ 199 then 1 else 0) + (if t024 ≤ 199 then 1 else 0) +
          (if t124 ≤ 199 then 1 else 0) + (if t034 ≤ 199 then 1 else 0) +
          (if t134 ≤ 199 then 1 else 0) + (if t234 ≤ 199 then 1 else 0) + 1 ≤ c7Bound)
    (hc7_le_max :
      let t012 := tripleMinShift d0 d1 d2 u01 v01 u02 v02 u12 v12
      let t013 := tripleMinShift d0 d1 d3 u01 v01 u03 v03 u13 v13
      let t023 := tripleMinShift d0 d2 d3 u02 v02 u03 v03 u23 v23
      let t123 := tripleMinShift d1 d2 d3 u12 v12 u13 v13 u23 v23
      let c3u := jw3 + (if jw3 == 3 && t012 ≤ 195 then 1 else 0)
      let c5u := jw5 + (if jw5 ≥ 3 && t012 ≤ 197 then 1 else 0) +
        (if jw5 ≥ 4 then (if t013 ≤ 197 then 1 else 0) + (if t023 ≤ 197 then 1 else 0) + (if t123 ≤ 197 then 1 else 0) else 0)
      c7Bound ≤ computeMaxC7 dNum dDen (min b3 (2 * c3u)) (min b5 (2 * c5u)) b7 abTail21 mkTail21) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ := by
  classical
  have hh_r : ∀ i : Fin 5, h i ∈ ternaryRels v := fun i => (Finset.mem_filter.mp (hh_O i)).1
  have hh_diag : ∀ i : Fin 5, dotZ (h i) (h i) = (l1Weight (h i) : ℤ) := fun i => by
    rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (hh_r i)).1]
  have hd0_eq : dotZ (h 0) (h 0) = (d0 : ℤ) := by rw [hh_diag 0, hh_wt.1]
  have hd1_eq : dotZ (h 1) (h 1) = (d1 : ℤ) := by rw [hh_diag 1, hh_wt.2.1]
  have hd2_eq : dotZ (h 2) (h 2) = (d2 : ℤ) := by rw [hh_diag 2, hh_wt.2.2.1]
  have hd3_eq : dotZ (h 3) (h 3) = (d3 : ℤ) := by rw [hh_diag 3, hh_wt.2.2.2.1]
  have hd4_eq : dotZ (h 4) (h 4) = (d4 : ℤ) := by rw [hh_diag 4, hh_wt.2.2.2.2]
  set t012 := tripleMinShift d0 d1 d2 u01 v01 u02 v02 u12 v12
  set t013 := tripleMinShift d0 d1 d3 u01 v01 u03 v03 u13 v13
  set t023 := tripleMinShift d0 d2 d3 u02 v02 u03 v03 u23 v23
  set t123 := tripleMinShift d1 d2 d3 u12 v12 u13 v13 u23 v23
  set t014 := tripleMinShift d0 d1 d4 u01 v01 u04 v04 u14 v14
  set t024 := tripleMinShift d0 d2 d4 u02 v02 u04 v04 u24 v24
  set t124 := tripleMinShift d1 d2 d4 u12 v12 u14 v14 u24 v24
  set t034 := tripleMinShift d0 d3 d4 u03 v03 u04 v04 u34 v34
  set t134 := tripleMinShift d1 d3 d4 u13 v13 u14 v14 u34 v34
  set t234 := tripleMinShift d2 d3 d4 u23 v23 u24 v24 u34 v34
  -- Key triple lower bound for any `c : Fin 5 → ℤ` with `|c_i| ≤ 1`:
  have htriple_q : ∀ (c : Fin 5 → ℤ) (w : ℕ),
      (∀ i : Fin 5, (c i).natAbs ≤ 1) →
      intNormSq (∑ i : Fin 5, c i • h i) ≤ w →
      (parMask c = 7 → t012 ≤ w + 192) ∧
      (parMask c = 11 → t013 ≤ w + 192) ∧
      (parMask c = 13 → t023 ≤ w + 192) ∧
      (parMask c = 14 → t123 ≤ w + 192) ∧
      (parMask c = 19 → t014 ≤ w + 192) ∧
      (parMask c = 21 → t024 ≤ w + 192) ∧
      (parMask c = 22 → t124 ≤ w + 192) ∧
      (parMask c = 25 → t034 ≤ w + 192) ∧
      (parMask c = 26 → t134 ≤ w + 192) ∧
      (parMask c = 28 → t234 ≤ w + 192) := by
    intro c w hc1 hqw
    have hqZ : quad5Z (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ)
        (dotZ (h 0) (h 1)) (dotZ (h 0) (h 2)) (dotZ (h 1) (h 2))
        (dotZ (h 0) (h 3)) (dotZ (h 1) (h 3)) (dotZ (h 2) (h 3))
        (dotZ (h 0) (h 4)) (dotZ (h 1) (h 4)) (dotZ (h 2) (h 4)) (dotZ (h 3) (h 4))
        (c 0) (c 1) (c 2) (c 3) (c 4) ≤ (w : ℤ) := by
      have h1 := quad5Z_eq_intNormSq h c
      rw [hd0_eq, hd1_eq, hd2_eq, hd3_eq, hd4_eq] at h1; omega
    have hpm := parMask_fin5_eq c
    have hc_cases : ∀ i : Fin 5, (c i).natAbs % 2 = 0 ∧ c i = 0 ∨ (c i).natAbs % 2 = 1 ∧ (c i = -1 ∨ c i = 1) := fun i => by
      have := hc1 i; omega
    have h0 := hc_cases 0; have h1 := hc_cases 1; have h2 := hc_cases 2; have h3 := hc_cases 3; have h4 := hc_cases 4
    unfold quad5Z at hqZ
    have htri_aux : ∀ {di dj dk uij vij uik vik ujk vjk : ℕ} {gij gik gjk si sj sk : ℤ},
        gij = (uij : ℤ) - 32 → uij + vij = 64 →
        gik = (uik : ℤ) - 32 → uik + vik = 64 →
        gjk = (ujk : ℤ) - 32 → ujk + vjk = 64 →
        (si = -1 ∨ si = 1) → (sj = -1 ∨ sj = 1) → (sk = -1 ∨ sk = 1) →
        (di : ℤ) * si * si + (dj : ℤ) * sj * sj + (dk : ℤ) * sk * sk +
          2 * (gij * si * sj + gik * si * sk + gjk * sj * sk) ≤ (w : ℤ) →
        tripleMinShift di dj dk uij vij uik vik ujk vjk ≤ w + 192 := by
      intro di dj dk uij vij uik vik ujk vjk gij gik gjk si sj sk hu1 hv1 hu2 hv2 hu3 hv3 hsi hsj hsk hq
      have hle := tripleMinShift_le (di := di) (dj := dj) (dk := dk) hu1 hv1 hu2 hv2 hu3 hv3 hsi hsj hsk
      have hsi2 : si * si = 1 := by rcases hsi with rfl | rfl <;> rfl
      have hsj2 : sj * sj = 1 := by rcases hsj with rfl | rfl <;> rfl
      have hsk2 : sk * sk = 1 := by rcases hsk with rfl | rfl <;> rfl
      have hmul : (di : ℤ) * si * si + (dj : ℤ) * sj * sj + (dk : ℤ) * sk * sk +
          2 * (gij * si * sj + gik * si * sk + gjk * sj * sk) =
          (di : ℤ) + (dj : ℤ) + (dk : ℤ) + 2 * (si * sj * gij + si * sk * gik + sj * sk * gjk) := by
        linear_combination (di : ℤ) * hsi2 + (dj : ℤ) * hsj2 + (dk : ℤ) * hsk2
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu01 hv01 hu02 hv02 hu12 hv12 b0 b1 b2 (by simp only [b3, b4, mul_zero, add_zero] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu01 hv01 hu03 hv03 hu13 hv13 b0 b1 b3 (by simp only [b2, b4, mul_zero, zero_mul, add_zero] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu02 hv02 hu03 hv03 hu23 hv23 b0 b2 b3 (by simp only [b1, b4, mul_zero, zero_mul, add_zero, zero_add] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu12 hv12 hu13 hv13 hu23 hv23 b1 b2 b3 (by simp only [b0, b4, mul_zero, zero_mul, add_zero, zero_add] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu01 hv01 hu04 hv04 hu14 hv14 b0 b1 b4 (by simp only [b2, b3, mul_zero, zero_mul, add_zero] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu02 hv02 hu04 hv04 hu24 hv24 b0 b2 b4 (by simp only [b1, b3, mul_zero, zero_mul, add_zero, zero_add] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu12 hv12 hu14 hv14 hu24 hv24 b1 b2 b4 (by simp only [b0, b3, mul_zero, zero_mul, add_zero, zero_add] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu03 hv03 hu04 hv04 hu34 hv34 b0 b3 b4 (by simp only [b1, b2, mul_zero, zero_mul, add_zero, zero_add] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu13 hv13 hu14 hv14 hu34 hv34 b1 b3 b4 (by simp only [b0, b2, mul_zero, zero_mul, add_zero, zero_add] at hqZ; exact hqZ)
    · intro hm; rcases h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
        rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;> try omega
      exact htri_aux hu23 hv23 hu24 hv24 hu34 hv34 b2 b3 b4 (by simp only [b0, b1, mul_zero, zero_mul, add_zero, zero_add] at hqZ; exact hqZ)
  -- Helper: any odd-parity `c : Fin 5 → ℤ` has `parMask c ∈ {1,2,4,8,16,7,11,13,14,19,21,22,25,26,28,31}`!
  have hodd_mask : ∀ c : Fin 5 → ℤ, Odd (∑ i : Fin 5, (c i).natAbs) →
      parMask c ∈ ({1, 2, 4, 8, 16, 7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 31} : Finset ℕ) := by
    intro c ho
    rw [parMask_fin5_eq]
    rw [Fin.sum_univ_five] at ho
    obtain ⟨m, hm⟩ := ho
    have h0 : (c 0).natAbs % 2 = 0 ∨ (c 0).natAbs % 2 = 1 := by omega
    have h1 : (c 1).natAbs % 2 = 0 ∨ (c 1).natAbs % 2 = 1 := by omega
    have h2 : (c 2).natAbs % 2 = 0 ∨ (c 2).natAbs % 2 = 1 := by omega
    have h3 : (c 3).natAbs % 2 = 0 ∨ (c 3).natAbs % 2 = 1 := by omega
    have h4 : (c 4).natAbs % 2 = 0 ∨ (c 4).natAbs % 2 = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> simp [h0, h1, h2, h3, h4] <;> omega
  -- Build explicit finite mask sets `M3, M5, M7` and bound their cardinalities!
  let M3 : Finset ℕ :=
    (Finset.range jw3).image (fun i => 2 ^ i) ∪ (if jw3 == 3 && t012 ≤ 195 then {7} else ∅)
  let M5 : Finset ℕ :=
    (Finset.range jw5).image (fun i => 2 ^ i) ∪
    (if jw5 ≥ 3 && t012 ≤ 197 then {7} else ∅) ∪
    (if jw5 ≥ 4 && t013 ≤ 197 then {11} else ∅) ∪
    (if jw5 ≥ 4 && t023 ≤ 197 then {13} else ∅) ∪
    (if jw5 ≥ 4 && t123 ≤ 197 then {14} else ∅)
  let M7 : Finset ℕ :=
    ({1, 2, 4, 8, 16, 31} : Finset ℕ) ∪
    (if t012 ≤ 199 then {7} else ∅) ∪ (if t013 ≤ 199 then {11} else ∅) ∪
    (if t023 ≤ 199 then {13} else ∅) ∪ (if t123 ≤ 199 then {14} else ∅) ∪
    (if t014 ≤ 199 then {19} else ∅) ∪ (if t024 ≤ 199 then {21} else ∅) ∪
    (if t124 ≤ 199 then {22} else ∅) ∪ (if t034 ≤ 199 then {25} else ∅) ∪
    (if t134 ≤ 199 then {26} else ∅) ∪ (if t234 ≤ 199 then {28} else ∅)
  have hM3_card : M3.card ≤ jw3 + (if jw3 == 3 && t012 ≤ 195 then 1 else 0) := by
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
    · exact le_trans Finset.card_image_le (by simp)
    · split_ifs <;> simp
  have hM5_card : M5.card ≤ jw5 + (if jw5 ≥ 3 && t012 ≤ 197 then 1 else 0) +
      (if jw5 ≥ 4 then (if t013 ≤ 197 then 1 else 0) + (if t023 ≤ 197 then 1 else 0) + (if t123 ≤ 197 then 1 else 0) else 0) := by
    have h1 := Finset.card_union_le ((Finset.range jw5).image (fun i => 2 ^ i) ∪
      (if jw5 ≥ 3 && t012 ≤ 197 then {7} else ∅) ∪
      (if jw5 ≥ 4 && t013 ≤ 197 then {11} else ∅) ∪
      (if jw5 ≥ 4 && t023 ≤ 197 then {13} else ∅)) (if jw5 ≥ 4 && t123 ≤ 197 then {14} else ∅)
    have h2 := Finset.card_union_le ((Finset.range jw5).image (fun i => 2 ^ i) ∪
      (if jw5 ≥ 3 && t012 ≤ 197 then {7} else ∅) ∪
      (if jw5 ≥ 4 && t013 ≤ 197 then {11} else ∅)) (if jw5 ≥ 4 && t023 ≤ 197 then {13} else ∅)
    have h3 := Finset.card_union_le ((Finset.range jw5).image (fun i => 2 ^ i) ∪
      (if jw5 ≥ 3 && t012 ≤ 197 then {7} else ∅)) (if jw5 ≥ 4 && t013 ≤ 197 then {11} else ∅)
    have hstep : ∀ (A : Finset ℕ) (p : Bool) (m : ℕ),
        (A ∪ if p = true then ({m} : Finset ℕ) else ∅).card ≤ A.card + if p = true then 1 else 0 := fun A p m => by
      refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (by cases p <;> simp) _)
    have h0 : ((Finset.range jw5).image (fun i => 2 ^ i)).card ≤ jw5 := le_trans Finset.card_image_le (by simp)
    have h4 := hstep ((Finset.range jw5).image (fun i => 2 ^ i)) (jw5 ≥ 3 && t012 ≤ 197) 7
    have h3 := hstep (((Finset.range jw5).image (fun i => 2 ^ i)) ∪ (if jw5 ≥ 3 && t012 ≤ 197 then {7} else ∅)) (jw5 ≥ 4 && t013 ≤ 197) 11
    have h2 := hstep ((((Finset.range jw5).image (fun i => 2 ^ i)) ∪ (if jw5 ≥ 3 && t012 ≤ 197 then {7} else ∅)) ∪ (if jw5 ≥ 4 && t013 ≤ 197 then {11} else ∅)) (jw5 ≥ 4 && t023 ≤ 197) 13
    have h1 := hstep (((((Finset.range jw5).image (fun i => 2 ^ i)) ∪ (if jw5 ≥ 3 && t012 ≤ 197 then {7} else ∅)) ∪ (if jw5 ≥ 4 && t013 ≤ 197 then {11} else ∅)) ∪ (if jw5 ≥ 4 && t023 ≤ 197 then {13} else ∅)) (jw5 ≥ 4 && t123 ≤ 197) 14
    dsimp only [M5]
    by_cases hj : jw5 ≥ 4
    · simp only [hj, decide_true, Bool.true_and, decide_eq_true_eq, ↓reduceIte] at h1 h2 h3 ⊢; omega
    · simp only [hj, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢; omega
  have hM7_card : M7.card ≤ c7Bound := by
    have hbase : ({1, 2, 4, 8, 16, 31} : Finset ℕ).card ≤ 6 := by decide
    have hstep : ∀ (A : Finset ℕ) (p : Prop) [Decidable p] (m : ℕ),
        (A ∪ if p then ({m} : Finset ℕ) else ∅).card ≤ A.card + if p then 1 else 0 := fun A p _ m => by
      refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (by split_ifs <;> simp) _)
    let s0 : Finset ℕ := {1, 2, 4, 8, 16, 31}
    let s1 := s0 ∪ if t012 ≤ 199 then {7} else ∅
    let s2 := s1 ∪ if t013 ≤ 199 then {11} else ∅
    let s3 := s2 ∪ if t023 ≤ 199 then {13} else ∅
    let s4 := s3 ∪ if t123 ≤ 199 then {14} else ∅
    let s5 := s4 ∪ if t014 ≤ 199 then {19} else ∅
    let s6 := s5 ∪ if t024 ≤ 199 then {21} else ∅
    let s7 := s6 ∪ if t124 ≤ 199 then {22} else ∅
    let s8 := s7 ∪ if t034 ≤ 199 then {25} else ∅
    let s9 := s8 ∪ if t134 ≤ 199 then {26} else ∅
    have h10 := hstep s0 (t012 ≤ 199) 7
    have h9 := hstep s1 (t013 ≤ 199) 11
    have h8 := hstep s2 (t023 ≤ 199) 13
    have h7 := hstep s3 (t123 ≤ 199) 14
    have h6 := hstep s4 (t014 ≤ 199) 19
    have h5 := hstep s5 (t024 ≤ 199) 21
    have h4 := hstep s6 (t124 ≤ 199) 22
    have h3 := hstep s7 (t034 ≤ 199) 25
    have h2 := hstep s8 (t134 ≤ 199) 26
    have h1 := hstep s9 (t234 ≤ 199) 28
    change (s9 ∪ if t234 ≤ 199 then {28} else ∅).card ≤ c7Bound
    change s1.card ≤ s0.card + _ at h10
    change s2.card ≤ s1.card + _ at h9
    change s3.card ≤ s2.card + _ at h8
    change s4.card ≤ s3.card + _ at h7
    change s5.card ≤ s4.card + _ at h6
    change s6.card ≤ s5.card + _ at h5
    change s7.card ≤ s6.card + _ at h4
    change s8.card ≤ s7.card + _ at h3
    change s9.card ≤ s8.card + _ at h2
    have h0 : s0.card ≤ 6 := hbase
    omega
  -- Prove membership in `M3`, `M5`, `M7`!
  have hK3_card : (K.filter fun x => l1Weight x ≤ 3).card ≤ 2 * M3.card := by
    have hbox : ∀ x ∈ K.filter (fun x => l1Weight x ≤ 3), ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h i ∧ parMask c ∈ M3 := by
      intro x hx
      obtain ⟨hxK, hxw⟩ := Finset.mem_filter.mp hx
      obtain ⟨c, hcx, hc1, hcw3, _⟩ := hK_unit x hxK (by omega)
      have hxO := hK_sub hxK
      have hc_odd : Odd (∑ i : Fin 5, (c i).natAbs) :=
        Nat.odd_iff.mpr (linComb_odd_coords (fun i => (mem_ternaryRels.mp (hh_r i)).1)
          (fun i => (Finset.mem_filter.mp (hh_O i)).2)
          (by rw [← hcx]; exact (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)
          (by rw [← hcx]; exact (Finset.mem_filter.mp hxO).2))
      have hq3 : intNormSq (∑ i : Fin 5, c i • h i) ≤ 3 := by
        rw [← hcx, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]; exact hxw
      have htr := htriple_q c 3 hc1 hq3
      have hpm := parMask_fin5_eq c
      have hmem16 := hodd_mask c hc_odd
      have hlt_pow : parMask c < 2 ^ jw3 := by
        have hzero : ∀ i : Fin 5, jw3 ≤ i.1 → (c i).natAbs % 2 = 0 := fun i hi => by rw [hcw3 hxw i hi]; simp
        rw [hpm]
        have hz3 := hzero 3 (by omega); have hz4 := hzero 4 (by omega)
        interval_cases jw3
        · have hz0 := hzero 0 (by omega); have hz1 := hzero 1 (by omega); have hz2 := hzero 2 (by omega); omega
        · have hz1 := hzero 1 (by omega); have hz2 := hzero 2 (by omega); omega
        · have hz2 := hzero 2 (by omega); omega
        · omega
      refine ⟨c, hcx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem16
      dsimp only [M3]
      rcases hmem16 with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        rw [hm] at hlt_pow ⊢
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by interval_cases jw3 <;> omega), by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by interval_cases jw3 <;> omega), by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by interval_cases jw3 <;> omega), by simp⟩)
      · exfalso; interval_cases jw3 <;> omega
      · exfalso; interval_cases jw3 <;> omega
      · have hj3 : jw3 = 3 := by interval_cases jw3 <;> omega
        have ht := htr.1 hm
        exact Finset.mem_union_right _ (by simp [hj3, ht])
      all_goals (exfalso; interval_cases jw3 <;> omega)
    exact card_K_le_two_mul_masks hh_li (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) hbox
  have hK5_card : (K.filter fun x => l1Weight x ≤ 5).card ≤ 2 * M5.card := by
    have hbox : ∀ x ∈ K.filter (fun x => l1Weight x ≤ 5), ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h i ∧ parMask c ∈ M5 := by
      intro x hx
      obtain ⟨hxK, hxw⟩ := Finset.mem_filter.mp hx
      obtain ⟨c, hcx, hc1, _, hcw5⟩ := hK_unit x hxK (by omega)
      have hxO := hK_sub hxK
      have hc_odd : Odd (∑ i : Fin 5, (c i).natAbs) :=
        Nat.odd_iff.mpr (linComb_odd_coords (fun i => (mem_ternaryRels.mp (hh_r i)).1)
          (fun i => (Finset.mem_filter.mp (hh_O i)).2)
          (by rw [← hcx]; exact (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)
          (by rw [← hcx]; exact (Finset.mem_filter.mp hxO).2))
      have hq5 : intNormSq (∑ i : Fin 5, c i • h i) ≤ 5 := by
        rw [← hcx, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]; exact hxw
      have htr := htriple_q c 5 hc1 hq5
      have hpm := parMask_fin5_eq c
      have hmem16 := hodd_mask c hc_odd
      have hlt_pow : parMask c < 2 ^ jw5 := by
        have hzero : ∀ i : Fin 5, jw5 ≤ i.1 → (c i).natAbs % 2 = 0 := fun i hi => by rw [hcw5 hxw i hi]; simp
        rw [hpm]
        have hz4 := hzero 4 (by omega)
        interval_cases jw5
        · have hz0 := hzero 0 (by omega); have hz1 := hzero 1 (by omega); have hz2 := hzero 2 (by omega); have hz3 := hzero 3 (by omega); omega
        · have hz1 := hzero 1 (by omega); have hz2 := hzero 2 (by omega); have hz3 := hzero 3 (by omega); omega
        · have hz2 := hzero 2 (by omega); have hz3 := hzero 3 (by omega); omega
        · have hz3 := hzero 3 (by omega); omega
        · omega
      refine ⟨c, hcx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem16
      dsimp only [M5]
      rcases hmem16 with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        rw [hm] at hlt_pow ⊢
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by interval_cases jw5 <;> omega), by simp⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by interval_cases jw5 <;> omega), by simp⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by interval_cases jw5 <;> omega), by simp⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨3, Finset.mem_range.mpr (by interval_cases jw5 <;> omega), by simp⟩))))
      · exfalso; interval_cases jw5 <;> omega
      · have hj3 : jw5 ≥ 3 := by interval_cases jw5 <;> omega
        have ht := htr.1 hm
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hj3, ht]))))
      · have hj4 : jw5 ≥ 4 := by interval_cases jw5 <;> omega
        have ht := htr.2.1 hm
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hj4, ht])))
      · have hj4 : jw5 ≥ 4 := by interval_cases jw5 <;> omega
        have ht := htr.2.2.1 hm
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hj4, ht]))
      · have hj4 : jw5 ≥ 4 := by interval_cases jw5 <;> omega
        have ht := htr.2.2.2.1 hm
        exact Finset.mem_union_right _ (by simp [hj4, ht])
      all_goals (exfalso; interval_cases jw5 <;> omega)
    exact card_K_le_two_mul_masks hh_li (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) hbox
  have hK7_card : (K.filter fun x => l1Weight x ≤ 7).card ≤ 2 * M7.card := by
    have hbox : ∀ x ∈ K.filter (fun x => l1Weight x ≤ 7), ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h i ∧ parMask c ∈ M7 := by
      intro x hx
      obtain ⟨hxK, hxw⟩ := Finset.mem_filter.mp hx
      obtain ⟨c, hcx, hc1, _, _⟩ := hK_unit x hxK hxw
      have hxO := hK_sub hxK
      have hc_odd : Odd (∑ i : Fin 5, (c i).natAbs) :=
        Nat.odd_iff.mpr (linComb_odd_coords (fun i => (mem_ternaryRels.mp (hh_r i)).1)
          (fun i => (Finset.mem_filter.mp (hh_O i)).2)
          (by rw [← hcx]; exact (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1)
          (by rw [← hcx]; exact (Finset.mem_filter.mp hxO).2))
      have hq7 : intNormSq (∑ i : Fin 5, c i • h i) ≤ 7 := by
        rw [← hcx, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]; exact hxw
      have htr := htriple_q c 7 hc1 hq7
      have hmem16 := hodd_mask c hc_odd
      refine ⟨c, hcx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem16
      have hmem_base : ∀ k ∈ ({1, 2, 4, 8, 16, 31} : Finset ℕ), k ∈ M7 := fun k hk => by
        dsimp only [M7]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hk)))))))))
      rcases hmem16 with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm]
      · exact hmem_base 1 (by decide)
      · exact hmem_base 2 (by decide)
      · exact hmem_base 4 (by decide)
      · exact hmem_base 8 (by decide)
      · exact hmem_base 16 (by decide)
      · have ht := htr.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht]))))))))))
      · have ht := htr.2.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht])))))))))
      · have ht := htr.2.2.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht]))))))))
      · have ht := htr.2.2.2.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht])))))))
      · have ht := htr.2.2.2.2.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht]))))))
      · have ht := htr.2.2.2.2.2.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht])))))
      · have ht := htr.2.2.2.2.2.2.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht]))))
      · have ht := htr.2.2.2.2.2.2.2.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht])))
      · have ht := htr.2.2.2.2.2.2.2.2.1 hm; dsimp only [M7]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [ht]))
      · have ht := htr.2.2.2.2.2.2.2.2.2 hm; dsimp only [M7]; exact Finset.mem_union_right _ (by simp [ht])
      · exact hmem_base 31 (by decide)
    exact card_K_le_two_mul_masks hh_li (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) hbox
  set c3u := jw3 + (if jw3 == 3 && t012 ≤ 195 then 1 else 0)
  set c5u := jw5 + (if jw5 ≥ 3 && t012 ≤ 197 then 1 else 0) +
    (if jw5 ≥ 4 then (if t013 ≤ 197 then 1 else 0) + (if t023 ≤ 197 then 1 else 0) + (if t123 ≤ 197 then 1 else 0) else 0)
  let m3 := min b3 (2 * c3u); let m5 := min b5 (2 * c5u); let m7 := min b7 (2 * c7Bound)
  let mFull : ℕ → ℕ := fun w =>
    if w ≤ 3 then m3 else if w ≤ 5 then m5 else if w ≤ 7 then m7
    else if w ≤ nOdd then mFn w else mFn nOdd
  have hmFull_cap : ∀ w, Odd w → 3 ≤ w → w ≤ 21 → (K.filter fun x => l1Weight x ≤ w).card ≤ mFull w := by
    intro w ho h3 h21; dsimp only [mFull]
    split_ifs with hw3 hw5 hw7 hwn
    · have heq : w = 3 := by omega
      subst heq; exact le_min hb3 (le_trans hK3_card (Nat.mul_le_mul_left 2 hM3_card))
    · have heq : w = 5 := by obtain ⟨t, ht⟩ := ho; omega
      subst heq; exact le_min hb5 (le_trans hK5_card (Nat.mul_le_mul_left 2 hM5_card))
    · have heq : w = 7 := by obtain ⟨t, ht⟩ := ho; omega
      subst heq; exact le_min hb7 (le_trans hK7_card (Nat.mul_le_mul_left 2 hM7_card))
    · exact hcap_base w ho h3 hwn
    · have hsub : (K.filter fun x => l1Weight x ≤ w) ⊆ (K.filter fun x => l1Weight x ≤ nOdd) := fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hO_le_nOdd x (hK_sub (Finset.mem_filter.mp hx).1)⟩
      exact le_trans (Finset.card_le_card hsub) (hcap_base nOdd hnOdd_odd (by omega) le_rfl)
  have hchk_max := computeMaxC7_spec (by omega : 1 ≤ c7Bound) hc7_le_max
  have hchk_mono : dedupExactMkOk (r6AbelSum 21 dNum dDen mFull) (abelMInt 21 mFull) 21 dNum dDen 0 0 0 0 0 = true := by
    have hab_eq := r6AbelSum_21_split nOdd dNum dDen m3 m5 m7 mFn
    have hmk_eq := abelMInt_21_split nOdd m3 m5 m7 mFn
    exact dedupExactMkOk_mono_ab_mk (by dsimp only [mFull]; rw [hab_eq]; dsimp only [m3, m5, m7, c3u, c5u]; omega)
      (by dsimp only [mFull]; rw [hmk_eq]; dsimp only [m3, m5, m7, c3u, c5u]; omega) hchk_max
  exact dedup_exact_mk_sound (nOdd := 21) ⟨10, rfl⟩ (by omega) hdDen hδ_lo hδ_hi hv_pos hv_inj
    (fun x hx => le_trans (hO_le_nOdd x hx) hnOdd_le21)
    hK_sub hEpos_ge4 hE_sum hdedup hmFull_cap
    (Finset.empty_subset _) (fun _ h => by simp at h) (Nat.zero_le _)
    (Finset.empty_subset _) (fun _ h => by simp at h) (Nat.zero_le _)
    (by simp) (Or.inl ⟨rfl, rfl⟩) hchk_mono

private lemma lt_lo_add_sub {x lo hi : ℕ} (hhi : x < hi) : x < lo + (hi - lo) := by omega

private lemma u_bounds_of_natAbs {u b : ℕ} {g : ℤ}
    (hu : (u : ℤ) - 32 = g) (hb : g.natAbs ≤ b) (hb5 : b ≤ 5) :
    32 - b ≤ u ∧ u < 32 + b + 1 ∧ u < 32 - b + (2 * b + 1) := by omega

private lemma g_lt_bnd {g b : ℕ} {gz : ℤ}
    (hg : (g : ℤ) = gz) (hb : gz.natAbs ≤ b) :
    g < b + 1 := by omega

private lemma g_le_32_of_natAbs {g b : ℕ} {gz : ℤ}
    (hg : (g : ℤ) = gz) (hb : gz.natAbs ≤ b) (hb5 : b ≤ 5) :
    g ≤ 32 := by omega

private lemma g_le_of_eq_le {g1 g2 : ℕ} {z1 z2 : ℤ}
    (h1 : (g1 : ℤ) = z1) (h2 : (g2 : ℤ) = z2) (hle : z1 ≤ z2) : g1 ≤ g2 := by omega

private lemma u_le_of_sub_le {u1 u2 : ℕ} {z1 z2 : ℤ}
    (h1 : (u1 : ℤ) - 32 = z1) (h2 : (u2 : ℤ) - 32 = z2) (hle : z1 ≤ z2) : u1 ≤ u2 := by omega

private lemma u_ge_32_of_nonneg {u : ℕ} {z : ℤ}
    (h : (u : ℤ) - 32 = z) (hnn : 0 ≤ z) : 32 ≤ u := by omega

private lemma disc_not_lt {bqP bqN cqP cqN a33 d4 det4 detMin : ℕ} {a33i det4i BqZ CqZ : ℤ}
    (ha33 : (a33 : ℤ) = a33i) (hdet4 : (det4 : ℤ) = det4i)
    (hbq : (bqP : ℤ) - (bqN : ℤ) = BqZ) (hcq : (cqP : ℤ) - (cqN : ℤ) = CqZ)
    (hle : detMin ≤ d4 * det4) (hdisc : 0 ≤ BqZ * BqZ - a33i * (CqZ - ((d4 : ℤ) * det4i - (detMin : ℤ)))) :
    ¬ ((if bqP ≥ bqN then bqP - bqN else bqN - bqP) * (if bqP ≥ bqN then bqP - bqN else bqN - bqP) +
        a33 * (d4 * det4 - detMin + cqN) < a33 * cqP) := by
  intro hlt
  have hltZ : ((_ : ℕ) : ℤ) < ((_ : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
  push_cast [Nat.cast_sub hle] at hltZ
  rw [ha33, hdet4] at hltZ
  have h2 : a33i * ((d4 : ℤ) * det4i - (detMin : ℤ) + (cqN : ℤ)) - a33i * (cqP : ℤ) =
      -a33i * (CqZ - ((d4 : ℤ) * det4i - (detMin : ℤ))) := by rw [← hcq]; ring
  split_ifs at hltZ with hge
  · rw [Nat.cast_sub hge] at hltZ
    have h1 : ((bqP : ℤ) - (bqN : ℤ)) * ((bqP : ℤ) - (bqN : ℤ)) = BqZ * BqZ := by rw [hbq]
    linarith only [hltZ, h1, h2, hdisc]
  · rw [Nat.cast_sub (by omega)] at hltZ
    have h1 : ((bqN : ℤ) - (bqP : ℤ)) * ((bqN : ℤ) - (bqP : ℤ)) = BqZ * BqZ := by rw [← hbq]; ring
    linarith only [hltZ, h1, h2, hdisc]

private lemma det5_nat_of_schur {a33 bqP' bqN' cqP cqN d4 det4 u34n rhsP rhsN : ℕ}
    {a33i det4i BqZ CqZ g34Z det5 : ℤ}
    (ha33 : (a33 : ℤ) = a33i) (hdet4 : (det4 : ℤ) = det4i)
    (hbq' : (bqP' : ℤ) - (bqN' : ℤ) = BqZ) (hcq : (cqP : ℤ) - (cqN : ℤ) = CqZ)
    (hu34 : (u34n : ℤ) - 32 = g34Z)
    (hschur : det5 = (d4 : ℤ) * det4i - (a33i * g34Z * g34Z + 2 * BqZ * g34Z + CqZ))
    (hrhs : (rhsP, rhsN) = (if u34n ≥ 32 then (a33 * (u34n - 32) * (u34n - 32) + 2 * bqP' * (u34n - 32) + cqP, 2 * bqN' * (u34n - 32) + cqN)
      else (a33 * (32 - u34n) * (32 - u34n) + 2 * bqN' * (32 - u34n) + cqP, 2 * bqP' * (32 - u34n) + cqN))) :
    ((d4 * det4 + rhsN : ℕ) : ℤ) - (rhsP : ℤ) = det5 := by
  by_cases hge : u34n ≥ 32
  · simp only [hge, ↓reduceIte, Prod.mk.injEq] at hrhs
    rw [hrhs.1, hrhs.2, hschur]
    have hg : ((u34n - 32 : ℕ) : ℤ) = g34Z := by omega
    push_cast; rw [ha33, hdet4, ← hbq', ← hcq, hg]; ring
  · simp only [hge, ↓reduceIte, Prod.mk.injEq] at hrhs
    rw [hrhs.1, hrhs.2, hschur]
    have hg : ((32 - u34n : ℕ) : ℤ) = -g34Z := by omega
    push_cast; rw [ha33, hdet4, ← hbq', ← hcq, hg]; ring

private lemma add_le_add_of_le6 (A a1 a2 a3 a4 a5 a6 : ℕ)
    (h1 : a1 ≤ 1) (h2 : a2 ≤ 1) (h3 : a3 ≤ 1) (h4 : a4 ≤ 1) (h5 : a5 ≤ 1) (h6 : a6 ≤ 1) :
    A + a1 + a2 + a3 + a4 + a5 + a6 + 1 ≤ A + 7 := by omega

private lemma add_le_add_of_le5 (A a1 a2 a3 a4 a5 : ℕ)
    (h1 : a1 ≤ 1) (h2 : a2 ≤ 1) (h3 : a3 ≤ 1) (h4 : a4 ≤ 1) (h5 : a5 ≤ 1) :
    A + a1 + a2 + a3 + a4 + a5 + 1 ≤ A + 6 := by omega

private lemma add_le_add_of_le3 (A a1 a2 a3 : ℕ)
    (h1 : a1 ≤ 1) (h2 : a2 ≤ 1) (h3 : a3 ≤ 1) :
    A + a1 + a2 + a3 + 1 ≤ A + 4 := by omega

set_option maxHeartbeats 600000 in
/-- Soundness of `exactGram5U34` (the innermost `u34` loop + exact cofactors + `checkBox5General`). -/
private lemma exactGram5U34_sound {a nOdd dNum dDen d0 d1 d2 d3 d4 detMin jw3 jw5 b3 b5 b7 abTail21 mkTail21
    g01n g02n u12n g03n u13n u23n g04n u14n u24n u34n
    det4 a33 d4a00_7 d4a11_7 d4a22_7 d4a33_7 det4_7 c7pre maxC7 d4det4 cqP cqN bqP' bqN' b34 : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge7 : 7 ≤ nOdd) (hnOdd_le21 : nOdd ≤ 21) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hO_le_nOdd : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    (hd_ok : d4 ≤ 7 ∧ 3 ≤ d0 ∧ d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d3 ≤ d4)
    (hjw_ok : jw3 ≤ 3 ∧ jw5 ≤ 4)
    {h' : Fin 5 → Fin a → ℤ}
    (h'_O : ∀ i : Fin 5, h' i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (h'_li : LinearIndependent ℚ (fun i => vecQ (h' i)))
    (h'_wt_d : l1Weight (h' 0) = d0 ∧ l1Weight (h' 1) = d1 ∧ l1Weight (h' 2) = d2 ∧ l1Weight (h' 3) = d3 ∧ l1Weight (h' 4) = d4)
    (h'_det_ge : (detMin : ℤ) ≤ (gramMatZ h').det)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (h'_K_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h' i))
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
    (h'_span_Z : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 7 →
      ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h' i ∧ (∀ i : Fin 5, l1Weight x < l1Weight (h' i) → c i = 0))
    (h'_jw3_iff : ∀ i : Fin 5, i.1 < jw3 ↔ l1Weight (h' i) ≤ 3)
    (h'_jw5_iff : ∀ i : Fin 5, i.1 < jw5 ↔ l1Weight (h' i) ≤ 5)
    (h'_span_le3 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 3 →
      vecQ x ∈ Submodule.span ℚ (Set.range fun i : Fin jw3 => vecQ (h' ⟨i.1, by omega⟩)))
    (hg01_eq : (g01n : ℤ) = dotZ (h' 0) (h' 1)) (hg02_eq : (g02n : ℤ) = dotZ (h' 0) (h' 2))
    (hg03_eq : (g03n : ℤ) = dotZ (h' 0) (h' 3)) (hg04_eq : (g04n : ℤ) = dotZ (h' 0) (h' 4))
    (hu12_eq : (u12n : ℤ) - 32 = dotZ (h' 1) (h' 2)) (hu13_eq : (u13n : ℤ) - 32 = dotZ (h' 1) (h' 3))
    (hu23_eq : (u23n : ℤ) - 32 = dotZ (h' 2) (h' 3)) (hu14_eq : (u14n : ℤ) - 32 = dotZ (h' 1) (h' 4))
    (hu24_eq : (u24n : ℤ) - 32 = dotZ (h' 2) (h' 4)) (hu34_eq : (u34n : ℤ) - 32 = dotZ (h' 3) (h' 4))
    (hu34_lo : 32 - b34 ≤ u34n) (hu34_hi : u34n < 32 - b34 + (2 * b34 + 1))
    (hdet4_eq : (det4 : ℤ) = (gramMatZ (fun j : Fin 4 => h' (skipFin (4 : Fin 5) j))).det)
    (hdet5_nat : ∀ (rhsP rhsN : ℕ),
      (rhsP, rhsN) = (if u34n ≥ 32 then (a33 * (u34n - 32) * (u34n - 32) + 2 * bqP' * (u34n - 32) + cqP, 2 * bqN' * (u34n - 32) + cqN)
        else (a33 * (32 - u34n) * (32 - u34n) + 2 * bqN' * (32 - u34n) + cqP, 2 * bqP' * (32 - u34n) + cqN)) →
      ((d4det4 + rhsN : ℕ) : ℤ) - (rhsP : ℤ) = (gramMatZ h').det)
    (hfisch_cof : ∀ {D : ℕ}, (D : ℤ) ≤ (gramMatZ h').det →
      d4a00_7 < 4 * D → d4a11_7 < 4 * D → d4a22_7 < 4 * D → d4a33_7 < 4 * D → det4_7 < 4 * D →
      ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
        x = ∑ i : Fin 5, c i • h' i ∧ (∀ i : Fin 5, (c i).natAbs ≤ 1) ∧
        (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
        (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0))
    (hdet4_7_eq : det4_7 = 7 * det4)
    (hcall_L0 : ∀ {c7B : ℕ},
      (∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
        x = ∑ i : Fin 5, c i • h' i ∧ (∀ i : Fin 5, (c i).natAbs ≤ 1) ∧
        (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
        (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0)) →
      c7pre +
        (if tripleMinShift d0 d3 d4 (32 + g03n) (32 - g03n) (32 + g04n) (32 - g04n) u34n (64 - u34n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d1 d3 d4 u13n (64 - u13n) u14n (64 - u14n) u34n (64 - u34n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d2 d3 d4 u23n (64 - u23n) u24n (64 - u24n) u34n (64 - u34n) ≤ 199 then 1 else 0) + 1 ≤ c7B →
      c7B ≤ maxC7 →
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
          (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ)
    {mFn : ℕ → ℕ}
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w)
    (hb3 : (K.filter fun x => l1Weight x ≤ 3).card ≤ b3)
    (hb5 : (K.filter fun x => l1Weight x ≤ 5).card ≤ b5)
    (hb7 : (K.filter fun x => l1Weight x ≤ 7).card ≤ b7)
    (habTail : abTail21Of nOdd dNum dDen mFn ≤ abTail21)
    (hmkTail : mkTail21Of nOdd mFn ≤ mkTail21)
    (h9 : exactGram5U34 dNum dDen d0 d1 d2 d3 d4 detMin jw3 jw5 b3 b5 b7 abTail21 mkTail21
      g01n g02n u12n g03n u13n u23n g04n u14n u24n
      det4 a33 d4a00_7 d4a11_7 d4a22_7 d4a33_7 det4_7 c7pre maxC7 d4det4 cqP cqN bqP' bqN' b34 = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ := by
  classical
  have h'_r : ∀ i : Fin 5, h' i ∈ ternaryRels v := fun i => (Finset.mem_filter.mp (h'_O i)).1
  have h'_diag : ∀ i : Fin 5, dotZ (h' i) (h' i) = (l1Weight (h' i) : ℤ) := fun i => by
    rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (h'_r i)).1]
  have hd0' : dotZ (h' 0) (h' 0) = (d0 : ℤ) := by rw [h'_diag 0, h'_wt_d.1]
  have hd1' : dotZ (h' 1) (h' 1) = (d1 : ℤ) := by rw [h'_diag 1, h'_wt_d.2.1]
  have hd2' : dotZ (h' 2) (h' 2) = (d2 : ℤ) := by rw [h'_diag 2, h'_wt_d.2.2.1]
  have hd3' : dotZ (h' 3) (h' 3) = (d3 : ℤ) := by rw [h'_diag 3, h'_wt_d.2.2.2.1]
  have hd4' : dotZ (h' 4) (h' 4) = (d4 : ℤ) := by rw [h'_diag 4, h'_wt_d.2.2.2.2]
  set g01Z := dotZ (h' 0) (h' 1); set g02Z := dotZ (h' 0) (h' 2); set g12Z := dotZ (h' 1) (h' 2)
  set g03Z := dotZ (h' 0) (h' 3); set g13Z := dotZ (h' 1) (h' 3); set g23Z := dotZ (h' 2) (h' 3)
  set g04Z := dotZ (h' 0) (h' 4); set g14Z := dotZ (h' 1) (h' 4); set g24Z := dotZ (h' 2) (h' 4); set g34Z := dotZ (h' 3) (h' 4)
  unfold exactGram5U34 at h9
  have h10 := allNatRange_spec h9 u34n hu34_lo hu34_hi
  dsimp only at h10
  set rhsPN : ℕ × ℕ :=
    if u34n ≥ 32 then (a33 * (u34n - 32) * (u34n - 32) + 2 * bqP' * (u34n - 32) + cqP, 2 * bqN' * (u34n - 32) + cqN)
    else (a33 * (32 - u34n) * (32 - u34n) + 2 * bqN' * (32 - u34n) + cqP, 2 * bqP' * (32 - u34n) + cqN)
  have hdet5_eq := hdet5_nat rhsPN.1 rhsPN.2 rfl
  have h10_not : ¬ (d4det4 + rhsPN.2 < rhsPN.1 + detMin) := by omega
  change (if d4det4 + rhsPN.2 < rhsPN.1 + detMin then true else _) = true at h10
  simp only [h10_not, ↓reduceIte] at h10
  set det5n := d4det4 + rhsPN.2 - rhsPN.1
  have hdet5n_eq : (det5n : ℤ) = (gramMatZ h').det := by omega
  set c7v := c7pre +
    (if tripleMinShift d0 d3 d4 (32 + g03n) (32 - g03n) (32 + g04n) (32 - g04n) u34n (64 - u34n) ≤ 199 then 1 else 0) +
    (if tripleMinShift d1 d3 d4 u13n (64 - u13n) u14n (64 - u14n) u34n (64 - u34n) ≤ 199 then 1 else 0) +
    (if tripleMinShift d2 d3 d4 u23n (64 - u23n) u24n (64 - u24n) u34n (64 - u34n) ≤ 199 then 1 else 0) + 1
  by_cases hL0f : (decide (d4a00_7 < 4 * det5n) && decide (d4a11_7 < 4 * det5n) &&
      decide (d4a22_7 < 4 * det5n) && decide (d4a33_7 < 4 * det5n) &&
      decide (det4_7 < 4 * det5n) && decide (c7v ≤ maxC7)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hL0f
    exact hcall_L0 (hfisch_cof (le_of_eq hdet5n_eq) hL0f.1.1.1.1.1 hL0f.1.1.1.1.2 hL0f.1.1.1.2 hL0f.1.1.2 hL0f.1.2)
      le_rfl hL0f.2
  simp only [hL0f, Bool.false_eq_true, ↓reduceIte] at h10
  rw [hg01_eq, hg02_eq, hg03_eq, hg04_eq, hu12_eq, hu13_eq, hu23_eq, hu14_eq, hu24_eq, hu34_eq] at h10
  have hcof0_eq : (adjSym4 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g12Z g13Z g14Z g23Z g24Z g34Z).1 =
      (gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det := by
    rw [gramMatZ_det_fin4]; simp [skipFin, hd1', hd2', hd3', hd4', g12Z, g13Z, g14Z, g23Z, g24Z, g34Z]
  have hcof1_eq : (adjSym4 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) (d4 : ℤ) g02Z g03Z g04Z g23Z g24Z g34Z).1 =
      (gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det := by
    rw [gramMatZ_det_fin4]; simp [skipFin, hd0', hd2', hd3', hd4', g02Z, g03Z, g04Z, g23Z, g24Z, g34Z]
  have hcof2_eq : (adjSym4 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) (d4 : ℤ) g01Z g03Z g04Z g13Z g14Z g34Z).1 =
      (gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det := by
    rw [gramMatZ_det_fin4]; simp [skipFin, hd0', hd1', hd3', hd4', g01Z, g03Z, g04Z, g13Z, g14Z, g34Z]
  have hcof3_eq : (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g01Z g02Z g04Z g12Z g14Z g24Z).1 =
      (gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det := by
    rw [gramMatZ_det_fin4]; simp [skipFin, hd0', hd1', hd2', hd4', g01Z, g02Z, g04Z, g12Z, g14Z, g24Z]
  have hcof_pos : ∀ k : Fin 5, 0 < (gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det ∧
      (detMin : ℤ) ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det * (l1Weight (h' k) : ℤ) := fun k =>
    ⟨gramMatZ_sub_det_pos h'_li _ (skipFin k).injective, le_trans h'_det_ge (det5_le_sub4_mul h' h'_diag k)⟩
  rw [hcof0_eq, hcof1_eq, hcof2_eq, hcof3_eq] at h10
  have h10_c0 : (decide ((gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det ≤ 0) ||
      decide ((gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det * (d0 : ℤ) < (detMin : ℤ))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; have := hcof_pos 0; rw [h'_wt_d.1] at this; omega
  have h10_c1 : (decide ((gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det ≤ 0) ||
      decide ((gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det * (d1 : ℤ) < (detMin : ℤ))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; have := hcof_pos 1; rw [h'_wt_d.2.1] at this; omega
  have h10_c2 : (decide ((gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det ≤ 0) ||
      decide ((gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det * (d2 : ℤ) < (detMin : ℤ))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; have := hcof_pos 2; rw [h'_wt_d.2.2.1] at this; omega
  have h10_c3 : (decide ((gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det ≤ 0) ||
      decide ((gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det * (d3 : ℤ) < (detMin : ℤ))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; have := hcof_pos 3; rw [h'_wt_d.2.2.2.1] at this; omega
  simp only [h10_c0, h10_c1, h10_c2, h10_c3, Bool.false_eq_true, ↓reduceIte] at h10
  set c0n := (gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det.toNat
  set c1n := (gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det.toNat
  set c2n := (gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det.toNat
  set c3n := (gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det.toNat
  have hc_toNat : (c0n : ℤ) = (gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det ∧
      (c1n : ℤ) = (gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det ∧
      (c2n : ℤ) = (gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det ∧
      (c3n : ℤ) = (gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det ∧
      (det4 : ℤ) = (gramMatZ (fun j : Fin 4 => h' (skipFin (4 : Fin 5) j))).det :=
    ⟨Int.toNat_of_nonneg (le_of_lt (hcof_pos 0).1), Int.toNat_of_nonneg (le_of_lt (hcof_pos 1).1),
     Int.toNat_of_nonneg (le_of_lt (hcof_pos 2).1), Int.toNat_of_nonneg (le_of_lt (hcof_pos 3).1), hdet4_eq⟩
  have hcramer_cof : ∀ (k : Fin 5) (c : Fin 5 → ℤ),
      intNormSq (∑ i : Fin 5, c i • h' i) ≤ 7 →
      (gramMatZ h').det * (c k) ^ 2 ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det * 7 := by
    intro k c hq7
    have hcr := gramMat_cramer_cofactor_bound h' c k
    rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at hcr
    have hq7R : (intNormSq (∑ i : Fin 5, c i • h' i) : ℝ) ≤ 7 := by exact_mod_cast hq7
    have hcof_nn : (0 : ℝ) ≤ ((gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det : ℝ) := by
      rw [← gramMat_det_eq_int_cast]; exact gramMat_det_nonneg_R _
    have h1 : ((gramMatZ h').det : ℝ) * ((c k : ℤ) : ℝ) ^ 2 ≤
        ((gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det : ℝ) * 7 :=
      le_trans hcr (mul_le_mul_of_nonneg_left hq7R hcof_nn)
    exact_mod_cast h1
  by_cases hL0e : (decide (7 * c0n < 4 * det5n) && decide (7 * c1n < 4 * det5n) &&
      decide (7 * c2n < 4 * det5n) && decide (7 * c3n < 4 * det5n) &&
      decide (det4_7 < 4 * det5n) && decide (c7v ≤ maxC7)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hL0e
    have hu_exact : ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
        x = ∑ i : Fin 5, c i • h' i ∧ (∀ i : Fin 5, (c i).natAbs ≤ 1) ∧
        (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
        (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0) := by
      intro x hxK hxw
      have hxO := hK_sub hxK
      obtain ⟨c, hcx, hc_hi⟩ := h'_span_Z x hxO hxw
      have hq7 : intNormSq (∑ i : Fin 5, c i • h' i) ≤ 7 := by
        rw [← hcx, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]; exact hxw
      have hdet_pos : 0 < (gramMatZ h').det := gramMatZ_det_pos h'_li
      refine ⟨c, hcx, fun i => ?_, fun hle3 i hi => ?_, fun hle5 i hi => ?_⟩
      · have hcr := hcramer_cof i c hq7
        rcases i with ⟨i, hi⟩
        have hlt : (gramMatZ h').det * (c ⟨i, hi⟩) ^ 2 < (gramMatZ h').det * 4 := by
          interval_cases i
          · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det * 7 at hcr; omega
          · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det * 7 at hcr; omega
          · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det * 7 at hcr; omega
          · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det * 7 at hcr; omega
          · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (4 : Fin 5) j))).det * 7 at hcr; omega
        have hsq : (c ⟨i, hi⟩) ^ 2 < 4 := lt_of_mul_lt_mul_left hlt (le_of_lt hdet_pos)
        have hna : ((c ⟨i, hi⟩).natAbs : ℤ) ^ 2 = (c ⟨i, hi⟩) ^ 2 := Int.natAbs_sq _
        have hnat : (c ⟨i, hi⟩).natAbs * (c ⟨i, hi⟩).natAbs < 4 := by
          have h1 : ((c ⟨i, hi⟩).natAbs : ℤ) * ((c ⟨i, hi⟩).natAbs : ℤ) < 4 := by linarith [sq ((c ⟨i, hi⟩).natAbs : ℤ)]
          exact_mod_cast h1
        by_contra hge
        have hge2 : 2 * 2 ≤ (c ⟨i, hi⟩).natAbs * (c ⟨i, hi⟩).natAbs := Nat.mul_le_mul (by omega) (by omega)
        omega
      · exact hc_hi i (by by_contra hle; exact absurd ((h'_jw3_iff i).mpr (by omega)) (by omega))
      · exact hc_hi i (by by_contra hle; exact absurd ((h'_jw5_iff i).mpr (by omega)) (by omega))
    exact hcall_L0 hu_exact le_rfl hL0e.2
  simp only [hL0e, Bool.false_eq_true, ↓reduceIte] at h10
  have hdet5n_pos : 0 < det5n := by have := gramMatZ_det_pos h'_li; omega
  have hK_box : ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
      x = ∑ i : Fin 5, c i • h' i ∧
      (c 0).natAbs ≤ Nat.sqrt (7 * c0n / det5n) ∧
      (c 1).natAbs ≤ Nat.sqrt (7 * c1n / det5n) ∧
      (c 2).natAbs ≤ Nat.sqrt (7 * c2n / det5n) ∧
      (c 3).natAbs ≤ Nat.sqrt (7 * c3n / det5n) ∧
      (c 4).natAbs ≤ Nat.sqrt (7 * det4 / det5n) ∧
      (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
      (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0) := by
    intro x hxK hxw
    have hxO := hK_sub hxK
    obtain ⟨c, hcx, hc_hi⟩ := h'_span_Z x hxO hxw
    have hq7 : intNormSq (∑ i : Fin 5, c i • h' i) ≤ 7 := by
      rw [← hcx, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]; exact hxw
    have hbd : ∀ (k : Fin 5) (ckn : ℕ), (ckn : ℤ) = (gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det →
        (c k).natAbs ≤ Nat.sqrt (7 * ckn / det5n) := fun k ckn hck => by
      have hcr := hcramer_cof k c hq7
      have hsq : ((c k).natAbs : ℤ) ^ 2 = (c k) ^ 2 := Int.natAbs_sq (c k)
      have hnat : det5n * (c k).natAbs ^ 2 ≤ ckn * 7 := by
        have : (det5n : ℤ) * ((c k).natAbs : ℤ) ^ 2 ≤ (ckn : ℤ) * 7 := by rw [hdet5n_eq, hck, hsq]; exact hcr
        exact_mod_cast this
      exact natAbs_le_sqrt_of_sq_mul_le hdet5n_pos hnat
    refine ⟨c, hcx, hbd 0 c0n hc_toNat.1, hbd 1 c1n hc_toNat.2.1, hbd 2 c2n hc_toNat.2.2.1,
      hbd 3 c3n hc_toNat.2.2.2.1, hbd 4 det4 hc_toNat.2.2.2.2,
      fun hle3 i hi => hc_hi i (by by_contra hle; exact absurd ((h'_jw3_iff i).mpr (by omega)) (by omega)),
      fun hle5 i hi => hc_hi i (by by_contra hle; exact absurd ((h'_jw5_iff i).mpr (by omega)) (by omega))⟩
  exact checkBox5General_sound hnOdd_odd hnOdd_ge7 hnOdd_le21 hdDen hδ_lo hδ_hi hv_pos hv_inj
    hO_le_nOdd h'_O h'_li h'_wt_d ⟨hd_ok.2.2.1, hd_ok.2.2.2.1, hd_ok.2.2.2.2.1, hd_ok.2.2.2.2.2⟩
    (by omega) h'_jw3_iff h'_span_le3 hK_sub hK_uniq h'_K_h hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup
    hK_box hcap_base hb3 hb5 hb7 habTail hmkTail h10

set_option maxHeartbeats 600000 in
/-- Soundness of `exactGram5Inner` for a fixed normalized `4×4` minor `(g01n, g02n, u12n, g03n, u13n, u23n)`. -/
private lemma exactGram5Inner_sound {a nOdd dNum dDen d0 d1 d2 d3 d4 detMin jw3 jw5 b3 b5 b7 abTail21 mkTail21
    g01n g02n u12n g03n u13n u23n g04n u14n u24n u34n : ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge7 : 7 ≤ nOdd) (hnOdd_le21 : nOdd ≤ 21) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hO_le_nOdd : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    (hd_ok : d4 ≤ 7 ∧ 3 ≤ d0 ∧ d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d3 ≤ d4)
    (hjw_ok : jw3 ≤ 3 ∧ jw5 ≤ 4)
    {h' : Fin 5 → Fin a → ℤ}
    (h'_O : ∀ i : Fin 5, h' i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (h'_li : LinearIndependent ℚ (fun i => vecQ (h' i)))
    (h'_wt_d : l1Weight (h' 0) = d0 ∧ l1Weight (h' 1) = d1 ∧ l1Weight (h' 2) = d2 ∧ l1Weight (h' 3) = d3 ∧ l1Weight (h' 4) = d4)
    (h'_det_ge : (detMin : ℤ) ≤ (gramMatZ h').det)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (h'_K_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h' i))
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
    (h'_span_Z : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 7 →
      ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h' i ∧ (∀ i : Fin 5, l1Weight x < l1Weight (h' i) → c i = 0))
    (h'_jw3_iff : ∀ i : Fin 5, i.1 < jw3 ↔ l1Weight (h' i) ≤ 3)
    (h'_jw5_iff : ∀ i : Fin 5, i.1 < jw5 ↔ l1Weight (h' i) ≤ 5)
    (h'_span_le3 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 3 →
      vecQ x ∈ Submodule.span ℚ (Set.range fun i : Fin jw3 => vecQ (h' ⟨i.1, by omega⟩)))
    (hn34 : d3 = d4 → dotZ (h' 0) (h' 3) ≤ dotZ (h' 0) (h' 4) ∧
      (dotZ (h' 0) (h' 3) = dotZ (h' 0) (h' 4) → dotZ (h' 1) (h' 3) ≤ dotZ (h' 1) (h' 4)))
    (hb04 : (dotZ (h' 0) (h' 4)).natAbs ≤ bndOf d0 d4)
    (hb14 : (dotZ (h' 1) (h' 4)).natAbs ≤ bndOf d1 d4)
    (hb24 : (dotZ (h' 2) (h' 4)).natAbs ≤ bndOf d2 d4)
    (hb34 : (dotZ (h' 3) (h' 4)).natAbs ≤ bndOf d3 d4)
    (hdet4_eq : (gramMatZ (fun j : Fin 4 => h' (skipFin (4 : Fin 5) j))).det =
      (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ)
        (dotZ (h' 0) (h' 1)) (dotZ (h' 0) (h' 2)) (dotZ (h' 0) (h' 3))
        (dotZ (h' 1) (h' 2)) (dotZ (h' 1) (h' 3)) (dotZ (h' 2) (h' 3))).1)
    (hdet5_le_det4 : (gramMatZ h').det ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (4 : Fin 5) j))).det * (d4 : ℤ))
    (h3_012 : 0 < detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 1) (h' 1)) (dotZ (h' 2) (h' 2))
        (dotZ (h' 0) (h' 1)) (dotZ (h' 0) (h' 2)) (dotZ (h' 1) (h' 2)) ∧
      (detMin : ℤ) ≤ detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 1) (h' 1)) (dotZ (h' 2) (h' 2))
        (dotZ (h' 0) (h' 1)) (dotZ (h' 0) (h' 2)) (dotZ (h' 1) (h' 2)) * (l1Weight (h' 3) : ℤ) * (l1Weight (h' 4) : ℤ))
    (h3_013 : 0 < detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 1) (h' 1)) (dotZ (h' 3) (h' 3))
        (dotZ (h' 0) (h' 1)) (dotZ (h' 0) (h' 3)) (dotZ (h' 1) (h' 3)) ∧
      (detMin : ℤ) ≤ detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 1) (h' 1)) (dotZ (h' 3) (h' 3))
        (dotZ (h' 0) (h' 1)) (dotZ (h' 0) (h' 3)) (dotZ (h' 1) (h' 3)) * (l1Weight (h' 2) : ℤ) * (l1Weight (h' 4) : ℤ))
    (h3_014 : 0 < detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 1) (h' 1)) (dotZ (h' 4) (h' 4))
        (dotZ (h' 0) (h' 1)) (dotZ (h' 0) (h' 4)) (dotZ (h' 1) (h' 4)) ∧
      (detMin : ℤ) ≤ detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 1) (h' 1)) (dotZ (h' 4) (h' 4))
        (dotZ (h' 0) (h' 1)) (dotZ (h' 0) (h' 4)) (dotZ (h' 1) (h' 4)) * (l1Weight (h' 2) : ℤ) * (l1Weight (h' 3) : ℤ))
    (h3_024 : 0 < detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 2) (h' 2)) (dotZ (h' 4) (h' 4))
        (dotZ (h' 0) (h' 2)) (dotZ (h' 0) (h' 4)) (dotZ (h' 2) (h' 4)) ∧
      (detMin : ℤ) ≤ detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 2) (h' 2)) (dotZ (h' 4) (h' 4))
        (dotZ (h' 0) (h' 2)) (dotZ (h' 0) (h' 4)) (dotZ (h' 2) (h' 4)) * (l1Weight (h' 1) : ℤ) * (l1Weight (h' 3) : ℤ))
    (h3_124 : 0 < detSym3 (dotZ (h' 1) (h' 1)) (dotZ (h' 2) (h' 2)) (dotZ (h' 4) (h' 4))
        (dotZ (h' 1) (h' 2)) (dotZ (h' 1) (h' 4)) (dotZ (h' 2) (h' 4)) ∧
      (detMin : ℤ) ≤ detSym3 (dotZ (h' 1) (h' 1)) (dotZ (h' 2) (h' 2)) (dotZ (h' 4) (h' 4))
        (dotZ (h' 1) (h' 2)) (dotZ (h' 1) (h' 4)) (dotZ (h' 2) (h' 4)) * (l1Weight (h' 0) : ℤ) * (l1Weight (h' 3) : ℤ))
    (h3_123 : 0 < detSym3 (dotZ (h' 1) (h' 1)) (dotZ (h' 2) (h' 2)) (dotZ (h' 3) (h' 3))
        (dotZ (h' 1) (h' 2)) (dotZ (h' 1) (h' 3)) (dotZ (h' 2) (h' 3)) ∧
      (detMin : ℤ) ≤ detSym3 (dotZ (h' 1) (h' 1)) (dotZ (h' 2) (h' 2)) (dotZ (h' 3) (h' 3))
        (dotZ (h' 1) (h' 2)) (dotZ (h' 1) (h' 3)) (dotZ (h' 2) (h' 3)) * (l1Weight (h' 0) : ℤ) * (l1Weight (h' 4) : ℤ))
    (h3_023 : 0 < detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 2) (h' 2)) (dotZ (h' 3) (h' 3))
        (dotZ (h' 0) (h' 2)) (dotZ (h' 0) (h' 3)) (dotZ (h' 2) (h' 3)) ∧
      (detMin : ℤ) ≤ detSym3 (dotZ (h' 0) (h' 0)) (dotZ (h' 2) (h' 2)) (dotZ (h' 3) (h' 3))
        (dotZ (h' 0) (h' 2)) (dotZ (h' 0) (h' 3)) (dotZ (h' 2) (h' 3)) * (l1Weight (h' 1) : ℤ) * (l1Weight (h' 4) : ℤ))
    (h2_04 : 0 < (d0 : ℤ) * (d4 : ℤ) - dotZ (h' 0) (h' 4) * dotZ (h' 0) (h' 4))
    (hg01_eq : (g01n : ℤ) = dotZ (h' 0) (h' 1))
    (hg02_eq : (g02n : ℤ) = dotZ (h' 0) (h' 2))
    (hg03_eq : (g03n : ℤ) = dotZ (h' 0) (h' 3))
    (hg04_eq : (g04n : ℤ) = dotZ (h' 0) (h' 4))
    (hu12_eq : (u12n : ℤ) - 32 = dotZ (h' 1) (h' 2))
    (hu13_eq : (u13n : ℤ) - 32 = dotZ (h' 1) (h' 3))
    (hu23_eq : (u23n : ℤ) - 32 = dotZ (h' 2) (h' 3))
    (hu14_eq : (u14n : ℤ) - 32 = dotZ (h' 1) (h' 4))
    (hu24_eq : (u24n : ℤ) - 32 = dotZ (h' 2) (h' 4))
    (hu34_eq : (u34n : ℤ) - 32 = dotZ (h' 3) (h' 4))
    (hu_le64 : u12n ≤ 64 ∧ u13n ≤ 64 ∧ u23n ≤ 64 ∧ u14n ≤ 64 ∧ u24n ≤ 64 ∧ u34n ≤ 64 ∧
      g01n ≤ 32 ∧ g02n ≤ 32 ∧ g03n ≤ 32 ∧ g04n ≤ 32)
    {mFn : ℕ → ℕ}
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mFn w)
    (hb3 : (K.filter fun x => l1Weight x ≤ 3).card ≤ b3)
    (hb5 : (K.filter fun x => l1Weight x ≤ 5).card ≤ b5)
    (hb7 : (K.filter fun x => l1Weight x ≤ 7).card ≤ b7)
    (habTail : abTail21Of nOdd dNum dDen mFn ≤ abTail21)
    (hmkTail : mkTail21Of nOdd mFn ≤ mkTail21)
    (h6 : exactGram5Inner dNum dDen d0 d1 d2 d3 d4 detMin jw3 jw5 b3 b5 b7 abTail21 mkTail21
      g01n g02n u12n g03n u13n u23n = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ := by
  classical
  have h'_r : ∀ i : Fin 5, h' i ∈ ternaryRels v := fun i => (Finset.mem_filter.mp (h'_O i)).1
  have h'_diag : ∀ i : Fin 5, dotZ (h' i) (h' i) = (l1Weight (h' i) : ℤ) := fun i => by
    rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (h'_r i)).1]
  have hd0' : dotZ (h' 0) (h' 0) = (d0 : ℤ) := by rw [h'_diag 0, h'_wt_d.1]
  have hd1' : dotZ (h' 1) (h' 1) = (d1 : ℤ) := by rw [h'_diag 1, h'_wt_d.2.1]
  have hd2' : dotZ (h' 2) (h' 2) = (d2 : ℤ) := by rw [h'_diag 2, h'_wt_d.2.2.1]
  have hd3' : dotZ (h' 3) (h' 3) = (d3 : ℤ) := by rw [h'_diag 3, h'_wt_d.2.2.2.1]
  have hd4' : dotZ (h' 4) (h' 4) = (d4 : ℤ) := by rw [h'_diag 4, h'_wt_d.2.2.2.2]
  have hbnd_le5 : ∀ x y, x ≤ 7 → y ≤ 7 → bndOf x y ≤ 5 := fun x y hx hy => by unfold bndOf; omega
  set g01Z := dotZ (h' 0) (h' 1); set g02Z := dotZ (h' 0) (h' 2); set g12Z := dotZ (h' 1) (h' 2)
  set g03Z := dotZ (h' 0) (h' 3); set g13Z := dotZ (h' 1) (h' 3); set g23Z := dotZ (h' 2) (h' 3)
  set g04Z := dotZ (h' 0) (h' 4); set g14Z := dotZ (h' 1) (h' 4); set g24Z := dotZ (h' 2) (h' 4); set g34Z := dotZ (h' 3) (h' 4)
  let h4_4 : Fin 4 → Fin a → ℤ := fun j => h' (skipFin (4 : Fin 5) j)
  have hdet4_pos : 0 < (gramMatZ h4_4).det := gramMatZ_sub_det_pos h'_li _ (skipFin (4 : Fin 5)).injective
  have hg12_sub : ((u12n - 32 : ℕ) : ℤ) - ((32 - u12n : ℕ) : ℤ) = g12Z := by clear h6; omega
  have hg13_sub : ((u13n - 32 : ℕ) : ℤ) - ((32 - u13n : ℕ) : ℤ) = g13Z := by clear h6; omega
  have hg23_sub : ((u23n - 32 : ℕ) : ℤ) - ((32 - u23n : ℕ) : ℤ) = g23Z := by clear h6; omega
  -- Pre-compute all range bounds BEFORE unfolding `h6` using pure 1-line helper lemmas (ZERO `omega` in huge context!):
  have hd_le7 : d0 ≤ 7 ∧ d1 ≤ 7 ∧ d2 ≤ 7 ∧ d3 ≤ 7 ∧ d4 ≤ 7 :=
    ⟨le_trans hd_ok.2.2.1 (le_trans hd_ok.2.2.2.1 (le_trans hd_ok.2.2.2.2.1 (le_trans hd_ok.2.2.2.2.2 hd_ok.1))),
     le_trans hd_ok.2.2.2.1 (le_trans hd_ok.2.2.2.2.1 (le_trans hd_ok.2.2.2.2.2 hd_ok.1)),
     le_trans hd_ok.2.2.2.2.1 (le_trans hd_ok.2.2.2.2.2 hd_ok.1),
     le_trans hd_ok.2.2.2.2.2 hd_ok.1, hd_ok.1⟩
  have hg04_lo : (if d3 == d4 then g03n else 0) ≤ g04n := by
    split_ifs with h34
    · exact g_le_of_eq_le hg03_eq hg04_eq (hn34 (beq_iff_eq.mp h34)).1
    · exact Nat.zero_le _
  have hg04_hi : g04n < (if d3 == d4 then g03n else 0) + (bndOf d0 d4 + 1 - (if d3 == d4 then g03n else 0)) :=
    lt_lo_add_sub (g_lt_bnd hg04_eq hb04)
  have hu14_b := u_bounds_of_natAbs hu14_eq hb14 (hbnd_le5 d1 d4 hd_le7.2.1 hd_le7.2.2.2.2)
  have hu24_b := u_bounds_of_natAbs hu24_eq hb24 (hbnd_le5 d2 d4 hd_le7.2.2.1 hd_le7.2.2.2.2)
  have hu34_b := u_bounds_of_natAbs hu34_eq hb34 (hbnd_le5 d3 d4 hd_le7.2.2.2.1 hd_le7.2.2.2.2)
  have hu14_lo : (if (d3 == d4) && (g04n == g03n) then u13n else 32 - bndOf d1 d4) ≤ u14n := by
    split_ifs with hcond
    · obtain ⟨h34, h03⟩ := Bool.and_eq_true _ _ |>.mp hcond
      exact u_le_of_sub_le hu13_eq hu14_eq ((hn34 (beq_iff_eq.mp h34)).2 (by rw [← hg03_eq, ← hg04_eq, beq_iff_eq.mp h03]))
    · exact hu14_b.1
  have hu14_hi : u14n < (if (d3 == d4) && (g04n == g03n) then u13n else 32 - bndOf d1 d4) +
      (32 + bndOf d1 d4 + 1 - (if (d3 == d4) && (g04n == g03n) then u13n else 32 - bndOf d1 d4)) :=
    lt_lo_add_sub hu14_b.2.1
  have hu24_lo : 32 - bndOf d2 d4 ≤ u24n := hu24_b.1
  have hu24_hi : u24n < 32 - bndOf d2 d4 + (2 * bndOf d2 d4 + 1) := hu24_b.2.2
  have hu34_lo : 32 - bndOf d3 d4 ≤ u34n := hu34_b.1
  have hu34_hi : u34n < 32 - bndOf d3 d4 + (2 * bndOf d3 d4 + 1) := hu34_b.2.2
  have h7_not : ¬ (d0 * d4 ≤ g04n * g04n) := by
    have hlt : (g04n : ℤ) * (g04n : ℤ) < (d0 : ℤ) * (d4 : ℤ) := by rw [hg04_eq]; linarith only [h2_04]
    intro hle
    have hleZ : (d0 : ℤ) * (d4 : ℤ) ≤ (g04n : ℤ) * (g04n : ℤ) := by exact_mod_cast hle
    linarith only [hlt, hleZ]
  have hc014_eq : (det3NatPos d0 d1 d4 g01n g04n (u14n - 32) (32 - u14n) : ℤ) =
      detSym3 (d0 : ℤ) (d1 : ℤ) (d4 : ℤ) g01Z g04Z g14Z := by
    clear h6
    have hpn : u14n - 32 = 0 ∨ 32 - u14n = 0 := by omega
    have hsub : ((u14n - 32 : ℕ) : ℤ) - ((32 - u14n : ℕ) : ℤ) = g14Z := by omega
    have hpos := h3_014.1; rw [hd0', hd1', hd4'] at hpos
    have := det3NatPos_eq (d0 := d0) (d1 := d1) (d2 := d4) (g01 := g01n) (g02 := g04n) hpn (by rwa [hg01_eq, hg04_eq, hsub])
    rw [hg01_eq, hg04_eq, hsub] at this; exact this
  have h8_not : (det3NatPos d0 d1 d4 g01n g04n (u14n - 32) (32 - u14n) == 0 ||
      decide (det3NatPos d0 d1 d4 g01n g04n (u14n - 32) (32 - u14n) * d2 * d3 < detMin)) = false := by
    clear h6
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    have hpos := h3_014.1; have hge := h3_014.2
    rw [hd0', hd1', hd4', ← hc014_eq] at hpos
    rw [hd0', hd1', hd4', h'_wt_d.2.2.1, h'_wt_d.2.2.2.1, ← hc014_eq] at hge
    have hgeN : detMin ≤ det3NatPos d0 d1 d4 g01n g04n (u14n - 32) (32 - u14n) * d2 * d3 := by exact_mod_cast hge
    exact ⟨by omega, by omega⟩
  have hc024_eq : (det3NatPos d0 d2 d4 g02n g04n (u24n - 32) (32 - u24n) : ℤ) =
      detSym3 (d0 : ℤ) (d2 : ℤ) (d4 : ℤ) g02Z g04Z g24Z := by
    clear h6
    have hpn : u24n - 32 = 0 ∨ 32 - u24n = 0 := by omega
    have hsub : ((u24n - 32 : ℕ) : ℤ) - ((32 - u24n : ℕ) : ℤ) = g24Z := by omega
    have hpos := h3_024.1; rw [hd0', hd2', hd4'] at hpos
    have := det3NatPos_eq (d0 := d0) (d1 := d2) (d2 := d4) (g01 := g02n) (g02 := g04n) hpn (by rwa [hg02_eq, hg04_eq, hsub])
    rw [hg02_eq, hg04_eq, hsub] at this; exact this
  have h9_not1 : (det3NatPos d0 d2 d4 g02n g04n (u24n - 32) (32 - u24n) == 0 ||
      decide (det3NatPos d0 d2 d4 g02n g04n (u24n - 32) (32 - u24n) * d1 * d3 < detMin)) = false := by
    clear h6
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    have hpos := h3_024.1; have hge := h3_024.2
    rw [hd0', hd2', hd4', ← hc024_eq] at hpos
    rw [hd0', hd2', hd4', h'_wt_d.2.1, h'_wt_d.2.2.2.1, ← hc024_eq] at hge
    have hgeN : detMin ≤ det3NatPos d0 d2 d4 g02n g04n (u24n - 32) (32 - u24n) * d1 * d3 := by exact_mod_cast hge
    exact ⟨by omega, by omega⟩
  have hc124_eq : (det3NatGen d1 d2 d4 (u12n - 32) (32 - u12n) (u14n - 32) (32 - u14n) (u24n - 32) (32 - u24n) : ℤ) =
      detSym3 (d1 : ℤ) (d2 : ℤ) (d4 : ℤ) g12Z g14Z g24Z := by
    clear h6
    have hpn12 : u12n - 32 = 0 ∨ 32 - u12n = 0 := by omega
    have hpn14 : u14n - 32 = 0 ∨ 32 - u14n = 0 := by omega
    have hpn24 : u24n - 32 = 0 ∨ 32 - u24n = 0 := by omega
    have hsub12 : ((u12n - 32 : ℕ) : ℤ) - ((32 - u12n : ℕ) : ℤ) = g12Z := by omega
    have hsub14 : ((u14n - 32 : ℕ) : ℤ) - ((32 - u14n : ℕ) : ℤ) = g14Z := by omega
    have hsub24 : ((u24n - 32 : ℕ) : ℤ) - ((32 - u24n : ℕ) : ℤ) = g24Z := by omega
    have hpos := h3_124.1; rw [hd1', hd2', hd4'] at hpos
    have := det3NatGen_eq (d0 := d1) (d1 := d2) (d2 := d4) hpn12 hpn14 hpn24
      (by rwa [hsub12, hsub14, hsub24])
    rw [hsub12, hsub14, hsub24] at this; exact this
  have h9_not2 : (det3NatGen d1 d2 d4 (u12n - 32) (32 - u12n) (u14n - 32) (32 - u14n) (u24n - 32) (32 - u24n) == 0 ||
      decide (det3NatGen d1 d2 d4 (u12n - 32) (32 - u12n) (u14n - 32) (32 - u14n) (u24n - 32) (32 - u24n) * d0 * d3 < detMin)) = false := by
    clear h6
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    have hpos := h3_124.1; have hge := h3_124.2
    rw [hd1', hd2', hd4', ← hc124_eq] at hpos
    rw [hd1', hd2', hd4', h'_wt_d.1, h'_wt_d.2.2.2.1, ← hc124_eq] at hge
    have hgeN : detMin ≤ det3NatGen d1 d2 d4 (u12n - 32) (32 - u12n) (u14n - 32) (32 - u14n) (u24n - 32) (32 - u24n) * d0 * d3 := by exact_mod_cast hge
    exact ⟨by omega, by omega⟩
  unfold exactGram5Inner at h6
  dsimp only at h6
  rw [hg01_eq, hg02_eq, hg03_eq, hg12_sub, hg13_sub, hg23_sub] at h6
  rcases hadj : adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01Z g02Z g03Z g12Z g13Z g23Z with
    ⟨det4i, a00i, a01i, a02i, a03i, a11i, a12i, a13i, a22i, a23i, a33i⟩
  rw [hadj] at h6 hdet4_eq
  dsimp only at h6 hdet4_eq
  have ha_def : a00i = detSym3 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g12Z g13Z g23Z ∧
      a11i = detSym3 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) g02Z g03Z g23Z ∧
      a22i = detSym3 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) g01Z g03Z g13Z ∧
      a33i = detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) g01Z g02Z g12Z := by
    unfold adjSym4 at hadj
    simp only [Prod.mk.injEq] at hadj
    exact ⟨hadj.2.1.symm, hadj.2.2.2.2.2.1.symm, hadj.2.2.2.2.2.2.2.2.1.symm, hadj.2.2.2.2.2.2.2.2.2.2.symm⟩
  have hdet4_eq' : (gramMatZ h4_4).det = det4i := hdet4_eq
  have ha_pos : 0 < det4i ∧ 0 < a00i ∧ 0 < a11i ∧ 0 < a22i ∧ 0 < a33i := by
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [ha_def.1]; have := h3_123.1; rwa [hd1', hd2', hd3'] at this
    · rw [ha_def.2.1]; have := h3_023.1; rwa [hd0', hd2', hd3'] at this
    · rw [ha_def.2.2.1]; have := h3_013.1; rwa [hd0', hd1', hd3'] at this
    · rw [ha_def.2.2.2]; have := h3_012.1; rwa [hd0', hd1', hd2'] at this
  have hdet4_ge : (((detMin + d4 - 1) / d4 : ℕ) : ℤ) ≤ det4i := by
    have hmul : (detMin : ℤ) ≤ det4i * (d4 : ℤ) := by
      have h1 : (gramMatZ h').det ≤ det4i * (d4 : ℤ) := by simpa [h4_4, hdet4_eq'] using hdet5_le_det4
      omega
    have hd4_pos : 0 < d4 := by omega
    have hnat : detMin ≤ det4i.toNat * d4 := by
      have h1 : (detMin : ℤ) ≤ ((det4i.toNat : ℕ) : ℤ) * (d4 : ℤ) := by
        rw [Int.toNat_of_nonneg (le_of_lt ha_pos.1)]; exact hmul
      exact_mod_cast h1
    have hdiv : (detMin + d4 - 1) / d4 ≤ det4i.toNat := by
      rw [Nat.div_le_iff_le_mul_add_pred hd4_pos, mul_comm]; omega
    omega
  have h6_not : (decide (det4i < (((detMin + d4 - 1) / d4 : ℕ) : ℤ)) ||
      decide (a00i ≤ 0) || decide (a11i ≤ 0) || decide (a22i ≤ 0) || decide (a33i ≤ 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [h6_not, Bool.false_eq_true, ↓reduceIte] at h6
  -- Cramer-Fischer bound for `x ∈ K` with `l1Weight x ≤ 7` from `4×4` cofactors `cof_k`:
  have hcramer_cof : ∀ (k : Fin 5) (c : Fin 5 → ℤ),
      intNormSq (∑ i : Fin 5, c i • h' i) ≤ 7 →
      (gramMatZ h').det * (c k) ^ 2 ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det * 7 := by
    intro k c hq7
    have hcr := gramMat_cramer_cofactor_bound h' c k
    rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at hcr
    have hq7R : (intNormSq (∑ i : Fin 5, c i • h' i) : ℝ) ≤ 7 := by exact_mod_cast hq7
    have hcof_nn : (0 : ℝ) ≤ ((gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det : ℝ) := by
      rw [← gramMat_det_eq_int_cast]; exact gramMat_det_nonneg_R _
    have h1 : ((gramMatZ h').det : ℝ) * ((c k : ℤ) : ℝ) ^ 2 ≤
        ((gramMatZ (fun j : Fin 4 => h' (skipFin k j))).det : ℝ) * 7 :=
      le_trans hcr (mul_le_mul_of_nonneg_left hq7R hcof_nn)
    exact_mod_cast h1
  -- Fischer upper bound on each `4×4` cofactor `cof_k ≤ d4 * a_kk` (`k = 0..3`):
  have hcof_le_d4a :
      (gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det ≤ (d4 : ℤ) * a00i ∧
      (gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det ≤ (d4 : ℤ) * a11i ∧
      (gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det ≤ (d4 : ℤ) * a22i ∧
      (gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det ≤ (d4 : ℤ) * a33i := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := det4_le_sub3_mul (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j)) (fun j => h'_diag _) 3
      rw [gramMatZ_det_fin3] at h1
      have : (gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det ≤
          detSym3 (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g12Z g13Z g23Z * (d4 : ℤ) := by
        simpa [skipFin, hd1', hd2', hd3', h'_wt_d] using h1
      rw [ha_def.1]; linarith
    · have h1 := det4_le_sub3_mul (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j)) (fun j => h'_diag _) 3
      rw [gramMatZ_det_fin3] at h1
      have : (gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det ≤
          detSym3 (d0 : ℤ) (d2 : ℤ) (d3 : ℤ) g02Z g03Z g23Z * (d4 : ℤ) := by
        simpa [skipFin, hd0', hd2', hd3', h'_wt_d] using h1
      rw [ha_def.2.1]; linarith
    · have h1 := det4_le_sub3_mul (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j)) (fun j => h'_diag _) 3
      rw [gramMatZ_det_fin3] at h1
      have : (gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det ≤
          detSym3 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) g01Z g03Z g13Z * (d4 : ℤ) := by
        simpa [skipFin, hd0', hd1', hd3', h'_wt_d] using h1
      rw [ha_def.2.2.1]; linarith
    · have h1 := det4_le_sub3_mul (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j)) (fun j => h'_diag _) 3
      rw [gramMatZ_det_fin3] at h1
      have : (gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det ≤
          detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) g01Z g02Z g12Z * (d4 : ℤ) := by
        simpa [skipFin, hd0', hd1', hd2', h'_wt_d] using h1
      rw [ha_def.2.2.2]; linarith
  -- Helper: from `7 * cof_k < 4 * det5` for all `k = 0..4`, conclude `∀ x ∈ K, l1Weight x ≤ 7 → |c_k| ≤ 1`!
  have hunit_of_cofs :
      (7 * (gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det < 4 * (gramMatZ h').det) →
      (7 * (gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det < 4 * (gramMatZ h').det) →
      (7 * (gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det < 4 * (gramMatZ h').det) →
      (7 * (gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det < 4 * (gramMatZ h').det) →
      (7 * (gramMatZ (fun j : Fin 4 => h' (skipFin (4 : Fin 5) j))).det < 4 * (gramMatZ h').det) →
      ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
        x = ∑ i : Fin 5, c i • h' i ∧ (∀ i : Fin 5, (c i).natAbs ≤ 1) ∧
        (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
        (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0) := by
    intro hc0 hc1 hc2 hc3 hc4 x hxK hxw
    have hxO := hK_sub hxK
    obtain ⟨c, hcx, hc_hi⟩ := h'_span_Z x hxO hxw
    have hq7 : intNormSq (∑ i : Fin 5, c i • h' i) ≤ 7 := by
      rw [← hcx, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]; exact hxw
    have hdet_pos : 0 < (gramMatZ h').det := gramMatZ_det_pos h'_li
    refine ⟨c, hcx, fun i => ?_, fun hle3 i hi => ?_, fun hle5 i hi => ?_⟩
    · have hcr := hcramer_cof i c hq7
      rcases i with ⟨i, hi⟩
      have hlt : (gramMatZ h').det * (c ⟨i, hi⟩) ^ 2 < (gramMatZ h').det * 4 := by
        interval_cases i
        · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (0 : Fin 5) j))).det * 7 at hcr; linarith
        · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (1 : Fin 5) j))).det * 7 at hcr; linarith
        · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (2 : Fin 5) j))).det * 7 at hcr; linarith
        · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (3 : Fin 5) j))).det * 7 at hcr; linarith
        · change _ ≤ (gramMatZ (fun j : Fin 4 => h' (skipFin (4 : Fin 5) j))).det * 7 at hcr; linarith
      have hsq : (c ⟨i, hi⟩) ^ 2 < 4 := lt_of_mul_lt_mul_left hlt (le_of_lt hdet_pos)
      have hna : ((c ⟨i, hi⟩).natAbs : ℤ) ^ 2 = (c ⟨i, hi⟩) ^ 2 := Int.natAbs_sq _
      have hnat : (c ⟨i, hi⟩).natAbs * (c ⟨i, hi⟩).natAbs < 4 := by
        have h1 : ((c ⟨i, hi⟩).natAbs : ℤ) * ((c ⟨i, hi⟩).natAbs : ℤ) < 4 := by linarith [sq ((c ⟨i, hi⟩).natAbs : ℤ)]
        exact_mod_cast h1
      by_contra hge
      have hge2 : 2 * 2 ≤ (c ⟨i, hi⟩).natAbs * (c ⟨i, hi⟩).natAbs := Nat.mul_le_mul (by omega) (by omega)
      omega
    · exact hc_hi i (by by_contra hle; exact absurd ((h'_jw3_iff i).mpr (by omega)) (by omega))
    · exact hc_hi i (by by_contra hle; exact absurd ((h'_jw5_iff i).mpr (by omega)) (by omega))
  -- Helper: Fischer unit-box check at any `D ≤ (gramMatZ h').det`!
  have hunit_of_fisch : ∀ {D : ℕ}, (D : ℤ) ≤ (gramMatZ h').det →
      7 * d4 * a00i.toNat < 4 * D → 7 * d4 * a11i.toNat < 4 * D →
      7 * d4 * a22i.toNat < 4 * D → 7 * d4 * a33i.toNat < 4 * D →
      7 * det4i.toNat < 4 * D →
      ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
        x = ∑ i : Fin 5, c i • h' i ∧ (∀ i : Fin 5, (c i).natAbs ≤ 1) ∧
        (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
        (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0) := fun {D} hD hf0 hf1 hf2 hf3 hf4 => by
    have hcast : ∀ (z : ℤ), 0 < z → 7 * d4 * z.toNat < 4 * D → (7 : ℤ) * ((d4 : ℤ) * z) < 4 * (D : ℤ) := fun z hz hlt => by
      have h1 : ((7 * d4 * z.toNat : ℕ) : ℤ) < ((4 * D : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast at h1; rw [Int.toNat_of_nonneg (le_of_lt hz)] at h1; linarith
    have hf4Z : (7 : ℤ) * det4i < 4 * (D : ℤ) := by
      have h1 : ((7 * det4i.toNat : ℕ) : ℤ) < ((4 * D : ℕ) : ℤ) := by exact_mod_cast hf4
      push_cast at h1; rw [Int.toNat_of_nonneg (le_of_lt ha_pos.1)] at h1; linarith
    exact hunit_of_cofs
      (by linarith [hcof_le_d4a.1, hcast a00i ha_pos.2.1 hf0])
      (by linarith [hcof_le_d4a.2.1, hcast a11i ha_pos.2.2.1 hf1])
      (by linarith [hcof_le_d4a.2.2.1, hcast a22i ha_pos.2.2.2.1 hf2])
      (by linarith [hcof_le_d4a.2.2.2, hcast a33i ha_pos.2.2.2.2 hf3])
      (by change 7 * (gramMatZ h4_4).det < 4 * (gramMatZ h').det; linarith [hdet4_eq'])
  -- Helper to call `unitBox_L0_sound` cleanly!
  have hcall_L0 : ∀ {c7B : ℕ}
      (hu : ∀ x ∈ K, l1Weight x ≤ 7 → ∃ c : Fin 5 → ℤ,
        x = ∑ i : Fin 5, c i • h' i ∧ (∀ i : Fin 5, (c i).natAbs ≤ 1) ∧
        (l1Weight x ≤ 3 → ∀ i : Fin 5, jw3 ≤ i.1 → c i = 0) ∧
        (l1Weight x ≤ 5 → ∀ i : Fin 5, jw5 ≤ i.1 → c i = 0)),
      (5 + (if tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d0 d1 d3 (32 + g01n) (32 - g01n) (32 + g03n) (32 - g03n) u13n (64 - u13n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d0 d2 d3 (32 + g02n) (32 - g02n) (32 + g03n) (32 - g03n) u23n (64 - u23n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d1 d2 d3 u12n (64 - u12n) u13n (64 - u13n) u23n (64 - u23n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d0 d1 d4 (32 + g01n) (32 - g01n) (32 + g04n) (32 - g04n) u14n (64 - u14n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d0 d2 d4 (32 + g02n) (32 - g02n) (32 + g04n) (32 - g04n) u24n (64 - u24n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d1 d2 d4 u12n (64 - u12n) u14n (64 - u14n) u24n (64 - u24n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d0 d3 d4 (32 + g03n) (32 - g03n) (32 + g04n) (32 - g04n) u34n (64 - u34n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d1 d3 d4 u13n (64 - u13n) u14n (64 - u14n) u34n (64 - u34n) ≤ 199 then 1 else 0) +
           (if tripleMinShift d2 d3 d4 u23n (64 - u23n) u24n (64 - u24n) u34n (64 - u34n) ≤ 199 then 1 else 0) + 1 ≤ c7B) →
      (c7B ≤ computeMaxC7 dNum dDen
        (min b3 (2 * (jw3 + (if jw3 == 3 && tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 195 then 1 else 0))))
        (min b5 (2 * (jw5 + (if jw5 ≥ 3 && tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 197 then 1 else 0) +
          (if jw5 ≥ 4 then (if tripleMinShift d0 d1 d3 (32 + g01n) (32 - g01n) (32 + g03n) (32 - g03n) u13n (64 - u13n) ≤ 197 then 1 else 0) +
            (if tripleMinShift d0 d2 d3 (32 + g02n) (32 - g02n) (32 + g03n) (32 - g03n) u23n (64 - u23n) ≤ 197 then 1 else 0) +
            (if tripleMinShift d1 d2 d3 u12n (64 - u12n) u13n (64 - u13n) u23n (64 - u23n) ≤ 197 then 1 else 0) else 0))))
        b7 abTail21 mkTail21) →
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
          (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ := fun hu hge hle =>
    unitBox_L0_sound hnOdd_odd hnOdd_ge7 hnOdd_le21 hdDen hδ_lo hδ_hi hv_pos hv_inj hO_le_nOdd
      h'_O h'_li h'_wt_d hjw_ok.1 hjw_ok.2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      hK_sub hK_uniq hEpos_ge4 hE_sum hdedup hu hcap_base hb3 hb5 hb7 habTail hmkTail hge hle
  -- Subtree prune at G_4!
  by_cases hpr4 : ((decide (7 * d4 * a00i.toNat < 4 * detMin) && decide (7 * d4 * a11i.toNat < 4 * detMin) &&
      decide (7 * d4 * a22i.toNat < 4 * detMin) && decide (7 * d4 * a33i.toNat < 4 * detMin) &&
      decide (7 * det4i.toNat < 4 * detMin)) &&
      decide (5 + (if tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d1 d3 (32 + g01n) (32 - g01n) (32 + g03n) (32 - g03n) u13n (64 - u13n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d2 d3 (32 + g02n) (32 - g02n) (32 + g03n) (32 - g03n) u23n (64 - u23n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d1 d2 d3 u12n (64 - u12n) u13n (64 - u13n) u23n (64 - u23n) ≤ 199 then 1 else 0) + 7 ≤
        computeMaxC7 dNum dDen
          (min b3 (2 * (jw3 + (if jw3 == 3 && tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 195 then 1 else 0))))
          (min b5 (2 * (jw5 + (if jw5 ≥ 3 && tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 197 then 1 else 0) +
            (if jw5 ≥ 4 then (if tripleMinShift d0 d1 d3 (32 + g01n) (32 - g01n) (32 + g03n) (32 - g03n) u13n (64 - u13n) ≤ 197 then 1 else 0) +
              (if tripleMinShift d0 d2 d3 (32 + g02n) (32 - g02n) (32 + g03n) (32 - g03n) u23n (64 - u23n) ≤ 197 then 1 else 0) +
              (if tripleMinShift d1 d2 d3 u12n (64 - u12n) u13n (64 - u13n) u23n (64 - u23n) ≤ 197 then 1 else 0) else 0))))
          b7 abTail21 mkTail21)) = true
  · obtain ⟨hpr4_f, hpr4_c⟩ := Bool.and_eq_true _ _ |>.mp hpr4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr4_f
    have hpr4_le := of_decide_eq_true hpr4_c
    have h01 : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ => by split_ifs <;> omega
    exact hcall_L0 (hunit_of_fisch h'_det_ge hpr4_f.1.1.1.1 hpr4_f.1.1.1.2 hpr4_f.1.1.2 hpr4_f.1.2 hpr4_f.2)
      (add_le_add_of_le6 _ _ _ _ _ _ _
        (h01 (tripleMinShift d0 d1 d4 (32 + g01n) (32 - g01n) (32 + g04n) (32 - g04n) u14n (64 - u14n) ≤ 199))
        (h01 (tripleMinShift d0 d2 d4 (32 + g02n) (32 - g02n) (32 + g04n) (32 - g04n) u24n (64 - u24n) ≤ 199))
        (h01 (tripleMinShift d1 d2 d4 u12n (64 - u12n) u14n (64 - u14n) u24n (64 - u24n) ≤ 199))
        (h01 (tripleMinShift d0 d3 d4 (32 + g03n) (32 - g03n) (32 + g04n) (32 - g04n) u34n (64 - u34n) ≤ 199))
        (h01 (tripleMinShift d1 d3 d4 u13n (64 - u13n) u14n (64 - u14n) u34n (64 - u34n) ≤ 199))
        (h01 (tripleMinShift d2 d3 d4 u23n (64 - u23n) u24n (64 - u24n) u34n (64 - u34n) ≤ 199))) hpr4_le
  simp only [hpr4, Bool.false_eq_true, ↓reduceIte] at h6
  -- Unroll level 7 (`g04n`):
  have h7 := allNatRange_spec h6 g04n hg04_lo hg04_hi
  clear h6
  simp only [h7_not, ↓reduceIte] at h7
  -- Unroll level 8 (`u14n`):
  have h8 := allNatRange_spec h7 u14n hu14_lo hu14_hi
  clear h7
  simp only [h8_not, Bool.false_eq_true, ↓reduceIte] at h8
  -- Subtree prune at `g14`!
  by_cases hpr14 : ((decide (7 * d4 * a00i.toNat < 4 * detMin) && decide (7 * d4 * a11i.toNat < 4 * detMin) &&
      decide (7 * d4 * a22i.toNat < 4 * detMin) && decide (7 * d4 * a33i.toNat < 4 * detMin) &&
      decide (7 * det4i.toNat < 4 * detMin)) &&
      decide (5 + (if tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d1 d3 (32 + g01n) (32 - g01n) (32 + g03n) (32 - g03n) u13n (64 - u13n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d2 d3 (32 + g02n) (32 - g02n) (32 + g03n) (32 - g03n) u23n (64 - u23n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d1 d2 d3 u12n (64 - u12n) u13n (64 - u13n) u23n (64 - u23n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d1 d4 (32 + g01n) (32 - g01n) (32 + g04n) (32 - g04n) u14n (64 - u14n) ≤ 199 then 1 else 0) + 6 ≤
        computeMaxC7 dNum dDen
          (min b3 (2 * (jw3 + (if jw3 == 3 && tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 195 then 1 else 0))))
          (min b5 (2 * (jw5 + (if jw5 ≥ 3 && tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 197 then 1 else 0) +
            (if jw5 ≥ 4 then (if tripleMinShift d0 d1 d3 (32 + g01n) (32 - g01n) (32 + g03n) (32 - g03n) u13n (64 - u13n) ≤ 197 then 1 else 0) +
              (if tripleMinShift d0 d2 d3 (32 + g02n) (32 - g02n) (32 + g03n) (32 - g03n) u23n (64 - u23n) ≤ 197 then 1 else 0) +
              (if tripleMinShift d1 d2 d3 u12n (64 - u12n) u13n (64 - u13n) u23n (64 - u23n) ≤ 197 then 1 else 0) else 0))))
          b7 abTail21 mkTail21)) = true
  · obtain ⟨hpr14_f, hpr14_c⟩ := Bool.and_eq_true _ _ |>.mp hpr14
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr14_f
    have hpr14_le := of_decide_eq_true hpr14_c
    have h01 : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ => by split_ifs <;> omega
    exact hcall_L0 (hunit_of_fisch h'_det_ge hpr14_f.1.1.1.1 hpr14_f.1.1.1.2 hpr14_f.1.1.2 hpr14_f.1.2 hpr14_f.2)
      (add_le_add_of_le5 _ _ _ _ _ _
        (h01 (tripleMinShift d0 d2 d4 (32 + g02n) (32 - g02n) (32 + g04n) (32 - g04n) u24n (64 - u24n) ≤ 199))
        (h01 (tripleMinShift d1 d2 d4 u12n (64 - u12n) u14n (64 - u14n) u24n (64 - u24n) ≤ 199))
        (h01 (tripleMinShift d0 d3 d4 (32 + g03n) (32 - g03n) (32 + g04n) (32 - g04n) u34n (64 - u34n) ≤ 199))
        (h01 (tripleMinShift d1 d3 d4 u13n (64 - u13n) u14n (64 - u14n) u34n (64 - u34n) ≤ 199))
        (h01 (tripleMinShift d2 d3 d4 u23n (64 - u23n) u24n (64 - u24n) u34n (64 - u34n) ≤ 199))) hpr14_le
  simp only [hpr14, Bool.false_eq_true, ↓reduceIte] at h8
  -- Unroll level 9 (`u24n`):
  have h9 := allNatRange_spec h8 u24n hu24_lo hu24_hi
  clear h8
  simp only [h9_not1, Bool.false_eq_true, ↓reduceIte] at h9
  simp only [h9_not2, Bool.false_eq_true, ↓reduceIte] at h9
  -- Subtree prune at `g24`!
  by_cases hpr24 : ((decide (7 * d4 * a00i.toNat < 4 * detMin) && decide (7 * d4 * a11i.toNat < 4 * detMin) &&
      decide (7 * d4 * a22i.toNat < 4 * detMin) && decide (7 * d4 * a33i.toNat < 4 * detMin) &&
      decide (7 * det4i.toNat < 4 * detMin)) &&
      decide (5 + (if tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d1 d3 (32 + g01n) (32 - g01n) (32 + g03n) (32 - g03n) u13n (64 - u13n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d2 d3 (32 + g02n) (32 - g02n) (32 + g03n) (32 - g03n) u23n (64 - u23n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d1 d2 d3 u12n (64 - u12n) u13n (64 - u13n) u23n (64 - u23n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d1 d4 (32 + g01n) (32 - g01n) (32 + g04n) (32 - g04n) u14n (64 - u14n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d0 d2 d4 (32 + g02n) (32 - g02n) (32 + g04n) (32 - g04n) u24n (64 - u24n) ≤ 199 then 1 else 0) +
        (if tripleMinShift d1 d2 d4 u12n (64 - u12n) u14n (64 - u14n) u24n (64 - u24n) ≤ 199 then 1 else 0) + 4 ≤
        computeMaxC7 dNum dDen
          (min b3 (2 * (jw3 + (if jw3 == 3 && tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 195 then 1 else 0))))
          (min b5 (2 * (jw5 + (if jw5 ≥ 3 && tripleMinShift d0 d1 d2 (32 + g01n) (32 - g01n) (32 + g02n) (32 - g02n) u12n (64 - u12n) ≤ 197 then 1 else 0) +
            (if jw5 ≥ 4 then (if tripleMinShift d0 d1 d3 (32 + g01n) (32 - g01n) (32 + g03n) (32 - g03n) u13n (64 - u13n) ≤ 197 then 1 else 0) +
              (if tripleMinShift d0 d2 d3 (32 + g02n) (32 - g02n) (32 + g03n) (32 - g03n) u23n (64 - u23n) ≤ 197 then 1 else 0) +
              (if tripleMinShift d1 d2 d3 u12n (64 - u12n) u13n (64 - u13n) u23n (64 - u23n) ≤ 197 then 1 else 0) else 0))))
          b7 abTail21 mkTail21)) = true
  · obtain ⟨hpr24_f, hpr24_c⟩ := Bool.and_eq_true _ _ |>.mp hpr24
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr24_f
    have hpr24_le := of_decide_eq_true hpr24_c
    have h01 : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ => by split_ifs <;> omega
    exact hcall_L0 (hunit_of_fisch h'_det_ge hpr24_f.1.1.1.1 hpr24_f.1.1.1.2 hpr24_f.1.1.2 hpr24_f.1.2 hpr24_f.2)
      (add_le_add_of_le3 _ _ _ _
        (h01 (tripleMinShift d0 d3 d4 (32 + g03n) (32 - g03n) (32 + g04n) (32 - g04n) u34n (64 - u34n) ≤ 199))
        (h01 (tripleMinShift d1 d3 d4 u13n (64 - u13n) u14n (64 - u14n) u34n (64 - u34n) ≤ 199))
        (h01 (tripleMinShift d2 d3 d4 u23n (64 - u23n) u24n (64 - u24n) u34n (64 - u34n) ≤ 199))) hpr24_le
  simp only [hpr24, Bool.false_eq_true, ↓reduceIte] at h9
  -- Exact Schur identity for `Cq, Bq, det5`:
  have hdet5_schur : (gramMatZ h').det =
      (d4 : ℤ) * det4i - (a33i * g34Z * g34Z + 2 * (a03i * g04Z + a13i * g14Z + a23i * g24Z) * g34Z +
        (a00i * g04Z * g04Z + a11i * g14Z * g14Z + a22i * g24Z * g24Z +
          2 * (a01i * g04Z * g14Z + a02i * g04Z * g24Z + a12i * g14Z * g24Z))) := by
    rw [gramMatZ_det_fin5, hd0', hd1', hd2', hd3', hd4']
    unfold detSym5Schur; rw [hadj]
  -- Relate the pure-`Nat` `(cqP, cqN)` and `(bqP, bqN)` to `Cq` and `Bq`:
  set CqZ : ℤ := a00i * g04Z * g04Z + a11i * g14Z * g14Z + a22i * g24Z * g24Z +
      2 * (a01i * g04Z * g14Z + a02i * g04Z * g24Z + a12i * g14Z * g24Z)
  set BqZ : ℤ := a03i * g04Z + a13i * g14Z + a23i * g24Z
  have hcq_eq : ((a00i.toNat * g04n * g04n + a11i.toNat * (u14n - 32 + (32 - u14n)) * (u14n - 32 + (32 - u14n)) +
        2 * (mulPN ((splitI a01i).1 * g04n) ((splitI a01i).2 * g04n) (u14n - 32) (32 - u14n)).1 +
        a22i.toNat * (u24n - 32 + (32 - u24n)) * (u24n - 32 + (32 - u24n)) +
        2 * ((mulPN ((splitI a02i).1 * g04n) ((splitI a02i).2 * g04n) (u24n - 32) (32 - u24n)).1 +
          (mulPN ((splitI a12i).1 * (u14n - 32) + (splitI a12i).2 * (32 - u14n))
                 ((splitI a12i).1 * (32 - u14n) + (splitI a12i).2 * (u14n - 32)) (u24n - 32) (32 - u24n)).1) : ℕ) : ℤ) -
      ((2 * (mulPN ((splitI a01i).1 * g04n) ((splitI a01i).2 * g04n) (u14n - 32) (32 - u14n)).2 +
        2 * ((mulPN ((splitI a02i).1 * g04n) ((splitI a02i).2 * g04n) (u24n - 32) (32 - u24n)).2 +
          (mulPN ((splitI a12i).1 * (u14n - 32) + (splitI a12i).2 * (32 - u14n))
                 ((splitI a12i).1 * (32 - u14n) + (splitI a12i).2 * (u14n - 32)) (u24n - 32) (32 - u24n)).2) : ℕ) : ℤ) = CqZ := by
    have ha00 := Int.toNat_of_nonneg (le_of_lt ha_pos.2.1)
    have ha11 := Int.toNat_of_nonneg (le_of_lt ha_pos.2.2.1)
    have ha22 := Int.toNat_of_nonneg (le_of_lt ha_pos.2.2.2.1)
    have hs01 := splitI_spec a01i; have hs02 := splitI_spec a02i; have hs12 := splitI_spec a12i
    have hm01 := mulPN_spec ((splitI a01i).1 * g04n) ((splitI a01i).2 * g04n) (u14n - 32) (32 - u14n)
    have hm02 := mulPN_spec ((splitI a02i).1 * g04n) ((splitI a02i).2 * g04n) (u24n - 32) (32 - u24n)
    have hm12 := mulPN_spec ((splitI a12i).1 * (u14n - 32) + (splitI a12i).2 * (32 - u14n))
      ((splitI a12i).1 * (32 - u14n) + (splitI a12i).2 * (u14n - 32)) (u24n - 32) (32 - u24n)
    have hsq14 : (((u14n - 32 + (32 - u14n) : ℕ) : ℤ)) ^ 2 = g14Z ^ 2 := by
      have hpn : u14n - 32 = 0 ∨ 32 - u14n = 0 := by omega
      have hsub : ((u14n - 32 : ℕ) : ℤ) - ((32 - u14n : ℕ) : ℤ) = g14Z := by omega
      rcases hpn with h | h <;> rw [h] at hsub ⊢ <;> push_cast at hsub ⊢ <;> nlinarith only [hsub]
    have hsq24 : (((u24n - 32 + (32 - u24n) : ℕ) : ℤ)) ^ 2 = g24Z ^ 2 := by
      have hpn : u24n - 32 = 0 ∨ 32 - u24n = 0 := by omega
      have hsub : ((u24n - 32 : ℕ) : ℤ) - ((32 - u24n : ℕ) : ℤ) = g24Z := by omega
      rcases hpn with h | h <;> rw [h] at hsub ⊢ <;> push_cast at hsub ⊢ <;> nlinarith only [hsub]
    have hsub14 : ((u14n - 32 : ℕ) : ℤ) - ((32 - u14n : ℕ) : ℤ) = g14Z := by omega
    have hsub24 : ((u24n - 32 : ℕ) : ℤ) - ((32 - u24n : ℕ) : ℤ) = g24Z := by omega
    have hg04' : (g04n : ℤ) = g04Z := hg04_eq
    push_cast at hm01 hm02 hm12 hsq14 hsq24 ⊢
    have hm01' : ((mulPN ((splitI a01i).1 * g04n) ((splitI a01i).2 * g04n) (u14n - 32) (32 - u14n)).1 : ℤ) -
        ((mulPN ((splitI a01i).1 * g04n) ((splitI a01i).2 * g04n) (u14n - 32) (32 - u14n)).2 : ℤ) = a01i * g04Z * g14Z := by
      rw [hm01, hg04', hsub14]; conv_rhs => rw [← hs01]
      ring
    have hm02' : ((mulPN ((splitI a02i).1 * g04n) ((splitI a02i).2 * g04n) (u24n - 32) (32 - u24n)).1 : ℤ) -
        ((mulPN ((splitI a02i).1 * g04n) ((splitI a02i).2 * g04n) (u24n - 32) (32 - u24n)).2 : ℤ) = a02i * g04Z * g24Z := by
      rw [hm02, hg04', hsub24]; conv_rhs => rw [← hs02]
      ring
    have hm12' : ((mulPN ((splitI a12i).1 * (u14n - 32) + (splitI a12i).2 * (32 - u14n))
            ((splitI a12i).1 * (32 - u14n) + (splitI a12i).2 * (u14n - 32)) (u24n - 32) (32 - u24n)).1 : ℤ) -
        ((mulPN ((splitI a12i).1 * (u14n - 32) + (splitI a12i).2 * (32 - u14n))
            ((splitI a12i).1 * (32 - u14n) + (splitI a12i).2 * (u14n - 32)) (u24n - 32) (32 - u24n)).2 : ℤ) = a12i * g14Z * g24Z := by
      rw [hm12, hsub24]; conv_rhs => rw [← hs12, ← hsub14]
      ring
    dsimp only [CqZ]
    rw [ha00, ha11, ha22, hg04']
    linear_combination a11i * hsq14 + a22i * hsq24 + 2 * hm01' + 2 * hm02' + 2 * hm12'
  have hbq_eq : (((splitI a03i).1 * g04n + (mulPN (splitI a13i).1 (splitI a13i).2 (u14n - 32) (32 - u14n)).1 +
        (mulPN (splitI a23i).1 (splitI a23i).2 (u24n - 32) (32 - u24n)).1 : ℕ) : ℤ) -
      (((splitI a03i).2 * g04n + (mulPN (splitI a13i).1 (splitI a13i).2 (u14n - 32) (32 - u14n)).2 +
        (mulPN (splitI a23i).1 (splitI a23i).2 (u24n - 32) (32 - u24n)).2 : ℕ) : ℤ) = BqZ := by
    have hs03 := splitI_spec a03i; have hs13 := splitI_spec a13i; have hs23 := splitI_spec a23i
    have hm13 := mulPN_spec (splitI a13i).1 (splitI a13i).2 (u14n - 32) (32 - u14n)
    have hm23 := mulPN_spec (splitI a23i).1 (splitI a23i).2 (u24n - 32) (32 - u24n)
    have hsub14 : ((u14n - 32 : ℕ) : ℤ) - ((32 - u14n : ℕ) : ℤ) = g14Z := by omega
    have hsub24 : ((u24n - 32 : ℕ) : ℤ) - ((32 - u24n : ℕ) : ℤ) = g24Z := by omega
    dsimp only [BqZ]
    push_cast at hm13 hm23 ⊢
    linear_combination hm13 + hm23 + (g04n : ℤ) * hs03 + a03i * hg04_eq +
      ((u14n - 32 : ℕ) - (32 - u14n : ℕ)) * hs13 + a13i * hsub14 +
      ((u24n - 32 : ℕ) - (32 - u24n : ℕ)) * hs23 + a23i * hsub24
  -- Discriminant is nonneg since `a33 * g34^2 + 2 * Bq * g34 + Cq ≤ qLim`:
  have hdisc_nn : 0 ≤ BqZ * BqZ - a33i * (CqZ - ((d4 : ℤ) * det4i - (detMin : ℤ))) := by
    have hquad_le : a33i * g34Z * g34Z + 2 * BqZ * g34Z + CqZ ≤ (d4 : ℤ) * det4i - (detMin : ℤ) := by
      linarith only [hdet5_schur, h'_det_ge]
    nlinarith only [hquad_le, sq_nonneg (a33i * g34Z + BqZ), ha_pos.2.2.2.2]
  set bqP := (splitI a03i).1 * g04n + (mulPN (splitI a13i).1 (splitI a13i).2 (u14n - 32) (32 - u14n)).1 +
        (mulPN (splitI a23i).1 (splitI a23i).2 (u24n - 32) (32 - u24n)).1
  set bqN := (splitI a03i).2 * g04n + (mulPN (splitI a13i).1 (splitI a13i).2 (u14n - 32) (32 - u14n)).2 +
        (mulPN (splitI a23i).1 (splitI a23i).2 (u24n - 32) (32 - u24n)).2
  set cqP := a00i.toNat * g04n * g04n + a11i.toNat * (u14n - 32 + (32 - u14n)) * (u14n - 32 + (32 - u14n)) +
        2 * (mulPN ((splitI a01i).1 * g04n) ((splitI a01i).2 * g04n) (u14n - 32) (32 - u14n)).1 +
        a22i.toNat * (u24n - 32 + (32 - u24n)) * (u24n - 32 + (32 - u24n)) +
        2 * ((mulPN ((splitI a02i).1 * g04n) ((splitI a02i).2 * g04n) (u24n - 32) (32 - u24n)).1 +
          (mulPN ((splitI a12i).1 * (u14n - 32) + (splitI a12i).2 * (32 - u14n))
                 ((splitI a12i).1 * (32 - u14n) + (splitI a12i).2 * (u14n - 32)) (u24n - 32) (32 - u24n)).1)
  set cqN := 2 * (mulPN ((splitI a01i).1 * g04n) ((splitI a01i).2 * g04n) (u14n - 32) (32 - u14n)).2 +
        2 * ((mulPN ((splitI a02i).1 * g04n) ((splitI a02i).2 * g04n) (u24n - 32) (32 - u24n)).2 +
          (mulPN ((splitI a12i).1 * (u14n - 32) + (splitI a12i).2 * (32 - u14n))
                 ((splitI a12i).1 * (32 - u14n) + (splitI a12i).2 * (u14n - 32)) (u24n - 32) (32 - u24n)).2)
  have hle_q : detMin ≤ d4 * det4i.toNat := by
    have h0 : (gramMatZ h').det ≤ det4i * (d4 : ℤ) := by simpa [h4_4, hdet4_eq'] using hdet5_le_det4
    have h1 : (detMin : ℤ) ≤ (d4 : ℤ) * det4i := by rw [mul_comm]; linarith only [h0, h'_det_ge]
    have h2 : (det4i.toNat : ℤ) = det4i := Int.toNat_of_nonneg (le_of_lt ha_pos.1)
    rw [← h2] at h1; exact_mod_cast h1
  have h9_disc_not : ¬ ((if bqP ≥ bqN then bqP - bqN else bqN - bqP) * (if bqP ≥ bqN then bqP - bqN else bqN - bqP) +
      a33i.toNat * (d4 * det4i.toNat - detMin + cqN) < a33i.toNat * cqP) :=
    disc_not_lt (Int.toNat_of_nonneg (le_of_lt ha_pos.2.2.2.2)) (Int.toNat_of_nonneg (le_of_lt ha_pos.1))
      hbq_eq hcq_eq hle_q hdisc_nn
  simp only [h9_disc_not, ↓reduceIte] at h9
  -- Delegate level 10 (`u34n`) cleanly to `exactGram5U34_sound`!
  set bqP' := if bqP ≥ bqN then bqP - bqN else 0
  set bqN' := if bqN > bqP then bqN - bqP else 0
  have hbq'_eq : (bqP' : ℤ) - (bqN' : ℤ) = BqZ := by
    dsimp only [bqP', bqN']; split_ifs <;> omega
  have hdet5_nat : ∀ (rhsP rhsN : ℕ),
      (rhsP, rhsN) = (if u34n ≥ 32 then (a33i.toNat * (u34n - 32) * (u34n - 32) + 2 * bqP' * (u34n - 32) + cqP, 2 * bqN' * (u34n - 32) + cqN)
        else (a33i.toNat * (32 - u34n) * (32 - u34n) + 2 * bqN' * (32 - u34n) + cqP, 2 * bqP' * (32 - u34n) + cqN)) →
      ((d4 * det4i.toNat + rhsN : ℕ) : ℤ) - (rhsP : ℤ) = (gramMatZ h').det := fun rhsP rhsN hrhs =>
    det5_nat_of_schur (Int.toNat_of_nonneg (le_of_lt ha_pos.2.2.2.2)) (Int.toNat_of_nonneg (le_of_lt ha_pos.1))
      hbq'_eq hcq_eq hu34_eq hdet5_schur hrhs
  exact exactGram5U34_sound hnOdd_odd hnOdd_ge7 hnOdd_le21 hdDen hδ_lo hδ_hi hv_pos hv_inj
    hO_le_nOdd hd_ok hjw_ok h'_O h'_li h'_wt_d h'_det_ge hK_sub hK_uniq h'_K_h
    hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup h'_span_Z h'_jw3_iff h'_jw5_iff h'_span_le3
    hg01_eq hg02_eq hg03_eq hg04_eq hu12_eq hu13_eq hu23_eq hu14_eq hu24_eq hu34_eq
    hu34_lo hu34_hi
    (by rw [Int.toNat_of_nonneg (le_of_lt ha_pos.1), ← hdet4_eq'])
    hdet5_nat (fun hD hf0 hf1 hf2 hf3 hf4 => hunit_of_fisch hD hf0 hf1 hf2 hf3 hf4) rfl
    (fun hu hge hle => hcall_L0 hu hge hle)
    hcap_base hb3 hb5 hb7 habTail hmkTail h9

set_option maxHeartbeats 800000 in
/-- **Master Soundness of `exactGram5Core` (`exactGram5_sym_v5`):**
For any `nOdd ∈ {7, 9, ..., 21}`, any `5`-tuple `h : Fin 5 → Fin a → ℤ` of linearly independent
odd ternary relations with weights `d0 ≤ d1 ≤ d2 ≤ d3 ≤ d4`, integral prefix spans at `w = 3, 5, 7`,
and `det(gramMatZ h) ≥ detMin`: if `exactGram5Core dNum dDen d0 d1 d2 d3 d4 detMin b3 b5 b7 abTail21 mkTail21 = true`,
then `S_O(δ) - S_E(δ) ≤ δ`! -/
theorem exactGram5Core_sound {a nOdd dNum dDen d0 d1 d2 d3 d4 detMin b3 b5 b7 abTail21 mkTail21 : ℕ}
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
    -- Integral representation of every `x ∈ O` with `l1Weight x ≤ w` (`w ∈ {3, 5, 7}`) in `span_ℤ(h)`:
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
    (hchk : exactGram5Core dNum dDen d0 d1 d2 d3 d4 detMin b3 b5 b7 abTail21 mkTail21 = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤ δ := by
  classical
  -- Step 1: Handle `detMin > prod5` via Hadamard bound on `det(gramMatZ h)`!
  unfold exactGram5Core at hchk
  dsimp only at hchk
  by_cases hgt_prod : detMin > d0 * d1 * d2 * d3 * d4
  · exfalso
    have hhad := gramMat_det_le_prod_normSq (fun i : Fin 5 => vecR (h i))
    rw [gramMat_det_eq_int_cast] at hhad
    have hprod_eq : ∏ i : Fin 5, normSq (vecR (h i)) = ((d0 * d1 * d2 * d3 * d4 : ℕ) : ℝ) := by
      simp only [Fin.prod_univ_five, normSq_vecR_eq_intNormSq]
      have hnw : ∀ i : Fin 5, intNormSq (h i) = l1Weight (h i) := fun i =>
        intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
      rw [hnw 0, hnw 1, hnw 2, hnw 3, hnw 4, hh_wt.1, hh_wt.2.1, hh_wt.2.2.1, hh_wt.2.2.2.1, hh_wt.2.2.2.2]
      push_cast; ring
    rw [hprod_eq] at hhad
    have hleZ : (gramMatZ h).det ≤ ((d0 * d1 * d2 * d3 * d4 : ℕ) : ℤ) := by exact_mod_cast hhad
    omega
  simp only [hgt_prod, ↓reduceIte] at hchk
  by_cases hbad_d : (decide (d4 > 7) || decide (d0 < 3) || decide (d1 < d0) || decide (d2 < d1) || decide (d3 < d2) || decide (d4 < d3)) = true
  · simp [hbad_d] at hchk
  simp only [hbad_d, Bool.false_eq_true, ↓reduceIte] at hchk
  have hd_ok : d4 ≤ 7 ∧ 3 ≤ d0 ∧ d0 ≤ d1 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d3 ≤ d4 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_d; omega
  set jw3 := (if d0 ≤ 3 then 1 else 0) + (if d1 ≤ 3 then 1 else 0) + (if d2 ≤ 3 then 1 else 0) +
             (if d3 ≤ 3 then 1 else 0) + (if d4 ≤ 3 then 1 else 0)
  set jw5 := (if d0 ≤ 5 then 1 else 0) + (if d1 ≤ 5 then 1 else 0) + (if d2 ≤ 5 then 1 else 0) +
             (if d3 ≤ 5 then 1 else 0) + (if d4 ≤ 5 then 1 else 0)
  by_cases hbad_jw : (decide (jw3 > 3) || decide (jw5 > 4)) = true
  · simp [hbad_jw] at hchk
  simp only [hbad_jw, Bool.false_eq_true, ↓reduceIte] at hchk
  have hjw_ok : jw3 ≤ 3 ∧ jw5 ≤ 4 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_jw; omega
  -- Step 2: Sign & equal-weight permutation normalize `h` via `exists_norm_fin5`!
  obtain ⟨ε, σ, hε, hσ_wt, _, hn01, hn02, hn03, hn04, hn12_0, hn23, hn34⟩ := exists_norm_fin5 h
  let h' := signPermBasis h ε σ
  obtain ⟨h'_O, h'_wt, h'_li, h'_det, _, _⟩ := signPermBasis_props hh_O hh_li ε hε σ hσ_wt
  have h'_supp : ∀ i : Fin 5, supp (h' i) = supp (h (σ i)) := fun i => by
    dsimp only [h', signPermBasis]
    rcases hε i with h1 | h1 <;> rw [h1] <;> ext t <;> simp [supp]
  have h'_wt_d : l1Weight (h' 0) = d0 ∧ l1Weight (h' 1) = d1 ∧ l1Weight (h' 2) = d2 ∧
      l1Weight (h' 3) = d3 ∧ l1Weight (h' 4) = d4 :=
    ⟨by rw [h'_wt 0, hh_wt.1], by rw [h'_wt 1, hh_wt.2.1], by rw [h'_wt 2, hh_wt.2.2.1],
     by rw [h'_wt 3, hh_wt.2.2.2.1], by rw [h'_wt 4, hh_wt.2.2.2.2]⟩
  have h'_det_ge : (detMin : ℤ) ≤ (gramMatZ h').det := by rw [h'_det]; exact hdet_ge
  have h'_K_h : ∀ i : Fin 5, ∃ y ∈ K, supp y = supp (h' i) := fun i => by
    obtain ⟨y, hyK, hys⟩ := hK_h (σ i); exact ⟨y, hyK, by rw [hys, h'_supp i]⟩
  -- Transfer `hspan_Z` to `h'` (since `σ` preserves `l1Weight` and `ε i = ±1`!):
  have h'_span_Z : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 7 →
      ∃ c : Fin 5 → ℤ, x = ∑ i : Fin 5, c i • h' i ∧
        (∀ i : Fin 5, l1Weight x < l1Weight (h' i) → c i = 0) := by
    intro x hxO hxw
    obtain ⟨c, hcx, hc_hi⟩ := hspan_Z x hxO hxw
    refine ⟨fun i => ε i * c (σ i), ?_, fun i hlt => ?_⟩
    · rw [hcx]
      have hterm : ∀ i : Fin 5, (ε i * c (σ i)) • h' i = c (σ i) • h (σ i) := fun i => by
        funext t; simp only [h', signPermBasis, Pi.smul_apply, smul_eq_mul]
        rcases hε i with h1 | h1 <;> rw [h1] <;> ring
      simp_rw [hterm]
      exact (Equiv.sum_comp σ (fun j : Fin 5 => c j • h j)).symm
    · have hlt' : l1Weight x < l1Weight (h (σ i)) := by rw [hσ_wt i, ← h'_wt i]; exact hlt
      dsimp only; rw [hc_hi (σ i) hlt', mul_zero]
  have hcount_iff : ∀ (k : ℕ) (i : Fin 5),
      i.1 < (if d0 ≤ k then 1 else 0) + (if d1 ≤ k then 1 else 0) + (if d2 ≤ k then 1 else 0) +
            (if d3 ≤ k then 1 else 0) + (if d4 ≤ k then 1 else 0) ↔ l1Weight (h' i) ≤ k := by
    intro k i
    have h01 : d0 ≤ d1 := hd_ok.2.2.1; have h12 : d1 ≤ d2 := hd_ok.2.2.2.1
    have h23 : d2 ≤ d3 := hd_ok.2.2.2.2.1; have h34 : d3 ≤ d4 := hd_ok.2.2.2.2.2
    have haux : ∀ (a0 a1 a2 a3 a4 t : ℕ), a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
        (0 < (if a0 ≤ t then 1 else 0) + (if a1 ≤ t then 1 else 0) + (if a2 ≤ t then 1 else 0) + (if a3 ≤ t then 1 else 0) + (if a4 ≤ t then 1 else 0) ↔ a0 ≤ t) ∧
        (1 < (if a0 ≤ t then 1 else 0) + (if a1 ≤ t then 1 else 0) + (if a2 ≤ t then 1 else 0) + (if a3 ≤ t then 1 else 0) + (if a4 ≤ t then 1 else 0) ↔ a1 ≤ t) ∧
        (2 < (if a0 ≤ t then 1 else 0) + (if a1 ≤ t then 1 else 0) + (if a2 ≤ t then 1 else 0) + (if a3 ≤ t then 1 else 0) + (if a4 ≤ t then 1 else 0) ↔ a2 ≤ t) ∧
        (3 < (if a0 ≤ t then 1 else 0) + (if a1 ≤ t then 1 else 0) + (if a2 ≤ t then 1 else 0) + (if a3 ≤ t then 1 else 0) + (if a4 ≤ t then 1 else 0) ↔ a3 ≤ t) ∧
        (4 < (if a0 ≤ t then 1 else 0) + (if a1 ≤ t then 1 else 0) + (if a2 ≤ t then 1 else 0) + (if a3 ≤ t then 1 else 0) + (if a4 ≤ t then 1 else 0) ↔ a4 ≤ t) := by
      intro a0 a1 a2 a3 a4 t ha0 ha1 ha2 ha3
      by_cases c0 : a0 ≤ t <;> by_cases c1 : a1 ≤ t <;> by_cases c2 : a2 ≤ t <;> by_cases c3 : a3 ≤ t <;> by_cases c4 : a4 ≤ t <;>
        simp [c0, c1, c2, c3, c4] <;> omega
    have ha := haux d0 d1 d2 d3 d4 k h01 h12 h23 h34
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change 0 < _ ↔ l1Weight (h' 0) ≤ k; rw [h'_wt_d.1]; exact ha.1
    · change 1 < _ ↔ l1Weight (h' 1) ≤ k; rw [h'_wt_d.2.1]; exact ha.2.1
    · change 2 < _ ↔ l1Weight (h' 2) ≤ k; rw [h'_wt_d.2.2.1]; exact ha.2.2.1
    · change 3 < _ ↔ l1Weight (h' 3) ≤ k; rw [h'_wt_d.2.2.2.1]; exact ha.2.2.2.1
    · change 4 < _ ↔ l1Weight (h' 4) ≤ k; rw [h'_wt_d.2.2.2.2]; exact ha.2.2.2.2
  have h'_jw3_iff : ∀ i : Fin 5, i.1 < jw3 ↔ l1Weight (h' i) ≤ 3 := hcount_iff 3
  have h'_jw5_iff : ∀ i : Fin 5, i.1 < jw5 ↔ l1Weight (h' i) ≤ 5 := hcount_iff 5
  have h'_span_le3 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ 3 →
      vecQ x ∈ Submodule.span ℚ (Set.range fun i : Fin jw3 => vecQ (h' ⟨i.1, by omega⟩)) := by
    intro x hxO hxw
    obtain ⟨c, hcx, hc_hi⟩ := h'_span_Z x hxO (by omega)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => (c ⟨i.1, by omega⟩ : ℚ), ?_⟩
    funext t
    have ht := congrFun hcx t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at ht ⊢
    rw [ht]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin 5 => j.1 < jw3))]
    · refine Finset.sum_bij (fun (i : Fin jw3) _ => (⟨i.1, by omega⟩ : Fin 5))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · intro j _ hnot
      have hjge : jw3 ≤ j.1 := by simp at hnot; exact hnot
      have hgt3 : 3 < l1Weight (h' j) := by
        by_contra hle; exact absurd ((h'_jw3_iff j).mpr (by omega)) (by omega)
      rw [hc_hi j (by omega)]; simp
  -- Gram entries of `h'` and their bounds!
  have h'_r : ∀ i : Fin 5, h' i ∈ ternaryRels v := fun i => (Finset.mem_filter.mp (h'_O i)).1
  have h'_diag : ∀ i : Fin 5, dotZ (h' i) (h' i) = (l1Weight (h' i) : ℤ) := fun i => by
    rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (h'_r i)).1]
  have hd0' : dotZ (h' 0) (h' 0) = (d0 : ℤ) := by rw [h'_diag 0, h'_wt_d.1]
  have hd1' : dotZ (h' 1) (h' 1) = (d1 : ℤ) := by rw [h'_diag 1, h'_wt_d.2.1]
  have hd2' : dotZ (h' 2) (h' 2) = (d2 : ℤ) := by rw [h'_diag 2, h'_wt_d.2.2.1]
  have hd3' : dotZ (h' 3) (h' 3) = (d3 : ℤ) := by rw [h'_diag 3, h'_wt_d.2.2.2.1]
  have hd4' : dotZ (h' 4) (h' 4) = (d4 : ℤ) := by rw [h'_diag 4, h'_wt_d.2.2.2.2]
  have h_off : ∀ i j : Fin 5, i ≠ j →
      (dotZ (h' i) (h' j)).natAbs ≤ bndOf (l1Weight (h' i)) (l1Weight (h' j)) := fun i j hij => by
    have hne1 : h' i + h' j ≠ 0 := by
      intro h0
      have hlin : ∑ k : Fin 5, ((if k = i then (1 : ℚ) else if k = j then 1 else 0)) • vecQ (h' k) = 0 := by
        funext t
        have ht := congrFun h0 t; simp only [Pi.add_apply, Pi.zero_apply] at ht
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ]
        have hsum : ∑ k : Fin 5, (if k = i then (1 : ℚ) else if k = j then 1 else 0) * (h' k t : ℚ) =
            (h' i t : ℚ) + (h' j t : ℚ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
              (if k = i then (1 : ℚ) else if k = j then 1 else 0) * (h' k t : ℚ) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hkj := Finset.ne_of_mem_erase hk
              have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              simp [hki, hkj]
          rw [hrest, add_zero]; simp [hij.symm]
        rw [hsum]; exact_mod_cast ht
      have h1 := Fintype.linearIndependent_iff.mp h'_li _ hlin i; simp at h1
    have hne2 : h' i - h' j ≠ 0 := by
      intro h0
      have hlin : ∑ k : Fin 5, ((if k = i then (1 : ℚ) else if k = j then -1 else 0)) • vecQ (h' k) = 0 := by
        funext t
        have ht := congrFun h0 t; simp only [Pi.sub_apply, Pi.zero_apply] at ht
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ]
        have hsum : ∑ k : Fin 5, (if k = i then (1 : ℚ) else if k = j then -1 else 0) * (h' k t : ℚ) =
            (h' i t : ℚ) - (h' j t : ℚ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
              (if k = i then (1 : ℚ) else if k = j then -1 else 0) * (h' k t : ℚ) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hkj := Finset.ne_of_mem_erase hk
              have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              simp [hki, hkj]
          rw [hrest, add_zero]; simp [hij.symm, sub_eq_add_neg]
        rw [hsum]; exact_mod_cast ht
      have h1 := Fintype.linearIndependent_iff.mp h'_li _ hlin i; simp at h1
    exact offdiag_dotZ_bound hv_pos hv_inj (h'_r i) (Finset.mem_filter.mp (h'_O i)).2
      (h'_r j) (Finset.mem_filter.mp (h'_O j)).2 hne1 hne2
  set g01Z := dotZ (h' 0) (h' 1); set g02Z := dotZ (h' 0) (h' 2); set g12Z := dotZ (h' 1) (h' 2)
  set g03Z := dotZ (h' 0) (h' 3); set g13Z := dotZ (h' 1) (h' 3); set g23Z := dotZ (h' 2) (h' 3)
  set g04Z := dotZ (h' 0) (h' 4); set g14Z := dotZ (h' 1) (h' 4); set g24Z := dotZ (h' 2) (h' 4); set g34Z := dotZ (h' 3) (h' 4)
  have hb01 : g01Z.natAbs ≤ bndOf d0 d1 := by simpa [h'_wt_d] using h_off 0 1 (by decide)
  have hb02 : g02Z.natAbs ≤ bndOf d0 d2 := by simpa [h'_wt_d] using h_off 0 2 (by decide)
  have hb12 : g12Z.natAbs ≤ bndOf d1 d2 := by simpa [h'_wt_d] using h_off 1 2 (by decide)
  have hb03 : g03Z.natAbs ≤ bndOf d0 d3 := by simpa [h'_wt_d] using h_off 0 3 (by decide)
  have hb13 : g13Z.natAbs ≤ bndOf d1 d3 := by simpa [h'_wt_d] using h_off 1 3 (by decide)
  have hb23 : g23Z.natAbs ≤ bndOf d2 d3 := by simpa [h'_wt_d] using h_off 2 3 (by decide)
  have hb04 : g04Z.natAbs ≤ bndOf d0 d4 := by simpa [h'_wt_d] using h_off 0 4 (by decide)
  have hb14 : g14Z.natAbs ≤ bndOf d1 d4 := by simpa [h'_wt_d] using h_off 1 4 (by decide)
  have hb24 : g24Z.natAbs ≤ bndOf d2 d4 := by simpa [h'_wt_d] using h_off 2 4 (by decide)
  have hb34 : g34Z.natAbs ≤ bndOf d3 d4 := by simpa [h'_wt_d] using h_off 3 4 (by decide)
  have hbnd_le5 : ∀ x y, x ≤ 7 → y ≤ 7 → bndOf x y ≤ 5 := fun x y hx hy => by unfold bndOf; omega
  -- Principal minor inequalities via Fischer (`det5_le_sub4_mul`, `det4_le_sub3_mul`, `det3_le_sub2_mul`)!
  let h4_4 : Fin 4 → Fin a → ℤ := fun j => h' (skipFin (4 : Fin 5) j)
  have h4_4_eq : ∀ j : Fin 4, h4_4 j = h' ⟨j.1, by omega⟩ := fun j => by
    dsimp only [h4_4, skipFin]; congr 1; apply Fin.ext; simp
  have hdet4_eq : (gramMatZ h4_4).det =
      (adjSym4 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) g01Z g02Z g03Z g12Z g13Z g23Z).1 := by
    rw [gramMatZ_det_fin4]
    have h0 : h4_4 0 = h' 0 := h4_4_eq 0
    have h1 : h4_4 1 = h' 1 := h4_4_eq 1
    have h2 : h4_4 2 = h' 2 := h4_4_eq 2
    have h3 : h4_4 3 = h' 3 := h4_4_eq 3
    rw [h0, h1, h2, h3, hd0', hd1', hd2', hd3']
  have hdet5_le_det4 : (gramMatZ h').det ≤ (gramMatZ h4_4).det * (d4 : ℤ) := by
    simpa [h4_4, h'_wt_d] using det5_le_sub4_mul h' h'_diag 4
  have hdet4_pos : 0 < (gramMatZ h4_4).det := gramMatZ_sub_det_pos h'_li _ (skipFin (4 : Fin 5)).injective
  -- Helper for any 3-element subset `(i0, i1, i2)` of `Fin 5` (distinct indices):
  have h3_minor_pos_ge : ∀ (i0 i1 i2 j0 j1 : Fin 5),
      ({i0, i1, i2, j0, j1} : Finset (Fin 5)) = Finset.univ →
      i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 → j0 ≠ j1 →
      0 < detSym3 (dotZ (h' i0) (h' i0)) (dotZ (h' i1) (h' i1)) (dotZ (h' i2) (h' i2))
            (dotZ (h' i0) (h' i1)) (dotZ (h' i0) (h' i2)) (dotZ (h' i1) (h' i2)) ∧
      (detMin : ℤ) ≤ detSym3 (dotZ (h' i0) (h' i0)) (dotZ (h' i1) (h' i1)) (dotZ (h' i2) (h' i2))
            (dotZ (h' i0) (h' i1)) (dotZ (h' i0) (h' i2)) (dotZ (h' i1) (h' i2)) *
            (l1Weight (h' j0) : ℤ) * (l1Weight (h' j1) : ℤ) := by
    intro i0 i1 i2 j0 j1 huniv h01 h02 h12 hj01
    let f3 : Fin 3 → Fin 5 := ![i0, i1, i2]
    have hf3_inj : Function.Injective f3 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        (try rfl) <;>
        (dsimp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab;
         first | exact absurd hab h01 | exact absurd hab.symm h01
               | exact absurd hab h02 | exact absurd hab.symm h02
               | exact absurd hab h12 | exact absurd hab.symm h12)
    have hpos3 : 0 < (gramMatZ (fun t => h' (f3 t))).det := gramMatZ_sub_det_pos h'_li f3 hf3_inj
    rw [gramMatZ_det_fin3] at hpos3
    refine ⟨hpos3, ?_⟩
    -- Drop `j1` then `j0` using `det5_le_sub4_mul` and `det4_le_sub3_mul`!
    have hstep1 := det5_le_sub4_mul h' h'_diag j1
    have hj0_ne_j1 : j0 ≠ j1 := hj01
    have hpre : ∀ x : Fin 5, x ≠ j1 → ∃ y : Fin 4, skipFin j1 y = x := fun x hx => by
      by_cases hlt : x.1 < j1.1
      · exact ⟨⟨x.1, by omega⟩, Fin.ext (by simp [skipFin, hlt])⟩
      · exact ⟨⟨x.1 - 1, by omega⟩, Fin.ext (by have : x.1 ≠ j1.1 := fun h => hx (Fin.ext h); simp [skipFin, show ¬ x.1 - 1 < j1.1 by omega]; omega)⟩
    obtain ⟨j0', hj0'⟩ := hpre j0 hj0_ne_j1
    let h4 := fun j : Fin 4 => h' (skipFin j1 j)
    have hstep2 := det4_le_sub3_mul h4 (fun j => h'_diag (skipFin j1 j)) j0'
    have hdet3_eq : (gramMatZ (fun j : Fin 3 => h4 (skipFin j0' j))).det =
        (gramMatZ (fun t : Fin 3 => h' (f3 t))).det := by
      let g3 : Fin 3 → Fin 5 := fun j => skipFin j1 (skipFin j0' j)
      have hg3_inj : Function.Injective g3 := (skipFin j1).injective.comp (skipFin j0').injective
      have hg3_mem : ∀ j : Fin 3, g3 j ∈ ({i0, i1, i2} : Finset (Fin 5)) := fun j => by
        have hne1 : g3 j ≠ j1 := by
          intro heq
          have hv := congrArg Fin.val heq
          change (if (skipFin j0' j).1 < j1.1 then (skipFin j0' j).1 else (skipFin j0' j).1 + 1) = j1.1 at hv
          split_ifs at hv <;> omega
        have hne0 : g3 j ≠ j0 := by
          rw [← hj0']; intro heq
          have heq' := (skipFin j1).injective heq
          have hv := congrArg Fin.val heq'
          change (if j.1 < j0'.1 then j.1 else j.1 + 1) = j0'.1 at hv
          split_ifs at hv <;> omega
        have hu : g3 j ∈ ({i0, i1, i2, j0, j1} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h hne0
        · exact absurd h hne1
      have hex_perm : ∃ τ : Equiv.Perm (Fin 3), ∀ j : Fin 3, g3 j = f3 (τ j) := by
        have himg : ∀ j : Fin 3, ∃ k : Fin 3, f3 k = g3 j := fun j => by
          have hm := hg3_mem j; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact ⟨0, h.symm⟩
          · exact ⟨1, h.symm⟩
          · exact ⟨2, h.symm⟩
        choose τ hτ using himg
        have hτ_inj : Function.Injective τ := fun a b hab => hg3_inj (by rw [← hτ a, ← hτ b, hab])
        exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), fun j => (hτ j).symm⟩
      obtain ⟨τ, hτ⟩ := hex_perm
      have hsub : gramMatZ (fun j : Fin 3 => h4 (skipFin j0' j)) =
          (gramMatZ (fun t : Fin 3 => h' (f3 t))).submatrix τ τ := by
        ext r1 r2; simp [gramMatZ, h4, g3, hτ]
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [hdet3_eq, gramMatZ_det_fin3] at hstep2
    dsimp only [h4] at hstep2
    rw [hj0'] at hstep2
    have hdj1_nn : (0 : ℤ) ≤ (l1Weight (h' j1) : ℤ) := Nat.cast_nonneg _
    calc (detMin : ℤ) ≤ (gramMatZ h').det := h'_det_ge
      _ ≤ (gramMatZ h4).det * (l1Weight (h' j1) : ℤ) := hstep1
      _ ≤ (detSym3 (dotZ (h' (f3 0)) (h' (f3 0))) (dotZ (h' (f3 1)) (h' (f3 1))) (dotZ (h' (f3 2)) (h' (f3 2)))
            (dotZ (h' (f3 0)) (h' (f3 1))) (dotZ (h' (f3 0)) (h' (f3 2))) (dotZ (h' (f3 1)) (h' (f3 2))) *
            (l1Weight (h' j0) : ℤ)) * (l1Weight (h' j1) : ℤ) := mul_le_mul_of_nonneg_right hstep2 hdj1_nn
      _ = _ := by simp [f3, mul_assoc]
  -- Apply `h3_minor_pos_ge` to the specific triples we prune on (avoiding `Finset` `decide` in kernel!):
  have hfin5_eq : ∀ (a0 a1 a2 a3 a4 : Fin 5),
      (∀ x : Fin 5, x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4) →
      ({a0, a1, a2, a3, a4} : Finset (Fin 5)) = Finset.univ := fun a0 a1 a2 a3 a4 hall => by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]; exact hall x
  have h3_012 := h3_minor_pos_ge 0 1 2 3 4 (hfin5_eq 0 1 2 3 4 fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)
  have h3_013 := h3_minor_pos_ge 0 1 3 2 4 (hfin5_eq 0 1 3 2 4 fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)
  have h3_014 := h3_minor_pos_ge 0 1 4 2 3 (hfin5_eq 0 1 4 2 3 fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)
  have h3_024 := h3_minor_pos_ge 0 2 4 1 3 (hfin5_eq 0 2 4 1 3 fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)
  have h3_124 := h3_minor_pos_ge 1 2 4 0 3 (hfin5_eq 1 2 4 0 3 fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)
  have h3_123 := h3_minor_pos_ge 1 2 3 0 4 (hfin5_eq 1 2 3 0 4 fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)
  have h3_023 := h3_minor_pos_ge 0 2 3 1 4 (hfin5_eq 0 2 3 1 4 fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)
  -- Also `(d0*d1 - g01^2) * d2 * d3 * d4 ≥ detMin` and `d0*d4 - g04^2 > 0`:
  have h2_01 : (detMin : ℤ) ≤ ((d0 : ℤ) * (d1 : ℤ) - g01Z * g01Z) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) := by
    let h3' : Fin 3 → Fin a → ℤ := ![h' 0, h' 1, h' 2]
    have hstep := det3_le_sub2_mul h3' (fun j => by fin_cases j <;> exact h'_diag _) 2
    rw [gramMatZ_det_fin3, gramMatZ_det_fin2] at hstep
    have hs0 : skipFin (2 : Fin 3) 0 = 0 := rfl
    have hs1 : skipFin (2 : Fin 3) 1 = 1 := rfl
    rw [hs0, hs1] at hstep
    dsimp only [h3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hstep
    rw [hd0', hd1', hd2', h'_wt_d.2.2.1] at hstep
    have h3012 := h3_012.2
    rw [hd0', hd1', hd2', h'_wt_d.2.2.2.1, h'_wt_d.2.2.2.2] at h3012
    have hnn34 : (0 : ℤ) ≤ (d3 : ℤ) * (d4 : ℤ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hstep hnn34
    calc (detMin : ℤ) ≤ detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) g01Z g02Z g12Z * (d3 : ℤ) * (d4 : ℤ) := h3012
      _ = detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) g01Z g02Z g12Z * ((d3 : ℤ) * (d4 : ℤ)) := by ring
      _ ≤ (((d0 : ℤ) * (d1 : ℤ) - g01Z * g01Z) * (d2 : ℤ)) * ((d3 : ℤ) * (d4 : ℤ)) := hmul
      _ = ((d0 : ℤ) * (d1 : ℤ) - g01Z * g01Z) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) := by ring
  have h2_04 : 0 < (d0 : ℤ) * (d4 : ℤ) - g04Z * g04Z := by
    let f2 : Fin 2 → Fin 5 := ![0, 4]
    have hpos := gramMatZ_sub_det_pos h'_li f2 (by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (dsimp [f2] at h; cases h))
    rw [gramMatZ_det_fin2] at hpos
    dsimp only [f2, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
    rw [hd0', hd4'] at hpos; exact hpos
  -- Step 3: Instantiate `allNatRange_spec` at the exact `h'` coordinates!
  have hd_le7 : d0 ≤ 7 ∧ d1 ≤ 7 ∧ d2 ≤ 7 ∧ d3 ≤ 7 ∧ d4 ≤ 7 :=
    ⟨le_trans hd_ok.2.2.1 (le_trans hd_ok.2.2.2.1 (le_trans hd_ok.2.2.2.2.1 (le_trans hd_ok.2.2.2.2.2 hd_ok.1))),
     le_trans hd_ok.2.2.2.1 (le_trans hd_ok.2.2.2.2.1 (le_trans hd_ok.2.2.2.2.2 hd_ok.1)),
     le_trans hd_ok.2.2.2.2.1 (le_trans hd_ok.2.2.2.2.2 hd_ok.1),
     le_trans hd_ok.2.2.2.2.2 hd_ok.1, hd_ok.1⟩
  have hu_aux : ∀ (g : ℤ) (b : ℕ), g.natAbs ≤ b → b ≤ 5 → ((g + 32).toNat : ℤ) - 32 = g ∧ (g + 32).toNat ≤ 64 :=
    fun g b h1 h2 => by omega
  set g01n := g01Z.toNat; have hg01_eq : (g01n : ℤ) = g01Z := Int.toNat_of_nonneg hn01
  set g02n := g02Z.toNat; have hg02_eq : (g02n : ℤ) = g02Z := Int.toNat_of_nonneg hn02
  set g03n := g03Z.toNat; have hg03_eq : (g03n : ℤ) = g03Z := Int.toNat_of_nonneg hn03
  set g04n := g04Z.toNat; have hg04_eq : (g04n : ℤ) = g04Z := Int.toNat_of_nonneg hn04
  set u12n := (g12Z + 32).toNat; have hu12_eq : (u12n : ℤ) - 32 = g12Z := (hu_aux g12Z _ hb12 (hbnd_le5 d1 d2 hd_le7.2.1 hd_le7.2.2.1)).1
  set u13n := (g13Z + 32).toNat; have hu13_eq : (u13n : ℤ) - 32 = g13Z := (hu_aux g13Z _ hb13 (hbnd_le5 d1 d3 hd_le7.2.1 hd_le7.2.2.2.1)).1
  set u23n := (g23Z + 32).toNat; have hu23_eq : (u23n : ℤ) - 32 = g23Z := (hu_aux g23Z _ hb23 (hbnd_le5 d2 d3 hd_le7.2.2.1 hd_le7.2.2.2.1)).1
  set u14n := (g14Z + 32).toNat; have hu14_eq : (u14n : ℤ) - 32 = g14Z := (hu_aux g14Z _ hb14 (hbnd_le5 d1 d4 hd_le7.2.1 hd_le7.2.2.2.2)).1
  set u24n := (g24Z + 32).toNat; have hu24_eq : (u24n : ℤ) - 32 = g24Z := (hu_aux g24Z _ hb24 (hbnd_le5 d2 d4 hd_le7.2.2.1 hd_le7.2.2.2.2)).1
  set u34n := (g34Z + 32).toNat; have hu34_eq : (u34n : ℤ) - 32 = g34Z := (hu_aux g34Z _ hb34 (hbnd_le5 d3 d4 hd_le7.2.2.2.1 hd_le7.2.2.2.2)).1
  have hu_le64 : u12n ≤ 64 ∧ u13n ≤ 64 ∧ u23n ≤ 64 ∧ u14n ≤ 64 ∧ u24n ≤ 64 ∧ u34n ≤ 64 ∧
      g01n ≤ 32 ∧ g02n ≤ 32 ∧ g03n ≤ 32 ∧ g04n ≤ 32 :=
    ⟨(hu_aux g12Z _ hb12 (hbnd_le5 d1 d2 hd_le7.2.1 hd_le7.2.2.1)).2,
     (hu_aux g13Z _ hb13 (hbnd_le5 d1 d3 hd_le7.2.1 hd_le7.2.2.2.1)).2,
     (hu_aux g23Z _ hb23 (hbnd_le5 d2 d3 hd_le7.2.2.1 hd_le7.2.2.2.1)).2,
     (hu_aux g14Z _ hb14 (hbnd_le5 d1 d4 hd_le7.2.1 hd_le7.2.2.2.2)).2,
     (hu_aux g24Z _ hb24 (hbnd_le5 d2 d4 hd_le7.2.2.1 hd_le7.2.2.2.2)).2,
     (hu_aux g34Z _ hb34 (hbnd_le5 d3 d4 hd_le7.2.2.2.1 hd_le7.2.2.2.2)).2,
     g_le_32_of_natAbs hg01_eq hb01 (hbnd_le5 d0 d1 hd_le7.1 hd_le7.2.1),
     g_le_32_of_natAbs hg02_eq hb02 (hbnd_le5 d0 d2 hd_le7.1 hd_le7.2.2.1),
     g_le_32_of_natAbs hg03_eq hb03 (hbnd_le5 d0 d3 hd_le7.1 hd_le7.2.2.2.1),
     g_le_32_of_natAbs hg04_eq hb04 (hbnd_le5 d0 d4 hd_le7.1 hd_le7.2.2.2.2)⟩
  -- Pre-compute all range bounds & pruning negations with ZERO `omega` in huge context!
  have hg01_hi : g01n < 0 + (bndOf d0 d1 + 1) := by rw [Nat.zero_add]; exact g_lt_bnd hg01_eq hb01
  have h2_01_pos : 0 < (d0 : ℤ) * (d1 : ℤ) - g01Z * g01Z := by
    let f2 : Fin 2 → Fin 5 := ![0, 1]
    have hpos := gramMatZ_sub_det_pos h'_li f2 (by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (dsimp [f2] at h; cases h))
    rw [gramMatZ_det_fin2] at hpos
    dsimp only [f2, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
    rw [hd0', hd1'] at hpos; exact hpos
  have h1_not : ¬ ((d0 * d1 - g01n * g01n) * d2 * d3 * d4 < detMin) := by
    have hle : g01n * g01n ≤ d0 * d1 := by
      have hpos : (g01n : ℤ) * (g01n : ℤ) < (d0 : ℤ) * (d1 : ℤ) := by rw [hg01_eq]; linarith only [h2_01_pos]
      exact_mod_cast (le_of_lt hpos)
    intro hlt
    have hltZ : (((d0 * d1 - g01n * g01n) * d2 * d3 * d4 : ℕ) : ℤ) < (detMin : ℤ) := Int.ofNat_lt.mpr hlt
    push_cast [Nat.cast_sub hle] at hltZ
    rw [hg01_eq] at hltZ
    linarith only [hltZ, h2_01]
  have hg02_hi : g02n < 0 + (bndOf d0 d2 + 1) := by rw [Nat.zero_add]; exact g_lt_bnd hg02_eq hb02
  have hu12_b := u_bounds_of_natAbs hu12_eq hb12 (hbnd_le5 d1 d2 hd_le7.2.1 hd_le7.2.2.1)
  have hu13_b := u_bounds_of_natAbs hu13_eq hb13 (hbnd_le5 d1 d3 hd_le7.2.1 hd_le7.2.2.2.1)
  have hu23_b := u_bounds_of_natAbs hu23_eq hb23 (hbnd_le5 d2 d3 hd_le7.2.2.1 hd_le7.2.2.2.1)
  have hu12_lo : (if g01n == 0 then 32 else 32 - bndOf d1 d2) ≤ u12n := by
    split_ifs with hg0
    · exact u_ge_32_of_nonneg hu12_eq (hn12_0 (by rw [← hg01_eq, beq_iff_eq.mp hg0]; rfl))
    · exact hu12_b.1
  have hu12_hi : u12n < (if g01n == 0 then 32 else 32 - bndOf d1 d2) +
      (32 + bndOf d1 d2 + 1 - (if g01n == 0 then 32 else 32 - bndOf d1 d2)) :=
    lt_lo_add_sub hu12_b.2.1
  have hc33_eq : (det3NatPos d0 d1 d2 g01n g02n (u12n - 32) (32 - u12n) : ℤ) =
      detSym3 (d0 : ℤ) (d1 : ℤ) (d2 : ℤ) g01Z g02Z g12Z := by
    clear hchk
    have hpn : u12n - 32 = 0 ∨ 32 - u12n = 0 := by omega
    have hsub : ((u12n - 32 : ℕ) : ℤ) - ((32 - u12n : ℕ) : ℤ) = g12Z := by omega
    have hpos := h3_012.1; rw [hd0', hd1', hd2'] at hpos
    have := det3NatPos_eq (d0 := d0) (d1 := d1) (d2 := d2) (g01 := g01n) (g02 := g02n) hpn (by rwa [hg01_eq, hg02_eq, hsub])
    rw [hg01_eq, hg02_eq, hsub] at this; exact this
  have h3_not : (det3NatPos d0 d1 d2 g01n g02n (u12n - 32) (32 - u12n) == 0 ||
      decide (det3NatPos d0 d1 d2 g01n g02n (u12n - 32) (32 - u12n) * d3 * d4 < detMin)) = false := by
    clear hchk
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    have hpos := h3_012.1; have hge := h3_012.2
    rw [hd0', hd1', hd2', ← hc33_eq] at hpos
    rw [hd0', hd1', hd2', h'_wt_d.2.2.2.1, h'_wt_d.2.2.2.2, ← hc33_eq] at hge
    have hgeN : detMin ≤ det3NatPos d0 d1 d2 g01n g02n (u12n - 32) (32 - u12n) * d3 * d4 := by exact_mod_cast hge
    exact ⟨by omega, by omega⟩
  have hg03_lo : (if d2 == d3 then g02n else 0) ≤ g03n := by
    split_ifs with h23
    · have h23h : l1Weight (h 2) = l1Weight (h 3) := by rw [hh_wt.2.2.1, hh_wt.2.2.2.1]; exact beq_iff_eq.mp h23
      exact g_le_of_eq_le hg02_eq hg03_eq (hn23 h23h).1
    · exact Nat.zero_le _
  have hg03_hi : g03n < (if d2 == d3 then g02n else 0) + (bndOf d0 d3 + 1 - (if d2 == d3 then g02n else 0)) :=
    lt_lo_add_sub (g_lt_bnd hg03_eq hb03)
  have hu13_lo : (if (d2 == d3) && (g01n != 0) && (g03n == g02n) then u12n else 32 - bndOf d1 d3) ≤ u13n := by
    split_ifs with hcond
    · obtain ⟨h12, h03⟩ := Bool.and_eq_true _ _ |>.mp hcond
      obtain ⟨h23, hne0⟩ := Bool.and_eq_true _ _ |>.mp h12
      have h23h : l1Weight (h 2) = l1Weight (h 3) := by rw [hh_wt.2.2.1, hh_wt.2.2.2.1]; exact beq_iff_eq.mp h23
      have hneZ : g01Z ≠ 0 := fun hz => bne_iff_ne.mp hne0 (by exact_mod_cast (hg01_eq.trans hz))
      have heq02 : g02Z = g03Z := by rw [← hg02_eq, ← hg03_eq, beq_iff_eq.mp h03]
      exact u_le_of_sub_le hu12_eq hu13_eq ((hn23 h23h).2 hneZ heq02)
    · exact hu13_b.1
  have hu13_hi : u13n < (if (d2 == d3) && (g01n != 0) && (g03n == g02n) then u12n else 32 - bndOf d1 d3) +
      (32 + bndOf d1 d3 + 1 - (if (d2 == d3) && (g01n != 0) && (g03n == g02n) then u12n else 32 - bndOf d1 d3)) :=
    lt_lo_add_sub hu13_b.2.1
  have hc22_eq : (det3NatPos d0 d1 d3 g01n g03n (u13n - 32) (32 - u13n) : ℤ) =
      detSym3 (d0 : ℤ) (d1 : ℤ) (d3 : ℤ) g01Z g03Z g13Z := by
    clear hchk
    have hpn : u13n - 32 = 0 ∨ 32 - u13n = 0 := by omega
    have hsub : ((u13n - 32 : ℕ) : ℤ) - ((32 - u13n : ℕ) : ℤ) = g13Z := by omega
    have hpos := h3_013.1; rw [hd0', hd1', hd3'] at hpos
    have := det3NatPos_eq (d0 := d0) (d1 := d1) (d2 := d3) (g01 := g01n) (g02 := g03n) hpn (by rwa [hg01_eq, hg03_eq, hsub])
    rw [hg01_eq, hg03_eq, hsub] at this; exact this
  have h5_not : (det3NatPos d0 d1 d3 g01n g03n (u13n - 32) (32 - u13n) == 0 ||
      decide (det3NatPos d0 d1 d3 g01n g03n (u13n - 32) (32 - u13n) * d2 * d4 < detMin)) = false := by
    clear hchk
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    have hpos := h3_013.1; have hge := h3_013.2
    rw [hd0', hd1', hd3', ← hc22_eq] at hpos
    rw [hd0', hd1', hd3', h'_wt_d.2.2.1, h'_wt_d.2.2.2.2, ← hc22_eq] at hge
    have hgeN : detMin ≤ det3NatPos d0 d1 d3 g01n g03n (u13n - 32) (32 - u13n) * d2 * d4 := by exact_mod_cast hge
    exact ⟨by omega, by omega⟩
  have hu23_lo : 32 - bndOf d2 d3 ≤ u23n := hu23_b.1
  have hu23_hi : u23n < 32 - bndOf d2 d3 + (2 * bndOf d2 d3 + 1) := hu23_b.2.2
  -- Unroll levels 1..6 cleanly:
  have h1 := allNatRange_spec hchk g01n (Nat.zero_le _) hg01_hi
  clear hchk
  simp only [h1_not, ↓reduceIte] at h1
  have h2 := allNatRange_spec h1 g02n (Nat.zero_le _) hg02_hi
  clear h1
  have h3 := allNatRange_spec h2 u12n hu12_lo hu12_hi
  clear h2
  simp only [h3_not, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := allNatRange_spec h3 g03n hg03_lo hg03_hi
  clear h3
  have h5 := allNatRange_spec h4 u13n hu13_lo hu13_hi
  clear h4
  simp only [h5_not, Bool.false_eq_true, ↓reduceIte] at h5
  have h6 := allNatRange_spec h5 u23n hu23_lo hu23_hi
  clear h5
  exact exactGram5Inner_sound hnOdd_odd hnOdd_ge7 hnOdd_le21 hdDen hδ_lo hδ_hi hv_pos hv_inj
    hO_le_nOdd hd_ok hjw_ok h'_O h'_li h'_wt_d h'_det_ge hK_sub hK_uniq h'_K_h
    hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup h'_span_Z h'_jw3_iff h'_jw5_iff h'_span_le3
    (fun h34 => hn34 (by rw [hh_wt.2.2.2.1, hh_wt.2.2.2.2]; exact h34))
    hb04 hb14 hb24 hb34 hdet4_eq hdet5_le_det4
    h3_012 h3_013 h3_014 h3_024 h3_124 h3_123 h3_023 h2_04
    hg01_eq hg02_eq hg03_eq hg04_eq hu12_eq hu13_eq hu23_eq hu14_eq hu24_eq hu34_eq hu_le64
    hcap_base hb3 hb5 hb7 habTail hmkTail h6

end ExactGram5Core

end LonelyRunner.RelationCapsSpecConeV5

