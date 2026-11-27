module

public import LonelyRunner.Sieve.Lifting
public import LonelyRunner.Sieve.Symmetry

@[expose] public section

/-!
# Fast bitmask set-cover and intermediate-pruned lifting prime-gate checker

Replaces brute-force `B(1, p)^n` enumeration in `Checker.chainSearch` with:
1. **Orbit normalization** (`Symmetry.exists_canonical_improper_primePow`): fixes
   `u 0 % (q^k * p) = 1` (forcing `a 0 = 0` throughout the prime-power prefix, e.g. `[2, 2, 2]`)
   and `1 ≤ u i % p ≤ (p - 1) / 2` for every coordinate.
2. **Bitmask set-cover MRV search at level 1**: tracks uncovered grid times `t ∈ {1..half}`
   in a `Nat` bitmask, branches only on speeds covering the most-constrained uncovered time
   `t*` (with a fast `firstUncovered` shortcut at `rem = 1`), and progressively forbids tried
   candidates to eliminate permutation duplicates.
3. **Intermediate-pruned lifting with `UInt64` fast-witness filtering**: at each lifting step
   `c`, precomputes 64-bit good-time masks for up to 64 fast grid times (`k * p` plus small `t`)
   so ~98% of fiber children are eliminated by a single `UInt64` bitwise AND before ever calling
   full GCD/witness checks, and prunes with `isImproperFast` at every intermediate level.

Main soundness theorems:
* `coverChainSearch_sound` (general prime-power prefix `q ^ k` + arbitrary tail `freeSteps`)
* `coverChainSearch_sound_six` (`n = 6`, `ell = 56`, steps `[2, 2, 2, 7]`)
* `coverChainSearch_sound_seven` (`n = 7`, `ell = 8`, steps `[2, 2, 2]`)
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Self-contained executable primitives -/

/-- Local executable copy of `distToIntNat` for `native_decide`. -/
def coverDistToIntNat (a q : ℕ) : ℕ :=
  min (a % q) (q - a % q)

/-- Integer gap test: `1/(n+1) ≤ ‖t v / q‖`. -/
def coverGapHoldsNat (n t q v : ℕ) : Bool :=
  decide (q ≤ (n + 1) * coverDistToIntNat (t * v) q)

/-- Read a length-`n` list as an `n`-tuple. -/
def coverVecOfList {n : ℕ} (v : List ℕ) : Fin n → ℕ :=
  fun i => (v[i.val]?).getD 0

theorem coverVecOfList_get {n : ℕ} {v : List ℕ} (hlen : v.length = n) (i : Fin n) :
    coverVecOfList (n := n) v i = v[i.val]'(by omega) := by
  simp [coverVecOfList, List.getElem?_eq_getElem (by omega : i.val < v.length)]

theorem coverGapHoldsNat_iff {n t q v : ℕ} (hq : 0 < q) :
    coverGapHoldsNat n t q v = true ↔
      (1 : ℝ) / (n + 1) ≤ distToInt ((t : ℝ) * v / q) := by
  unfold coverGapHoldsNat coverDistToIntNat
  have hcast : ((t : ℝ) * v / q) = (((t * v : ℕ) : ℝ) / q) := by push_cast; rfl
  rw [decide_eq_true_eq, hcast, le_distToInt_nat_div_iff n t v q hq]
  rfl

/-! ### Bit-level helper lemmas -/

theorem testBit_one_shiftLeft (k i : ℕ) :
    (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

theorem testBit_two_pow_sub_one (m i : ℕ) :
    ((1 <<< m) - 1).testBit i = decide (i < m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

/-- Structural universal quantifier over `{0, …, c - 1}` without allocating `List.range c`. -/
def allRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allRange k f

theorem allRange_eq_true {c : ℕ} {f : ℕ → Bool} :
    allRange c f = true ↔ ∀ a < c, f a = true := by
  induction c with
  | zero => simp [allRange]
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ a ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | rfl
      · exact hlt a h
      · exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun a ha => h a (Nat.lt_succ_of_lt ha)⟩

/-! ### Fast allocation-free `isImproperFast` (one-way sound) -/

/-- Allocation-free GCD of all entries of `v` except index `skip`. -/
def gcdSkip (skip : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, acc, [] => acc
  | idx, acc, x :: xs =>
    if idx == skip then gcdSkip skip (idx + 1) acc xs
    else gcdSkip skip (idx + 1) (Nat.gcd acc x) xs

theorem dvd_gcdSkip (d skip idx acc : ℕ) (l : List ℕ) :
    d ∣ gcdSkip skip idx acc l ↔
      d ∣ acc ∧ ∀ (j : ℕ) (_hj : j < l.length), idx + j ≠ skip → d ∣ l[j] := by
  induction l generalizing idx acc with
  | nil => simp [gcdSkip]
  | cons x xs ih =>
    simp only [gcdSkip]
    by_cases h : idx = skip
    · have hb : (idx == skip) = true := beq_iff_eq.mpr h
      simp only [hb, ↓reduceIte, ih]
      constructor
      · rintro ⟨hacc, hxs⟩
        refine ⟨hacc, fun j hj hne => ?_⟩
        cases j with
        | zero => omega
        | succ j' =>
          exact hxs j' (Nat.lt_of_succ_lt_succ hj) (by omega)
      · rintro ⟨hacc, hall⟩
        refine ⟨hacc, fun j hj hne => ?_⟩
        exact hall (j + 1) (Nat.succ_lt_succ hj) (by omega)
    · have hb : (idx == skip) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ih, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hacc, hx⟩, hxs⟩
        refine ⟨hacc, fun j hj hne => ?_⟩
        cases j with
        | zero => exact hx
        | succ j' => exact hxs j' (Nat.lt_of_succ_lt_succ hj) (by omega)
      · rintro ⟨hacc, hall⟩
        refine ⟨⟨hacc, hall 0 (Nat.zero_lt_succ _) (by omega)⟩, fun j hj hne => ?_⟩
        exact hall (j + 1) (Nat.succ_lt_succ hj) (by omega)

theorem gcdSkip_eq_gcdExcept {n : ℕ} {v : List ℕ} (hlen : v.length = n) (i : Fin n) :
    gcdSkip i.val 0 0 v = gcdExcept (coverVecOfList (n := n) v) i := by
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun j hj => ?_
    rw [Finset.mem_erase] at hj
    rw [coverVecOfList_get hlen]
    have hself := (dvd_gcdSkip (gcdSkip i.val 0 0 v) i.val 0 0 v).mp dvd_rfl
    exact hself.2 j.val (by omega) (by simpa using Fin.val_ne_of_ne hj.1)
  · rw [dvd_gcdSkip]
    refine ⟨Nat.dvd_zero _, fun j hj hne => ?_⟩
    have hv : v[j] = coverVecOfList (n := n) v ⟨j, by omega⟩ :=
      (coverVecOfList_get hlen ⟨j, by omega⟩).symm
    rw [hv]
    exact gcdExcept_dvd (fun heq => hne (by simpa using congrArg Fin.val heq))

/-- Fast allocation-free `isGcdCoprime` check. -/
def isGcdCoprimeFast (ell p : ℕ) (v : List ℕ) : Bool :=
  let q := ell * p
  allRange v.length fun i => decide (Nat.gcd (gcdSkip i 0 0 v) q = 1)

theorem isGcdCoprimeFast_iff {n ell p : ℕ} {v : List ℕ} (hlen : v.length = n) :
    isGcdCoprimeFast ell p v = true ↔ isGcdCoprime ell p (coverVecOfList (n := n) v) := by
  unfold isGcdCoprimeFast
  rw [allRange_eq_true]
  constructor
  · intro h i
    have hi := decide_eq_true_eq.mp (h i.val (by omega))
    rwa [gcdSkip_eq_gcdExcept hlen i] at hi
  · intro h i hi
    rw [decide_eq_true_eq, gcdSkip_eq_gcdExcept hlen ⟨i, by omega⟩]
    exact h ⟨i, by omega⟩

/-- Check whether grid time `t / q` satisfies the lonely-runner gap for every speed in `v`. -/
def checkWitnessAt (n q t : ℕ) : List ℕ → Bool
  | [] => true
  | vi :: rest => coverGapHoldsNat n t q vi && checkWitnessAt n q t rest

theorem checkWitnessAt_eq_true {n q t : ℕ} {v : List ℕ} :
    checkWitnessAt n q t v = true ↔ ∀ x ∈ v, coverGapHoldsNat n t q x = true := by
  induction v with
  | nil => simp [checkWitnessAt]
  | cons x xs ih =>
    simp [checkWitnessAt, Bool.and_eq_true, ih]

/-- Scan grid times `k, k - 1, …, 1` for a lonely-runner time witness. -/
def hasTimeWitnessLoop (n q : ℕ) (v : List ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => checkWitnessAt n q (t + 1) v || hasTimeWitnessLoop n q v t

theorem hasTimeWitnessLoop_sound {n ell p k : ℕ} {v : List ℕ}
    (hlen : v.length = n) (hk : k < ell * p)
    (h : hasTimeWitnessLoop n (ell * p) v k = true) :
    hasTimeWitness ell p (coverVecOfList (n := n) v) := by
  have hq : 0 < ell * p := by omega
  induction k with
  | zero => simp [hasTimeWitnessLoop] at h
  | succ t ih =>
    simp only [hasTimeWitnessLoop, Bool.or_eq_true] at h
    rcases h with hw | hrest
    · refine ⟨t + 1, hk, fun i => ?_⟩
      have hx : coverVecOfList (n := n) v i ∈ v := by
        rw [coverVecOfList_get hlen]
        exact List.getElem_mem _
      exact (coverGapHoldsNat_iff hq).mp ((checkWitnessAt_eq_true.mp hw) _ hx)
    · exact ih (by omega) hrest

/-- One-way fast time-witness check scanning `1 .. (ell * p) / 2`. -/
def hasTimeWitnessHalf (n ell p : ℕ) (v : List ℕ) : Bool :=
  let q := ell * p
  hasTimeWitnessLoop n q v (q / 2)

theorem hasTimeWitnessHalf_sound {n ell p : ℕ} {v : List ℕ}
    (hlen : v.length = n) (hq : 0 < ell * p)
    (h : hasTimeWitnessHalf n ell p v = true) :
    hasTimeWitness ell p (coverVecOfList (n := n) v) :=
  hasTimeWitnessLoop_sound hlen (Nat.div_lt_self hq (by omega)) h

/-- Fast one-way check: if this returns `false`, `coverVecOfList v` is NOT `(n, ell, p)`-improper. -/
def isImproperFast (n ell p : ℕ) (v : List ℕ) : Bool :=
  isGcdCoprimeFast ell p v && !hasTimeWitnessHalf n ell p v

theorem isImproperFast_of_isImproper {n ell p : ℕ} {v : List ℕ}
    (hlen : v.length = n) (hq : 0 < ell * p)
    (h : isImproper ell p (coverVecOfList (n := n) v)) :
    isImproperFast n ell p v = true := by
  rw [isImproper_iff] at h
  unfold isImproperFast
  rw [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨(isGcdCoprimeFast_iff hlen).mpr h.2.1, ?_⟩
  cases hw : hasTimeWitnessHalf n ell p v
  · rfl
  · exact absurd (hasTimeWitnessHalf_sound hlen hq hw) h.2.2

/-! ### `UInt64` fast-witness filter for fiber lifting -/

/-- Build a 64-bit mask whose bit `j` (`j < min 64 ts.length`) is `1` iff `coverGapHoldsNat` holds
for speed `ui` at grid time `ts[j] / q`. -/
def goodMaskFor (n q ui : ℕ) (ts : List ℕ) : UInt64 :=
  ts.foldr (fun t acc => (acc <<< 1) ||| (if coverGapHoldsNat n t q ui then 1 else 0)) 0

/-- 64-bit mask with bits `0 .. min 64 ts.length - 1` set to `1`. -/
def allBitsMask (ts : List ℕ) : UInt64 :=
  ts.foldr (fun _ acc => (acc <<< 1) ||| 1) 0

theorem testBit_uint64_shift1_or_zero (m b : UInt64) :
    ((m <<< 1) ||| b).toNat.testBit 0 = b.toNat.testBit 0 := by
  rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft]
  have hmod1 : (1 : UInt64).toNat % 64 = 1 := by decide
  rw [hmod1, Nat.testBit_mod_two_pow]
  simp

theorem testBit_uint64_shift1_or_succ (m b : UInt64) (hb : b.toNat ≤ 1) (j' : ℕ) (hj : j' + 1 < 64) :
    ((m <<< 1) ||| b).toNat.testBit (j' + 1) = m.toNat.testBit j' := by
  rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft]
  have hmod1 : (1 : UInt64).toNat % 64 = 1 := by decide
  rw [hmod1, Nat.testBit_mod_two_pow]
  have hj_lt : decide (j' + 1 < 64) = true := decide_eq_true hj
  rw [hj_lt, Bool.true_and]
  have hb0 : b.toNat.testBit (j' + 1) = false := by
    apply Nat.testBit_lt_two_pow
    calc b.toNat ≤ 1 := hb
      _ < 2 ^ (j' + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  rw [hb0, Bool.or_false, Nat.testBit_shiftLeft]
  simp

theorem testBit_goodMaskFor (n q ui : ℕ) (ts : List ℕ) (j : ℕ) (hj : j < 64) :
    (goodMaskFor n q ui ts).toNat.testBit j =
      if h : j < ts.length then coverGapHoldsNat n ts[j] q ui else false := by
  induction ts generalizing j with
  | nil =>
    simp [goodMaskFor]
  | cons t rest ih =>
    unfold goodMaskFor at ih ⊢
    simp only [List.foldr_cons]
    have hb : (if coverGapHoldsNat n t q ui then (1 : UInt64) else 0).toNat ≤ 1 := by
      cases coverGapHoldsNat n t q ui <;> decide
    cases j with
    | zero =>
      rw [testBit_uint64_shift1_or_zero]
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      cases coverGapHoldsNat n t q ui <;> decide
    | succ j' =>
      rw [testBit_uint64_shift1_or_succ _ _ hb j' hj, ih j' (by omega)]
      simp

theorem testBit_allBitsMask (ts : List ℕ) (j : ℕ) (hj : j < 64) :
    (allBitsMask ts).toNat.testBit j = decide (j < ts.length) := by
  induction ts generalizing j with
  | nil =>
    simp [allBitsMask]
  | cons _ rest ih =>
    unfold allBitsMask at ih ⊢
    simp only [List.foldr_cons]
    have hb : (1 : UInt64).toNat ≤ 1 := by decide
    cases j with
    | zero =>
      rw [testBit_uint64_shift1_or_zero]
      simp only [List.length_cons, Nat.zero_lt_succ, decide_true]
      decide
    | succ j' =>
      rw [testBit_uint64_shift1_or_succ _ _ hb j' hj, ih j' (by omega)]
      simp

theorem exists_testBit_of_uint64_ne_zero {x : UInt64} (hx : x ≠ 0) :
    ∃ j < 64, x.toNat.testBit j = true := by
  by_contra h
  have hall : ∀ j : ℕ, x.toNat.testBit j = false := by
    intro j
    by_cases hj : j < 64
    · cases hb : x.toNat.testBit j
      · rfl
      · exact absurd ⟨j, hj, hb⟩ h
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.toBitVec.isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have hx0 : x.toNat = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [hall j]
  exact hx (UInt64.toNat_inj.mp hx0)

/-- Candidate fast grid times at level `c * ell`: multiples of `p` (`k * p` for
`1 ≤ k ≤ (c * ell) / 2`) followed by small times `1..32`, capped to 64 entries and `< q`. -/
def fastTimesList (c ell p : ℕ) : List ℕ :=
  let q := (c * ell) * p
  let pMults := (List.range' 1 ((c * ell) / 2)).map (· * p)
  let smalls := (List.range' 1 32).filter (fun t => decide (t < q) && !decide (t % p = 0))
  ((pMults ++ smalls).filter (fun t => decide (t < q))).take 64

theorem fastTimesList_lt {c ell p t : ℕ} (ht : t ∈ fastTimesList c ell p) :
    t < (c * ell) * p := by
  have h1 := List.mem_of_mem_take ht
  have h2 := (List.mem_filter.mp h1).2
  exact decide_eq_true_eq.mp h2

/-! ### Intermediate-pruned lifting chain with `a 0 = 0` prefix support -/

/-- Precompute the `c`-entry `UInt64` good-time mask row for a single coordinate `vi`. -/
def buildCoordMasks (n c q_old q_new : ℕ) (ts : List ℕ) (vi : ℕ) : Array UInt64 :=
  Array.ofFn fun a : Fin c => goodMaskFor n q_new (vi + a.val * q_old) ts

theorem buildCoordMasks_getD {n c q_old q_new a : ℕ} (ha : a < c) (ts : List ℕ) (vi : ℕ) :
    (buildCoordMasks n c q_old q_new ts vi)[a]?.getD 0 =
      goodMaskFor n q_new (vi + a * q_old) ts := by
  unfold buildCoordMasks
  have hlen : (Array.ofFn fun a : Fin c => goodMaskFor n q_new (vi + a.val * q_old) ts).size = c :=
    Array.size_ofFn
  rw [Array.getElem?_eq_getElem (by omega)]
  simp

/-- Recursive `c`-fiber traversal with single-instruction `UInt64` witness filtering and
optional `a 0 = 0` fixing on the first coordinate. -/
def fastLiftFiber (n ell p c : ℕ) (cont : List ℕ → Bool) :
    Bool → List (ℕ × Array UInt64) → List ℕ → UInt64 → Bool
  | _, [], accRev, alive =>
    if alive != 0 then
      true
    else
      let u := accRev.reverse
      if isImproperFast n (c * ell) p u then
        cont u
      else
        true
  | fixCur, (vi, row) :: rest, accRev, alive =>
    let q_old := ell * p
    if fixCur then
      fastLiftFiber n ell p c cont false rest (vi :: accRev) (alive &&& row[0]?.getD 0)
    else
      allRange c fun a =>
        fastLiftFiber n ell p c cont false rest ((vi + a * q_old) :: accRev)
          (alive &&& row[a]?.getD 0)

/-- Lift a single level-`ell` tuple `v` along `steps : List (ℕ × Bool)` (each `(c, fix0)`
lifts by `c`, fixing `a 0 = 0` when `fix0 = true`), pruning at every intermediate level. -/
def fastLiftChain (n p : ℕ) : ℕ → List (ℕ × Bool) → List ℕ → Bool
  | _, [], _ => false
  | ell, (c, fix0) :: rest, v =>
    let q_old := ell * p
    let q_new := (c * ell) * p
    let ts := fastTimesList c ell p
    let initAlive := allBitsMask ts
    let rows := v.map fun vi => (vi, buildCoordMasks n c q_old q_new ts vi)
    fastLiftFiber n ell p c (fastLiftChain n p (c * ell) rest) fix0 rows [] initAlive

/-- Product of all step factors in a lift chain. -/
def stepsProd : List (ℕ × Bool) → ℕ
  | [] => 1
  | (c, _) :: rest => c * stepsProd rest

/-- Valid `fix0` prefix predicate: every step with `fix0 = true` at running level `ell`
satisfies `c * ell ∣ ell_fix`. -/
def validFixSteps (ell_fix : ℕ) : ℕ → List (ℕ × Bool) → Prop
  | _, [] => True
  | ell, (c, fix0) :: rest =>
    0 < c ∧ (fix0 = true → c * ell ∣ ell_fix) ∧ validFixSteps ell_fix (c * ell) rest

/-- Base-`q` lifting identity: `x % q + (x / q % c) * q = x % (c * q)`. -/
theorem fiber_coord_eq (x q c : ℕ) (hq : 0 < q) (hc : 0 < c) :
    x % q + (x / q % c) * q = x % (c * q) := by
  set r := x % q + (x / q % c) * q
  have hlt : r < c * q := by
    have h1 : x % q < q := Nat.mod_lt x hq
    have h2 : x / q % c + 1 ≤ c := Nat.mod_lt (x / q) hc
    calc r < q + (x / q % c) * q := Nat.add_lt_add_right h1 _
      _ = (x / q % c + 1) * q := by ring
      _ ≤ c * q := Nat.mul_le_mul_right q h2
  have hdecomp : x = (c * q) * (x / q / c) + r := by
    have h1 : x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
    have h2 : x / q = c * (x / q / c) + x / q % c := (Nat.div_add_mod (x / q) c).symm
    calc x = q * (c * (x / q / c) + x / q % c) + x % q := by rw [← h2]; exact h1
      _ = (c * q) * (x / q / c) + (x % q + (x / q % c) * q) := by ring
  calc r = r % (c * q) := (Nat.mod_eq_of_lt hlt).symm
    _ = (r + (c * q) * (x / q / c)) % (c * q) :=
        (Nat.add_mul_mod_self_left r (c * q) (x / q / c)).symm
    _ = x % (c * q) := by rw [Nat.add_comm r, ← hdecomp]

/-- Arithmetic lemma: if `u 0 % (ell_fix * p) = 1` and `c * ell ∣ ell_fix`, then the
`c`-fiber digit `u 0 / (ell * p) % c` is forced to be `0`. -/
theorem fiber_digit_zero_of_mod_eq_one {ell p c ell_fix x : ℕ}
    (hell : 0 < ell) (hp1 : 1 < p) (hc : 0 < c)
    (hdvd : c * ell ∣ ell_fix) (hx : x % (ell_fix * p) = 1) :
    x / (ell * p) % c = 0 := by
  have hq : 0 < ell * p := Nat.mul_pos hell (by omega)
  have hq1 : 1 < ell * p := by
    calc 1 < p := hp1
      _ = 1 * p := (one_mul p).symm
      _ ≤ ell * p := Nat.mul_le_mul_right p hell
  have hdvd_q : (c * ell) * p ∣ ell_fix * p := Nat.mul_dvd_mul_right hdvd p
  have hmod_new : x % ((c * ell) * p) = 1 := by
    rw [← Nat.mod_mod_of_dvd x hdvd_q, hx, Nat.mod_eq_of_lt]
    calc 1 < ell * p := hq1
      _ = 1 * (ell * p) := (one_mul _).symm
      _ ≤ c * (ell * p) := Nat.mul_le_mul_right _ hc
      _ = (c * ell) * p := by ring
  have hcoord := fiber_coord_eq x (ell * p) c hq hc
  have hassoc : c * (ell * p) = (c * ell) * p := by ring
  rw [hassoc, hmod_new] at hcoord
  by_contra hne
  have hge1 : 1 ≤ x / (ell * p) % c := by omega
  have hge_q : ell * p ≤ x / (ell * p) % c * (ell * p) := by
    calc ell * p = 1 * (ell * p) := (one_mul _).symm
      _ ≤ x / (ell * p) % c * (ell * p) := Nat.mul_le_mul_right _ hge1
  omega

theorem stepsProd_pos_of_valid {ell_fix ell : ℕ} {steps : List (ℕ × Bool)}
    (h : validFixSteps ell_fix ell steps) : 0 < stepsProd steps := by
  induction steps generalizing ell with
  | nil => exact Nat.one_pos
  | cons st rest ih =>
    rcases st with ⟨c, _⟩
    rcases h with ⟨hc, _, hrest⟩
    exact Nat.mul_pos hc (ih hrest)

/-- Soundness of `fastLiftFiber` with respect to a target improper tuple `u`. -/
theorem fastLiftFiber_sound {n ell p c : ℕ} {cont : List ℕ → Bool}
    {ts : List ℕ} {v_rem : List ℕ} {accRev : List ℕ} {alive : UInt64}
    {fixCur : Bool} {u : Fin n → ℕ}
    (hell : 0 < ell) (hp : 0 < p) (hc : 0 < c)
    (hts : ∀ t ∈ ts, t < (c * ell) * p)
    (hlen : accRev.length + v_rem.length = n)
    (hacc : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % ((c * ell) * p))
    (hrem : ∀ (j : ℕ) (hj : j < v_rem.length),
      v_rem[j] = u ⟨accRev.length + j, by omega⟩ % (ell * p))
    (hfix : fixCur = true → (hj : 0 < v_rem.length) →
      u ⟨accRev.length, by omega⟩ / (ell * p) % c = 0)
    (halive : ∀ j < 64, alive.toNat.testBit j = true →
      ∃ hjt : j < ts.length,
        ∀ (i : ℕ) (_hi : i < accRev.length),
          coverGapHoldsNat n ts[j] ((c * ell) * p) (u ⟨i, by omega⟩ % ((c * ell) * p)) = true)
    (hu_step : isImproper (c * ell) p (fun i => u i % ((c * ell) * p)))
    (hcont : ∀ w : List ℕ, w.length = n →
      (∀ i : Fin n, coverVecOfList (n := n) w i = u i % ((c * ell) * p)) →
      cont w = true → False)
    (ht : fastLiftFiber n ell p c cont fixCur
      (v_rem.map fun vi => (vi, buildCoordMasks n c (ell * p) ((c * ell) * p) ts vi))
      accRev alive = true) : False := by
  induction v_rem generalizing accRev alive fixCur with
  | nil =>
    simp only [List.map_nil, fastLiftFiber] at ht
    have hacc_len : accRev.length = n := by simpa using hlen
    have hrev_len : accRev.reverse.length = n := by simpa using hacc_len
    have hvec : ∀ i : Fin n, coverVecOfList (n := n) accRev.reverse i = u i % ((c * ell) * p) := by
      intro i
      rw [coverVecOfList_get hrev_len i]
      exact hacc i.val (by omega)
    by_cases hal : alive != 0
    · -- Contradiction: `alive != 0` gives a time witness at `(c * ell) * p`!
      have hal_ne : alive ≠ 0 := by simpa using hal
      obtain ⟨j, hj64, hbit⟩ := exists_testBit_of_uint64_ne_zero hal_ne
      obtain ⟨hjt, hgap⟩ := halive j hj64 hbit
      have hq_new : 0 < (c * ell) * p := Nat.mul_pos (Nat.mul_pos hc hell) hp
      have hwit : hasTimeWitness (c * ell) p (fun i => u i % ((c * ell) * p)) := by
        refine ⟨ts[j], hts ts[j] (List.getElem_mem hjt), fun i => ?_⟩
        exact (coverGapHoldsNat_iff hq_new).mp (hgap i.val (by omega))
      exact (isImproper_iff.mp hu_step).2.2 hwit
    · simp only [hal, Bool.false_eq_true, ↓reduceIte] at ht
      have hq_new : 0 < (c * ell) * p := Nat.mul_pos (Nat.mul_pos hc hell) hp
      have hu_vec : isImproper (c * ell) p (coverVecOfList (n := n) accRev.reverse) := by
        have heq : coverVecOfList (n := n) accRev.reverse = fun i => u i % ((c * ell) * p) :=
          funext hvec
        rwa [heq]
      have himp : isImproperFast n (c * ell) p accRev.reverse = true :=
        isImproperFast_of_isImproper hrev_len hq_new hu_vec
      simp only [himp, ↓reduceIte] at ht
      exact hcont accRev.reverse hrev_len hvec ht
  | cons vi v_rest ih =>
    simp only [List.map_cons, fastLiftFiber] at ht
    have hq_old : 0 < ell * p := Nat.mul_pos hell hp
    set k := accRev.length
    have hk_lt : k < n := by simp [k] at hlen ⊢; omega
    have hvi_eq : vi = u ⟨k, hk_lt⟩ % (ell * p) := by
      simpa [k] using hrem 0 (Nat.zero_lt_succ _)
    set a_true := u ⟨k, hk_lt⟩ / (ell * p) % c
    have ha_lt : a_true < c := Nat.mod_lt _ hc
    have hcoord : vi + a_true * (ell * p) = u ⟨k, hk_lt⟩ % ((c * ell) * p) := by
      rw [hvi_eq]
      have h1 := fiber_coord_eq (u ⟨k, hk_lt⟩) (ell * p) c hq_old hc
      have hassoc : c * (ell * p) = (c * ell) * p := by ring
      rw [hassoc] at h1
      exact h1
    have hstep_true :
        fastLiftFiber n ell p c cont false
          (v_rest.map fun x => (x, buildCoordMasks n c (ell * p) ((c * ell) * p) ts x))
          ((vi + a_true * (ell * p)) :: accRev)
          (alive &&& (buildCoordMasks n c (ell * p) ((c * ell) * p) ts vi)[a_true]?.getD 0) = true := by
      cases fixCur with
      | true =>
        simp only [↓reduceIte] at ht
        have ha0 : a_true = 0 := hfix rfl (Nat.zero_lt_succ _)
        simpa [ha0] using ht
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ht
        exact (allRange_eq_true.mp ht) a_true ha_lt
    refine ih (accRev := (vi + a_true * (ell * p)) :: accRev)
      (alive := alive &&& (buildCoordMasks n c (ell * p) ((c * ell) * p) ts vi)[a_true]?.getD 0)
      (fixCur := false) ?_ ?_ ?_ ?_ ?_ hstep_true
    · simp at hlen ⊢; omega
    · intro i hi
      simp only [List.length_cons] at hi
      simp only [List.reverse_cons]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [List.getElem_append_left (by simpa using hlt)]
        exact hacc i hlt
      · rw [List.getElem_append_right (by simp)]
        simp [k, hcoord]
    · intro j hj
      have := hrem (j + 1) (Nat.succ_lt_succ hj)
      simpa [k, Nat.add_assoc, Nat.add_comm 1 j] using this
    · intro hfalse; cases hfalse
    · intro j hj64 hbit
      rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true] at hbit
      obtain ⟨hbit_prev, hbit_row⟩ := hbit
      obtain ⟨hjt, hgap_prev⟩ := halive j hj64 hbit_prev
      refine ⟨hjt, fun i hi => ?_⟩
      simp only [List.length_cons] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hgap_prev i hlt
      · rw [buildCoordMasks_getD ha_lt, testBit_goodMaskFor _ _ _ _ j hj64,
            dite_eq_left hjt, hcoord] at hbit_row
        exact hbit_row

/-- Soundness of `fastLiftChain`: if `fastLiftChain` returns `true` on `u % (ell * p)`,
then `u` cannot be `(n, ell * stepsProd steps, p)`-improper. -/
theorem fastLiftChain_sound {n p ell ell_fix : ℕ} {steps : List (ℕ × Bool)}
    {v : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hell : 0 < ell) (hp1 : 1 < p)
    (hvalid : validFixSteps ell_fix ell steps)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hv_len : v.length = n)
    (hv_mod : ∀ i : Fin n, coverVecOfList (n := n) v i = u i % (ell * p))
    (hu : isImproper (ell * stepsProd steps) p u)
    (ht : fastLiftChain n p ell steps v = true) : False := by
  induction steps generalizing ell v with
  | nil =>
    simp [fastLiftChain] at ht
  | cons step rest ih =>
    rcases step with ⟨c, fix0⟩
    rcases hvalid with ⟨hc, hfix_dvd, hrest_valid⟩
    simp only [stepsProd] at hu
    have hu_assoc : isImproper (stepsProd rest * (c * ell)) p u := by
      have heq : stepsProd rest * (c * ell) = ell * (c * stepsProd rest) := by ring
      rwa [heq]
    have hrest_pos : 0 < stepsProd rest := stepsProd_pos_of_valid hrest_valid
    have hu_step : isImproper (c * ell) p (fun i => u i % ((c * ell) * p)) :=
      isImproper_of_mod (Nat.mul_pos hc hell) (by omega) hrest_pos hu_assoc
    simp only [fastLiftChain] at ht
    refine fastLiftFiber_sound hell (by omega) hc
      (fun t htm => fastTimesList_lt htm)
      (by simp [hv_len])
      (fun i hi => by simp at hi)
      (fun j hj => by
        have hget := hv_mod ⟨j, by omega⟩
        rw [coverVecOfList_get hv_len] at hget
        simpa using hget)
      (fun hfix _ => by
        exact fiber_digit_zero_of_mod_eq_one hell hp1 hc (hfix_dvd hfix) hu0)
      (fun j hj64 hbit => by
        rw [testBit_allBitsMask _ j hj64, decide_eq_true_eq] at hbit
        exact ⟨hbit, fun i hi => by simp at hi⟩)
      hu_step
      (fun w hw_len hw_mod hcont => by
        have hu_next : isImproper ((c * ell) * stepsProd rest) p u := by
          have heq : (c * ell) * stepsProd rest = ell * (c * stepsProd rest) := by ring
          rwa [heq]
        exact ih (Nat.mul_pos hc hell) hrest_valid hw_len hw_mod hu_next hcont)
      ht

/-! ### Level-1 bitmask set-cover search with MRV & progressive forbidding -/

/-- `true` iff grid time `t / p` fails the lonely-runner gap for speed `v`. -/
def isBadTime (n p t v : ℕ) : Bool :=
  decide ((n + 1) * coverDistToIntNat (t * v) p < p)

theorem isBadTime_eq_false_iff {n p t v : ℕ} (hp : 0 < p) :
    isBadTime n p t v = false ↔
      (1 : ℝ) / (n + 1) ≤ distToInt ((t : ℝ) * v / (1 * p : ℕ)) := by
  have h1p : (1 * p : ℕ) = p := one_mul p
  rw [h1p, ← coverGapHoldsNat_iff hp]
  unfold isBadTime coverGapHoldsNat
  by_cases h : p ≤ (n + 1) * coverDistToIntNat (t * v) p
  · have hnot : ¬ (n + 1) * coverDistToIntNat (t * v) p < p := by omega
    simp [h, hnot]
  · have hlt : (n + 1) * coverDistToIntNat (t * v) p < p := by omega
    simp [h, hlt]

/-- Bitmask over `t ∈ {0, …, half - 1}` where bit `t` is `1` iff speed `v` covers time `t + 1`. -/
def badTimeMask (n p v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let rest := badTimeMask n p v k
    if isBadTime n p (k + 1) v then rest ||| (1 <<< k) else rest

theorem testBit_badTimeMask (n p v half t : ℕ) :
    (badTimeMask n p v half).testBit t = (decide (t < half) && isBadTime n p (t + 1) v) := by
  induction half with
  | zero => simp [badTimeMask]
  | succ k ih =>
    unfold badTimeMask
    by_cases hbad : isBadTime n p (k + 1) v = true
    · simp only [hbad, ↓reduceIte, Nat.testBit_or, ih, testBit_one_shiftLeft]
      by_cases ht : t < k
      · have hne : k ≠ t := by omega
        have hlt : t < k + 1 := by omega
        simp [ht, hne, hlt]
      · by_cases heq : t = k
        · subst heq
          simp [hbad]
        · have hnot1 : ¬ t < k := ht
          have hnot2 : ¬ t < k + 1 := by omega
          have hne : k ≠ t := by omega
          simp [hnot1, hnot2, hne]
    · have hfalse : isBadTime n p (k + 1) v = false := Bool.eq_false_iff.mpr hbad
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases heq : t = k
      · subst heq
        simp [hfalse]
      · have hiff : (t < k) ↔ (t < k + 1) := by omega
        simp [hiff]

/-- Precomputed table of `badTimeMask n p v half` for `v = 0 .. half`. -/
def maskTable (n p half : ℕ) : Array ℕ :=
  Array.ofFn fun i : Fin (half + 1) => badTimeMask n p i.val half

theorem maskTable_getD {n p half v : ℕ} (hv : v ≤ half) :
    (maskTable n p half)[v]?.getD 0 = badTimeMask n p v half := by
  unfold maskTable
  have hsz : (Array.ofFn fun i : Fin (half + 1) => badTimeMask n p i.val half).size = half + 1 :=
    Array.size_ofFn
  rw [Array.getElem?_eq_getElem (by omega)]
  simp

/-- List of speeds `v ∈ {1, …, half}` covering grid time `t + 1`. -/
def coverersList (n p half t : ℕ) : List ℕ :=
  (List.range' 1 half).filter fun v => isBadTime n p (t + 1) v

/-- Precomputed table of `coverersList n p half t` for `t = 0 .. half - 1`. -/
def coverersTable (n p half : ℕ) : Array (List ℕ) :=
  Array.ofFn fun i : Fin half => coverersList n p half i.val

theorem mem_coverersTable {n p half t v : ℕ}
    (ht : t < half) (hv1 : 1 ≤ v) (hv2 : v ≤ half)
    (hbad : isBadTime n p (t + 1) v = true) :
    v ∈ (coverersTable n p half)[t]?.getD [] := by
  unfold coverersTable
  have hsz : (Array.ofFn fun i : Fin half => coverersList n p half i.val).size = half :=
    Array.size_ofFn
  rw [Array.getElem?_eq_getElem (by omega)]
  simp only [Array.getElem_ofFn, Option.getD_some, coverersList, List.mem_filter, List.mem_range']
  refine ⟨⟨v - 1, by omega, by omega⟩, hbad⟩

/-- Allocation-free count of non-forbidden speeds in `cs`. -/
def countAllowed (forb : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => (if forb.testBit v then 0 else 1) + countAllowed forb vs

/-- Fast scan for the first uncovered bit `< k` (used at `rem = 1`). -/
def firstUncovered (covered : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    if covered.testBit k then firstUncovered covered k else some k

theorem firstUncovered_some {covered k t : ℕ}
    (h : firstUncovered covered k = some t) :
    t < k ∧ covered.testBit t = false := by
  induction k with
  | zero => simp [firstUncovered] at h
  | succ k' ih =>
    unfold firstUncovered at h
    cases hb : covered.testBit k'
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.lt_succ_self _, hb⟩
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨hlt, hf⟩ := ih h
      exact ⟨Nat.lt_succ_of_lt hlt, hf⟩

theorem firstUncovered_none {covered k : ℕ}
    (h : firstUncovered covered k = none) :
    ∀ t < k, covered.testBit t = true := by
  induction k with
  | zero => intro t ht; omega
  | succ k' ih =>
    unfold firstUncovered at h
    cases hb : covered.testBit k'
    · simp [hb] at h
    · simp only [hb, ↓reduceIte] at h
      intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact ih h t hlt
      · exact hb

/-- Scan `0 .. k - 1` for an uncovered bit `t` with minimum `countAllowed forb covTable[t]`,
short-circuiting immediately if a bit with `0` allowed coverers is found. -/
def pickMRVAux (covTable : Array (List ℕ)) (covered forb : ℕ) :
    ℕ → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, best => best
  | k + 1, best =>
    if covered.testBit k then
      pickMRVAux covTable covered forb k best
    else
      let cnt := countAllowed forb ((covTable[k]?).getD [])
      if cnt == 0 then
        some (k, 0)
      else
        match best with
        | none => pickMRVAux covTable covered forb k (some (k, cnt))
        | some (bt, bcnt) =>
          if cnt < bcnt then
            pickMRVAux covTable covered forb k (some (k, cnt))
          else
            pickMRVAux covTable covered forb k (some (bt, bcnt))

def pickMRV (covTable : Array (List ℕ)) (covered forb half : ℕ) : Option ℕ :=
  (pickMRVAux covTable covered forb half none).map Prod.fst

theorem pickMRVAux_some {covTable : Array (List ℕ)} {covered forb k half t cnt : ℕ}
    {best : Option (ℕ × ℕ)} (hk : k ≤ half)
    (hbest : ∀ bt bcnt, best = some (bt, bcnt) → bt < half ∧ covered.testBit bt = false)
    (h : pickMRVAux covTable covered forb k best = some (t, cnt)) :
    t < half ∧ covered.testBit t = false := by
  induction k generalizing best with
  | zero =>
    simp only [pickMRVAux] at h
    exact hbest t cnt h
  | succ k' ih =>
    unfold pickMRVAux at h
    cases hb : covered.testBit k'
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h0 : countAllowed forb ((covTable[k']?).getD []) == 0
      · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨by omega, hb⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        cases best with
        | none =>
          refine ih (by omega) ?_ h
          intro bt bcnt heq
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, _⟩ := heq
          exact ⟨by omega, hb⟩
        | some p =>
          rcases p with ⟨bt, bcnt⟩
          by_cases hlt : countAllowed forb ((covTable[k']?).getD []) < bcnt
          · simp only [hlt, ↓reduceIte] at h
            refine ih (by omega) ?_ h
            intro bt' bcnt' heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            obtain ⟨rfl, _⟩ := heq
            exact ⟨by omega, hb⟩
          · simp only [hlt, ↓reduceIte] at h
            exact ih (by omega) hbest h
    · simp only [hb, ↓reduceIte] at h
      exact ih (by omega) hbest h

theorem pickMRVAux_none {covTable : Array (List ℕ)} {covered forb k : ℕ}
    {best : Option (ℕ × ℕ)}
    (h : pickMRVAux covTable covered forb k best = none) :
    best = none ∧ ∀ t < k, covered.testBit t = true := by
  induction k generalizing best with
  | zero =>
    simp only [pickMRVAux] at h
    exact ⟨h, fun t ht => by omega⟩
  | succ k' ih =>
    unfold pickMRVAux at h
    cases hb : covered.testBit k'
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h0 : countAllowed forb ((covTable[k']?).getD []) == 0
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        cases best with
        | none =>
          have ⟨hnone, _⟩ := ih h
          cases hnone
        | some p =>
          rcases p with ⟨bt, bcnt⟩
          by_cases hlt : countAllowed forb ((covTable[k']?).getD []) < bcnt
          · simp only [hlt, ↓reduceIte] at h
            have ⟨hnone, _⟩ := ih h
            cases hnone
          · simp only [hlt, ↓reduceIte] at h
            have ⟨hnone, _⟩ := ih h
            cases hnone
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨hnone, hall⟩ := ih h
      refine ⟨hnone, fun t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact hall t hlt
      · exact hb

theorem pickMRV_some {covTable : Array (List ℕ)} {covered forb half t : ℕ}
    (h : pickMRV covTable covered forb half = some t) :
    t < half ∧ covered.testBit t = false := by
  unfold pickMRV at h
  cases haux : pickMRVAux covTable covered forb half none with
  | none => simp [haux] at h
  | some p =>
    rcases p with ⟨t', cnt⟩
    simp only [haux, Option.map_some, Option.some.injEq] at h
    subst h
    exact pickMRVAux_some (le_refl half) (fun _ _ heq => by cases heq) haux

theorem pickMRV_none {covTable : Array (List ℕ)} {covered forb half : ℕ}
    (h : pickMRV covTable covered forb half = none) :
    ∀ t < half, covered.testBit t = true := by
  unfold pickMRV at h
  cases haux : pickMRVAux covTable covered forb half none with
  | none => exact (pickMRVAux_none haux).2
  | some p => simp [haux] at h

/-- Progressive-forbidding candidate loop: tries each non-forbidden `v ∈ cands` and forbids
`v` for all subsequent sibling branches. -/
def allCandidates (cands : List ℕ) (forb : ℕ) (body : ℕ → ℕ → Bool) : Bool :=
  match cands with
  | [] => true
  | v :: vs =>
    if forb.testBit v then
      allCandidates vs forb body
    else
      body v forb && allCandidates vs (forb ||| (1 <<< v)) body

/-- Key soundness lemma for progressive forbidding: if at least one unmatched coordinate of `u`
lies in `cands` and none are forbidden by `forb`, then `allCandidates` visits some matched
coordinate `i0` with a tighter `forb'` that still forbids none of the unmatched coordinates. -/
theorem allCandidates_sound {n p k : ℕ} {u : Fin n → ℕ}
    {cands : List ℕ} {forb : ℕ} {body : ℕ → ℕ → Bool}
    (hforb : ∀ i : Fin n, k ≤ i.val → forb.testBit (u i % p) = false)
    (hex : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ cands)
    (ht : allCandidates cands forb body = true) :
    ∃ (v : ℕ) (i0 : Fin n) (forb' : ℕ),
      k ≤ i0.val ∧ u i0 % p = v ∧
      (∀ j : Fin n, k ≤ j.val → forb'.testBit (u j % p) = false) ∧
      body v forb' = true := by
  induction cands generalizing forb with
  | nil =>
    obtain ⟨_, _, hmem⟩ := hex
    simp at hmem
  | cons v vs ih =>
    by_cases hhit : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p = v
    · obtain ⟨i0, hi0_ge, hi0_eq⟩ := hhit
      have hnotforb : forb.testBit v = false := by
        rw [← hi0_eq]; exact hforb i0 hi0_ge
      simp only [allCandidates, hnotforb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
      exact ⟨v, i0, forb, hi0_ge, hi0_eq, hforb, ht.1⟩
    · have hne_all : ∀ j : Fin n, k ≤ j.val → u j % p ≠ v := by
        intro j hj heq
        exact hhit ⟨j, hj, heq⟩
      have hex' : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ vs := by
        obtain ⟨i, hi_ge, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hrest
        · exact absurd heq (hne_all i hi_ge)
        · exact ⟨i, hi_ge, hrest⟩
      simp only [allCandidates] at ht
      cases hf : forb.testBit v
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
        refine ih ?_ hex' ht.2
        intro j hj
        rw [Nat.testBit_or, testBit_one_shiftLeft, hforb j hj]
        have hne : v ≠ u j % p := (hne_all j hj).symm
        simp [hne]
      · simp only [hf, ↓reduceIte] at ht
        exact ih hforb hex' ht

/-- Level-1 bitmask set-cover search calling `leaf` on every surviving canonical `n`-tuple
(with `v 0 = 1` and `1 ≤ v i ≤ half`). -/
def coverSearchAux (half fullMask : ℕ) (masks : Array ℕ) (covTable : Array (List ℕ))
    (leaf : List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, covered, _, accRev =>
    if covered == fullMask then
      leaf accRev.reverse
    else
      true
  | 1, covered, forb, accRev =>
    match firstUncovered covered half with
    | none =>
      allCandidates (List.range' 1 half) forb fun v _ =>
        leaf (v :: accRev).reverse
    | some t =>
      allCandidates ((covTable[t]?).getD []) forb fun v _ =>
        let cov' := covered ||| ((masks[v]?).getD 0)
        if cov' == fullMask then
          leaf (v :: accRev).reverse
        else
          true
  | rem' + 2, covered, forb, accRev =>
    match pickMRV covTable covered forb half with
    | none =>
      allCandidates (List.range' 1 half) forb fun v f' =>
        coverSearchAux half fullMask masks covTable leaf (rem' + 1) covered f' (v :: accRev)
    | some t =>
      allCandidates ((covTable[t]?).getD []) forb fun v f' =>
        coverSearchAux half fullMask masks covTable leaf (rem' + 1)
          (covered ||| ((masks[v]?).getD 0)) f' (v :: accRev)

/-- Full fast prime-gate checker: searches canonical level-1 covers via MRV bitmasks and
lifts every survivor through `steps` with `UInt64` fast-witness filtering and intermediate
pruning. -/
def coverChainSearch (n p : ℕ) (steps : List (ℕ × Bool)) : Bool :=
  if n == 0 then
    false
  else
    let half := (p - 1) / 2
    let fullMask := (1 <<< half) - 1
    let masks := maskTable n p half
    let covTable := coverersTable n p half
    let leaf := fastLiftChain n p 1 steps
    coverSearchAux half fullMask masks covTable leaf (n - 1) (masks[1]?.getD 0) 0 [1]

/-! ### Soundness of `coverSearchAux` and `coverChainSearch` -/

/-- Helper: if bit `t < half` is not set in `covered` (which covers all prefix speeds `< k`),
then some remaining coordinate `i ≥ k` of a level-1 improper tuple `u % p` must cover time `t + 1`. -/
theorem exists_unmatched_coverer {n ell p half k t : ℕ} {u : Fin n → ℕ} {covered : ℕ}
    (hell : 0 < ell) (hp : 0 < p) (ht_lt : t < half) (hhalf : half < p)
    (hu : isImproper ell p u)
    (hcov_pref : ∀ (i : ℕ) (_hi : i < k) (_hin : i < n),
      isBadTime n p (t + 1) (u ⟨i, _hin⟩ % p) = true → covered.testBit t = true)
    (huncov : covered.testBit t = false) :
    ∃ i : Fin n, k ≤ i.val ∧ isBadTime n p (t + 1) (u i % p) = true := by
  have hu1 : isImproper 1 p (fun i => u i % (1 * p)) := by
    have hmul : isImproper (ell * 1) p u := by simpa [mul_one] using hu
    exact isImproper_of_mod Nat.one_pos hp hell hmul
  by_contra hnone
  have hgood : ∀ i : Fin n, isBadTime n p (t + 1) (u i % p) = false := by
    intro i
    cases hb : isBadTime n p (t + 1) (u i % p)
    · rfl
    · by_cases hik : i.val < k
      · have htrue := hcov_pref i.val hik i.isLt hb
        rw [huncov] at htrue
        cases htrue
      · exact absurd ⟨i, by omega, hb⟩ hnone
  have hwit : hasTimeWitness 1 p (fun i => u i % (1 * p)) := by
    refine ⟨t + 1, by rw [one_mul]; omega, fun i => ?_⟩
    have hi := (isBadTime_eq_false_iff hp).mp (hgood i)
    simpa [one_mul] using hi
  exact (isImproper_iff.mp hu1).2.2 hwit

/-- Helper: swapping indices `⟨k, hk⟩` and `i0` (both `≥ 1`) preserves `u ⟨0, _⟩`, the prefix
`< k`, the `inRange` property, and `isImproper ell p`. -/
theorem swap_step_state {n k : ℕ} (u : Fin n → ℕ) {i0 : Fin n}
    (hn : 0 < n) (hk0 : 0 < k) (hk : k < n) (hi0 : k ≤ i0.val) :
    let σ := Equiv.swap (⟨k, hk⟩ : Fin n) i0
    let u' := u ∘ σ
    u' ⟨0, hn⟩ = u ⟨0, hn⟩ ∧
    (∀ (i : ℕ) (hi : i < k), u' ⟨i, by omega⟩ = u ⟨i, by omega⟩) ∧
    u' ⟨k, hk⟩ = u i0 ∧
    (∀ j : Fin n, k + 1 ≤ j.val → k ≤ (σ j).val) := by
  intro σ u'
  have h0_ne_k : (⟨0, hn⟩ : Fin n) ≠ ⟨k, hk⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have h0_ne_i0 : (⟨0, hn⟩ : Fin n) ≠ i0 := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · show u (σ ⟨0, hn⟩) = u ⟨0, hn⟩
    rw [Equiv.swap_apply_of_ne_of_ne h0_ne_k h0_ne_i0]
  · intro i hi
    have hi_ne_k : (⟨i, by omega⟩ : Fin n) ≠ ⟨k, hk⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hi_ne_i0 : (⟨i, by omega⟩ : Fin n) ≠ i0 := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    show u (σ ⟨i, by omega⟩) = u ⟨i, by omega⟩
    rw [Equiv.swap_apply_of_ne_of_ne hi_ne_k hi_ne_i0]
  · show u (σ ⟨k, hk⟩) = u i0
    rw [Equiv.swap_apply_left]
  · intro j hj
    by_cases hji0 : j = i0
    · subst hji0
      rw [Equiv.swap_apply_right]
    · have hjk : j ≠ ⟨k, hk⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hjk hji0]
      omega

/-- Core soundness theorem for `coverSearchAux`. -/
theorem coverSearchAux_sound {n ell p half : ℕ}
    {leaf : List ℕ → Bool} {rem covered forb : ℕ} {accRev : List ℕ} {u : Fin n → ℕ}
    (hn : 0 < n) (hell : 0 < ell) (hp : 0 < p) (hhalf : half < p)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n)
    (hu : isImproper ell p u)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t : ℕ, covered.testBit t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → forb.testBit (u i % p) = false)
    (hleaf : ∀ (w : List ℕ) (u' : Fin n → ℕ),
      isImproper ell p u' → u' ⟨0, hn⟩ = u ⟨0, hn⟩ →
      w.length = n → (∀ i : Fin n, coverVecOfList (n := n) w i = u' i % p) →
      leaf w = true → False)
    (ht : coverSearchAux half ((1 <<< half) - 1) (maskTable n p half)
      (coverersTable n p half) leaf rem covered forb accRev = true) : False := by
  have hcov_all_eq : ∀ cov : ℕ,
      (∀ t < half, cov.testBit t = true) →
      (∀ t, half ≤ t → cov.testBit t = false) →
      cov = (1 <<< half) - 1 := by
    intro cov hall hhi
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_two_pow_sub_one]
    by_cases ht_lt : t < half
    · simp [ht_lt, hall t ht_lt]
    · simp [ht_lt, hhi t (by omega)]
  induction rem generalizing covered forb accRev u with
  | zero =>
    simp only [coverSearchAux] at ht
    have hacc_len : accRev.length = n := by omega
    have hrev_len : accRev.reverse.length = n := by simpa using hacc_len
    have hall : ∀ t < half, covered.testBit t = true := by
      intro t ht_lt
      cases hb : covered.testBit t
      · exfalso
        have hex := exists_unmatched_coverer hell hp ht_lt hhalf hu
          (fun i hi _ hbad => (hcov_exact t).mpr ⟨ht_lt, i, hi, hbad⟩) hb
        obtain ⟨i, hi_ge, _⟩ := hex
        omega
      · rfl
    have hhi : ∀ t, half ≤ t → covered.testBit t = false := by
      intro t hge
      cases hb : covered.testBit t
      · rfl
      · have := ((hcov_exact t).mp hb).1
        omega
    have hcov_full : covered = (1 <<< half) - 1 := hcov_all_eq covered hall hhi
    simp only [hcov_full, beq_self_eq_true, ↓reduceIte] at ht
    refine hleaf accRev.reverse u hu rfl hrev_len (fun i => ?_) ht
    rw [coverVecOfList_get hrev_len i]
    exact hpref i.val (by omega)
  | succ rem' ih =>
    cases rem' with
    | zero =>
      -- `rem = 1` fast path
      simp only [coverSearchAux] at ht
      have hk_lt : accRev.length < n := by omega
      have hlast_len : (accRev.length + 1) = n := by omega
      cases hfu : firstUncovered covered half with
      | none =>
        simp only [hfu] at ht
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, _, hi0_ge, hi0_eq, _, hbody⟩ :=
          allCandidates_sound hforb hex_mem ht
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length),
            u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isImproper ell p u' := isImproper_comp_perm σ hu
        have hw_len : (v :: accRev).reverse.length = n := by simp; omega
        refine hleaf (v :: accRev).reverse u' hu' hu'_0 hw_len (fun i => ?_) hbody
        rw [coverVecOfList_get hw_len i]
        simp only [List.reverse_cons]
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.val < accRev.length + 1 by omega) with hlt | heq
        · rw [List.getElem_append_left (by simpa using hlt)]
          rw [hpref i.val hlt, ← hu'_pref i.val hlt]
        · rw [List.getElem_append_right (by simp; omega)]
          have hidx : i.val - accRev.reverse.length = 0 := by simp; omega
          simp only [hidx, List.getElem_singleton]
          have hi_eq : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
          rw [hi_eq, hu'_k, hi0_eq]
      | some t =>
        simp only [hfu] at ht
        obtain ⟨ht_lt, huncov⟩ := firstUncovered_some hfu
        have hex_cov := exists_unmatched_coverer hell hp ht_lt hhalf hu
          (fun i hi _ hbad => (hcov_exact t).mpr ⟨ht_lt, i, hi, hbad⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge,
            mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, _, hi0_ge, hi0_eq, _, hbody⟩ :=
          allCandidates_sound hforb hex_mem ht
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length),
            u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isImproper ell p u' := isImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        set cov' := covered ||| (maskTable n p half)[v]?.getD 0
        have hcov'_exact : ∀ t' : ℕ, cov'.testBit t' = true ↔
            t' < half ∧ ∃ i : Fin n, isBadTime n p (t' + 1) (u' i % p) = true := by
          intro t'
          simp only [cov', Nat.testBit_or, maskTable_getD hv_le, testBit_badTimeMask,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (hc | ⟨hlt', hbad'⟩)
            · obtain ⟨hlt', i, hi, hb⟩ := (hcov_exact t').mp hc
              refine ⟨hlt', ⟨i, by omega⟩, ?_⟩
              rw [hu'_pref i hi]; exact hb
            · refine ⟨hlt', ⟨accRev.length, hk_lt⟩, ?_⟩
              rw [hu'_k, hi0_eq]; exact hbad'
          · rintro ⟨hlt', i, hbad'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.val < accRev.length + 1 by omega) with hlt | heq
            · left
              refine (hcov_exact t').mpr ⟨hlt', i.val, hlt, ?_⟩
              have h1 := hu'_pref i.val hlt
              have hi_fin : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
              rw [hi_fin] at h1
              rwa [← h1]
            · right
              refine ⟨hlt', ?_⟩
              have hi_fin : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
              rw [hi_fin, hu'_k, hi0_eq] at hbad'
              exact hbad'
        have hall' : ∀ t' < half, cov'.testBit t' = true := by
          intro t' ht'_lt
          cases hb : cov'.testBit t'
          · exfalso
            have hex := exists_unmatched_coverer (k := n) hell hp ht'_lt hhalf hu'
              (fun i _ hi_n hbad => (hcov'_exact t').mpr ⟨ht'_lt, ⟨i, hi_n⟩, hbad⟩) hb
            obtain ⟨i, hi_ge, _⟩ := hex
            exact absurd (show i.val < n from i.isLt) (by omega)
          · rfl
        have hhi' : ∀ t', half ≤ t' → cov'.testBit t' = false := by
          intro t' hge
          cases hb : cov'.testBit t'
          · rfl
          · have := ((hcov'_exact t').mp hb).1
            omega
        have hcov'_full : cov' = (1 <<< half) - 1 := hcov_all_eq cov' hall' hhi'
        simp only [cov', hcov'_full, beq_self_eq_true, ↓reduceIte] at hbody
        have hw_len : (v :: accRev).reverse.length = n := by simp; omega
        refine hleaf (v :: accRev).reverse u' hu' hu'_0 hw_len (fun i => ?_) hbody
        rw [coverVecOfList_get hw_len i]
        simp only [List.reverse_cons]
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.val < accRev.length + 1 by omega) with hlt | heq
        · rw [List.getElem_append_left (by simpa using hlt)]
          rw [hpref i.val hlt, ← hu'_pref i.val hlt]
        · rw [List.getElem_append_right (by simp; omega)]
          have hidx : i.val - accRev.reverse.length = 0 := by simp; omega
          simp only [hidx, List.getElem_singleton]
          have hi_eq : i = ⟨accRev.length, hk_lt⟩ := Fin.ext heq
          rw [hi_eq, hu'_k, hi0_eq]
    | succ rem'' =>
      -- `rem = rem'' + 2` MRV step
      simp only [coverSearchAux] at ht
      have hk_lt : accRev.length < n := by omega
      cases hmrv : pickMRV (coverersTable n p half) covered forb half with
      | none =>
        simp only [hmrv] at ht
        have hall_cov : ∀ t < half, covered.testBit t = true := pickMRV_none hmrv
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
          refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
          have hr := hrange ⟨accRev.length, hk_lt⟩
          rw [List.mem_range']
          exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_eq, hforb', hbody⟩ :=
          allCandidates_sound hforb hex_mem ht
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length),
            u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isImproper ell p u' := isImproper_comp_perm σ hu
        refine ih (covered := covered) (forb := forb') (accRev := v :: accRev) (u := u')
          (by simp) (by simp; omega) hu'
          (fun i => hrange (σ i)) ?_ ?_ ?_
          (fun w u'' hu'' hu0'' hw_len hw_mod hlw =>
            hleaf w u'' hu'' (hu0''.trans hu'_0) hw_len hw_mod hlw)
          hbody
        · intro i hi
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · rw [List.getElem_append_left (by simpa using hlt)]
            rw [hpref i hlt, ← hu'_pref i hlt]
          · rw [List.getElem_append_right (by simp)]
            simp [hu'_k, hi0_eq]
        · intro t'
          constructor
          · intro hbit
            obtain ⟨hlt', i, hi, hbad⟩ := (hcov_exact t').mp hbit
            refine ⟨hlt', i, Nat.lt_succ_of_lt hi, ?_⟩
            rw [hu'_pref i hi]; exact hbad
          · rintro ⟨hlt', _⟩
            exact hall_cov t' hlt'
        · intro j hj
          simp only [List.length_cons] at hj
          exact hforb' (σ j) (hsw.2.2.2 j hj)
      | some t =>
        simp only [hmrv] at ht
        obtain ⟨ht_lt, huncov⟩ := pickMRV_some hmrv
        have hex_cov := exists_unmatched_coverer hell hp ht_lt hhalf hu
          (fun i hi _ hbad => (hcov_exact t).mpr ⟨ht_lt, i, hi, hbad⟩) huncov
        obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
        have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
            u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
          ⟨i_cov, hi_cov_ge,
            mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
        obtain ⟨v, i0, forb', hi0_ge, hi0_eq, hforb', hbody⟩ :=
          allCandidates_sound hforb hex_mem ht
        have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
        let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
        let u' := u ∘ σ
        have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
        have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length),
            u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
        have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
        have hu' : isImproper ell p u' := isImproper_comp_perm σ hu
        have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
        refine ih (covered := covered ||| (maskTable n p half)[v]?.getD 0)
          (forb := forb') (accRev := v :: accRev) (u := u')
          (by simp) (by simp; omega) hu'
          (fun i => hrange (σ i)) ?_ ?_ ?_
          (fun w u'' hu'' hu0'' hw_len hw_mod hlw =>
            hleaf w u'' hu'' (hu0''.trans hu'_0) hw_len hw_mod hlw)
          hbody
        · intro i hi
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · rw [List.getElem_append_left (by simpa using hlt)]
            rw [hpref i hlt, ← hu'_pref i hlt]
          · rw [List.getElem_append_right (by simp)]
            simp [hu'_k, hi0_eq]
        · intro t'
          simp only [Nat.testBit_or, maskTable_getD hv_le, testBit_badTimeMask,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (hc | ⟨hlt', hbad'⟩)
            · obtain ⟨hlt', i, hi, hb⟩ := (hcov_exact t').mp hc
              refine ⟨hlt', i, Nat.lt_succ_of_lt hi, ?_⟩
              rw [hu'_pref i hi]; exact hb
            · refine ⟨hlt', accRev.length, Nat.lt_succ_self _, ?_⟩
              rw [hu'_k, hi0_eq]; exact hbad'
          · rintro ⟨hlt', i, hi, hbad'⟩
            simp only [List.length_cons] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · left
              refine (hcov_exact t').mpr ⟨hlt', i, hlt, ?_⟩
              rwa [← hu'_pref i hlt]
            · right
              refine ⟨hlt', ?_⟩
              rw [hu'_k, hi0_eq] at hbad'
              exact hbad'
        · intro j hj
          simp only [List.length_cons] at hj
          exact hforb' (σ j) (hsw.2.2.2 j hj)

/-- **Main soundness theorem for `coverChainSearch`:**
If `stepsProd steps = q ^ k * ell_rem` with `q` prime, `p` odd prime, `Nat.Coprime (q ^ k) p`,
`Nat.Coprime ell_rem (q ^ k * p)`, every `fix0 = true` step divides `q ^ k`, and
`coverChainSearch n p steps = true`, then `I(n, stepsProd steps, p)` is empty. -/
theorem coverChainSearch_sound {n p q k ell_rem : ℕ} {steps : List (ℕ × Bool)}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (hell_eq : stepsProd steps = q ^ k * ell_rem)
    (hvalid : validFixSteps (q ^ k) 1 steps)
    (hcheck : coverChainSearch n p steps = true) :
    ∀ u : Fin n → ℕ, ¬ isImproper (stepsProd steps) p u := by
  intro u0 hu0
  have hu0' : ∃ u : Fin n → ℕ, isImproper (q ^ k * ell_rem) p u := ⟨u0, hell_eq ▸ hu0⟩
  obtain ⟨u, hu_qk, hu0_mod, hrange⟩ :=
    exists_canonical_improper_primePow hn hq hrem hp hp2 hcop_qp hcop_rem hu0'
  have hu : isImproper (stepsProd steps) p u := hell_eq.symm ▸ hu_qk
  have hn0 : 0 < n := by omega
  have hell_pos : 0 < stepsProd steps := by
    rw [hell_eq]; exact Nat.mul_pos (pow_pos hq.pos k) hrem
  have hu0_p : u ⟨0, hn0⟩ % p = 1 := by
    have hdvd : p ∣ q ^ k * p := dvd_mul_left p (q ^ k)
    rw [← Nat.mod_mod_of_dvd (u ⟨0, hn0⟩) hdvd, hu0_mod, Nat.mod_eq_of_lt (by omega)]
  have hhalf_lt : (p - 1) / 2 < p := by omega
  have h1_le_half : 1 ≤ (p - 1) / 2 := by omega
  have hn_ne : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [coverChainSearch, hn_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  refine coverSearchAux_sound (ell := stepsProd steps) hn0 hell_pos hp.pos hhalf_lt
    (by simp) (by simp; omega) hu hrange
    (fun i hi => by
      simp only [List.length_singleton] at hi
      have : i = 0 := by omega
      subst this
      simp [hu0_p])
    (fun t => by
      rw [maskTable_getD h1_le_half, testBit_badTimeMask, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hlt, hb⟩
        exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
      · rintro ⟨hlt, i, hi, hb⟩
        simp only [List.length_singleton] at hi
        have : i = 0 := by omega
        subst this
        exact ⟨hlt, by simpa [hu0_p] using hb⟩)
    (fun i _ => by simp)
    (fun w u' hu' hu0' hw_len hw_mod hleaf => by
      have hu'_one : isImproper (1 * stepsProd steps) p u' := by simpa [one_mul] using hu'
      have hu'0_mod : u' ⟨0, hn0⟩ % (q ^ k * p) = 1 := by rw [hu0']; exact hu0_mod
      have hw_mod' : ∀ i : Fin n, coverVecOfList (n := n) w i = u' i % (1 * p) := by
        intro i; simpa [one_mul] using hw_mod i
      exact fastLiftChain_sound hn0 Nat.one_pos (by omega) hvalid hu'0_mod hw_len hw_mod'
        hu'_one hleaf)
    hcheck

/-! ### Ready-to-use wrappers for `k = 7` (`n = 6`) and `k = 8` (`n = 7`) -/

/-- Optimal lift chain for `k = 7` (`n = 6`, `ell = 56`): fixes `a 0 = 0` on `[2, 2, 2]`,
then lifts by `7`. -/
def stepsSix : List (ℕ × Bool) :=
  [(2, true), (2, true), (2, true), (7, false)]

/-- Optimal lift chain for `k = 8` (`n = 7`, `ell = 8`): fixes `a 0 = 0` on `[2, 2, 2]`. -/
def stepsSeven : List (ℕ × Bool) :=
  [(2, true), (2, true), (2, true)]

theorem stepsProd_six : stepsProd stepsSix = 56 := by decide

theorem stepsProd_seven : stepsProd stepsSeven = 8 := by decide

theorem validFixSteps_six : validFixSteps (2 ^ 3) 1 stepsSix := by
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, (fun h => by cases h), trivial⟩

theorem validFixSteps_seven : validFixSteps (2 ^ 3) 1 stepsSeven := by
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, trivial⟩

/-- Soundness wrapper for `k = 7` (`n = 6`, `ell = 56`). -/
theorem coverChainSearch_sound_six {p : ℕ} (hp : Nat.Prime p) (hp7 : 7 < p)
    (hcheck : coverChainSearch 6 p stepsSix = true) :
    ∀ u : Fin 6 → ℕ, ¬ isImproper 56 p u := by
  have hcop_8p : Nat.Coprime (2 ^ 3) p := by
    refine Nat.Coprime.pow_left 3 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have hle := Nat.le_of_dvd (by omega) h; omega).symm
  have hcop_7_8p : Nat.Coprime 7 (2 ^ 3 * p) := by
    refine Nat.Coprime.mul_right (by decide) ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have hle := Nat.le_of_dvd (by omega) h; omega).symm
  have h := coverChainSearch_sound (n := 6) (p := p) (q := 2) (k := 3) (ell_rem := 7)
    (by omega) Nat.prime_two (by omega) hp (by omega) hcop_8p hcop_7_8p
    (by decide) validFixSteps_six hcheck
  simpa [stepsProd_six] using h

/-- Soundness wrapper for `k = 8` (`n = 7`, `ell = 8`). -/
theorem coverChainSearch_sound_seven {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcheck : coverChainSearch 7 p stepsSeven = true) :
    ∀ u : Fin 7 → ℕ, ¬ isImproper 8 p u := by
  have hcop_8p : Nat.Coprime (2 ^ 3) p := by
    refine Nat.Coprime.pow_left 3 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have hle := Nat.le_of_dvd (by omega) h; omega).symm
  have h := coverChainSearch_sound (n := 7) (p := p) (q := 2) (k := 3) (ell_rem := 1)
    (by omega) Nat.prime_two (by omega) hp hp2 hcop_8p (Nat.coprime_one_left _)
    (by decide) validFixSteps_seven hcheck
  simpa [stepsProd_seven] using h

end LonelyRunner
