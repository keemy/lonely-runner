module

public import FastGenum
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.RelationRank

@[expose] public section

/-!
# Soundness of `FastGenum`'s Ternary-SOS Riesz-Positivstellensatz Orbit Refuter (`FastGenumSOS`)

Proves 100% soundness of:
- `RatQ` arithmetic and order semantics,
- generic `forIn` loop-extraction helpers (reused by `FastGenumSound`),
- `normalizePoly`, `polyEq`, `expandSOSTerms`, `mulCosSubYCut`,
- `checkKerFullRank` and `verifyOrbitMatch`,
- `checkTernaryRieszSOSCert`, `checkEncodedSOSCert`, `checkEncodedSOSCerts`:
  any verified orbit certificate refutes `¬ HasLR v` for ALL positive injective `v : Fin n → ℕ`
  whose greedy odd-ternary basis matches `ker` (even when `a < n`!).

All theorems in this file use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.FastGenumSOS

open scoped BigOperators Matrix
open LonelyRunner LonelyRunner.FastGenum LonelyRunner.GenumCaps

/-! ## §0. Generic `forIn` Loop Extraction Helpers -/

lemma forIn_list_yield_foldl {α β : Type*} (xs : List α) (init : β) (step : β → α → β) :
    (forIn (m := Id) xs init fun x s => pure (ForInStep.yield (step s x))).run =
      xs.foldl step init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons, pure, bind, List.foldl_cons]
    exact ih (step init a)

lemma forIn_array_yield_foldl {α β : Type*} (xs : Array α) (init : β) (step : β → α → β) :
    (forIn (m := Id) xs init fun x s => pure (ForInStep.yield (step s x))).run =
      xs.toList.foldl step init := by
  rw [← Array.forIn_toList]
  exact forIn_list_yield_foldl xs.toList init step

lemma forIn_range_yield_foldl {β : Type*} (lo hi : Nat) (init : β) (step : β → Nat → β) :
    (forIn (m := Id) [lo : hi] init fun i s => pure (ForInStep.yield (step s i))).run =
      (List.range' lo (hi - lo) 1).foldl step init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : ([lo : hi] : Std.Legacy.Range).start = lo ∧
      ([lo : hi] : Std.Legacy.Range).size = hi - lo ∧
      ([lo : hi] : Std.Legacy.Range).step = 1 := by
    simp [Std.Legacy.Range.size]
  rw [hr.1, hr.2.1, hr.2.2]
  exact forIn_list_yield_foldl _ init step

/-- Early-exit boolean loop over a list: returning `true` implies predicate holds on all elements. -/
lemma forIn_list_all_true {α : Type*} (xs : List α) (p : α → Bool)
    (h : (Id.run do
      for x in xs do
        if !p x then return false
      return true) = true) :
    ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [Id.run, bind, pure, List.forIn_cons] at h
    by_cases hpa : p a = true
    · simp only [hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hpa
      · exact ih h x hmem
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpa', Bool.not_false, ↓reduceIte] at h
      cases h

/-- Early-exit boolean loop over an `Array`. -/
lemma forIn_array_all_true {α : Type*} (xs : Array α) (p : α → Bool)
    (h : (Id.run do
      for x in xs do
        if !p x then return false
      return true) = true) :
    ∀ x ∈ xs.toList, p x = true := by
  have h' : (Id.run do
      for x in xs.toList do
        if !p x then return false
      return true) = true := by
    simpa only [Id.run, Array.forIn_toList] using h
  exact forIn_list_all_true xs.toList p h'

/-- Early-exit boolean loop over `[lo : hi]`. -/
lemma forIn_range_all_true (lo hi : Nat) (p : Nat → Bool)
    (h : (Id.run do
      for i in [lo : hi] do
        if !p i then return false
      return true) = true) :
    ∀ i, lo ≤ i → i < hi → p i = true := by
  have h' : (Id.run do
      for i in List.range' lo (hi - lo) 1 do
        if !p i then return false
      return true) = true := by
    have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([lo : hi] : Std.Legacy.Range)
      (none, ()) (fun i (_ : Option Bool × Unit) =>
        if (!p i) = true then pure (ForInStep.done (some false, ()))
        else pure (ForInStep.yield (none, ())))
    have hr : ([lo : hi] : Std.Legacy.Range).start = lo ∧
        ([lo : hi] : Std.Legacy.Range).size = hi - lo ∧
        ([lo : hi] : Std.Legacy.Range).step = 1 := by
      simp [Std.Legacy.Range.size]
    rw [hr.1, hr.2.1, hr.2.2] at hrew
    simpa only [Id.run, hrew] using h
  intro i hlo hhi
  apply forIn_list_all_true (List.range' lo (hi - lo) 1) p h' i
  rw [List.mem_range'_1]
  omega

/-- Variant of `forIn_range_all_true` for `if q i then return false` (negated guard). -/
lemma forIn_range_none_true (lo hi : Nat) (q : Nat → Bool)
    (h : (Id.run do
      for i in [lo : hi] do
        if q i then return false
      return true) = true) :
    ∀ i, lo ≤ i → i < hi → q i = false := by
  have h' : (Id.run do
      for i in [lo : hi] do
        if !(!q i) then return false
      return true) = true := by
    simpa only [Bool.not_not] using h
  intro i hlo hhi
  have := forIn_range_all_true lo hi (fun j => !q j) h' i hlo hhi
  simpa using this

/-- Variant of `forIn_array_all_true` for `if q x then return false`. -/
lemma forIn_array_none_true {α : Type*} (xs : Array α) (q : α → Bool)
    (h : (Id.run do
      for x in xs do
        if q x then return false
      return true) = true) :
    ∀ x ∈ xs.toList, q x = false := by
  have h' : (Id.run do
      for x in xs do
        if !(!q x) then return false
      return true) = true := by
    simpa only [Bool.not_not] using h
  intro x hx
  have := forIn_array_all_true xs (fun y => !q y) h' x hx
  simpa using this

/-- Universal early-exit loop characterization over a list:
works for ANY loop body `step : α → ForInStep (Option Bool × Unit)` (arbitrary `if`, `match`,
nested `forIn`, `Break.runK.match_1`, any `Decidable` instance). -/
lemma forIn_list_early_dispatch {α : Type} (xs : List α)
    (step : α → ForInStep (Option Bool × Unit)) (P : α → Prop)
    (hstep : ∀ x ∈ xs,
      (step x = ForInStep.yield (none, ()) ∧ P x) ∨
      step x = ForInStep.done (some false, ())) :
    let res := (forIn (m := Id) xs (none, ()) fun x _ => step x).1
    (res = none ∧ ∀ x ∈ xs, P x) ∨ res = some false := by
  induction xs with
  | nil => exact Or.inl ⟨rfl, fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons a as ih =>
    simp only [List.forIn_cons, pure, bind]
    rcases hstep a (List.mem_cons_self ..) with ⟨hy, hPa⟩ | hd
    · rw [hy]
      rcases ih (fun x hx => hstep x (List.mem_cons_of_mem a hx)) with ⟨hnone, hPas⟩ | hfalse
      · exact Or.inl ⟨hnone, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hPa) (hPas x)⟩
      · exact Or.inr hfalse
    · rw [hd]
      exact Or.inr rfl

/-- Universal early-exit loop characterization over `[lo : hi]`. -/
lemma forIn_range_early_dispatch (lo hi : Nat)
    (step : Nat → ForInStep (Option Bool × Unit)) (P : Nat → Prop)
    (hstep : ∀ i, lo ≤ i → i < hi →
      (step i = ForInStep.yield (none, ()) ∧ P i) ∨
      step i = ForInStep.done (some false, ())) :
    let res := (forIn (m := Id) [lo : hi] (none, ()) fun i _ => step i).1
    (res = none ∧ ∀ i, lo ≤ i → i < hi → P i) ∨ res = some false := by
  have hmem : ∀ i ∈ List.range' lo (hi - lo) 1, lo ≤ i ∧ i < hi := by
    intro i hi'; rw [List.mem_range'_1] at hi'; omega
  have hr : ([lo : hi] : Std.Legacy.Range).start = lo ∧
      ([lo : hi] : Std.Legacy.Range).size = hi - lo ∧
      ([lo : hi] : Std.Legacy.Range).step = 1 := by simp [Std.Legacy.Range.size]
  have h := forIn_list_early_dispatch (List.range' lo (hi - lo) 1) step P
    (fun i hi' => hstep i (hmem i hi').1 (hmem i hi').2)
  dsimp only at h ⊢
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hr.1, hr.2.1, hr.2.2]
  rcases h with ⟨hnone, hall⟩ | hfalse
  · exact Or.inl ⟨hnone, fun i hlo hhi => hall i (by rw [List.mem_range'_1]; omega)⟩
  · exact Or.inr hfalse

/-- Universal early-exit loop characterization over an `Array`. -/
lemma forIn_array_early_dispatch {α : Type} (xs : Array α)
    (step : α → ForInStep (Option Bool × Unit)) (P : α → Prop)
    (hstep : ∀ x ∈ xs.toList,
      (step x = ForInStep.yield (none, ()) ∧ P x) ∨
      step x = ForInStep.done (some false, ())) :
    let res := (forIn (m := Id) xs (none, ()) fun x _ => step x).1
    (res = none ∧ ∀ x ∈ xs.toList, P x) ∨ res = some false := by
  dsimp only
  rw [← Array.forIn_toList]
  exact forIn_list_early_dispatch xs.toList step P hstep

set_option linter.auxLemma false in
/-- Universal 2D nested early-exit loop characterization matching `do`-elaborated
`for i in [0 : m] do for j in [0 : n] do ...` (`Break.runK.match_1`). -/
lemma forIn_range2_early_dispatch (m n : Nat)
    (step : Nat → Nat → ForInStep (Option Bool × Unit)) (P : Nat → Nat → Prop)
    (hstep : ∀ i < m, ∀ j < n,
      (step i j = ForInStep.yield (none, ()) ∧ P i j) ∨
      step i j = ForInStep.done (some false, ())) :
    let res := (forIn (m := Id) [0 : m] (none, ()) fun i _ =>
      Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Unit)))
        (forIn (m := Id) [0 : n] (none, ()) fun j _ => step i j).1
        (fun r => ForInStep.done (some r, ()))
        (fun _ => ForInStep.yield (none, ()))).1
    (res = none ∧ ∀ i < m, ∀ j < n, P i j) ∨ res = some false := by
  have h := forIn_range_early_dispatch 0 m
    (fun i =>
      Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Unit)))
        (forIn (m := Id) [0 : n] (none, ()) fun j _ => step i j).1
        (fun r => ForInStep.done (some r, ()))
        (fun _ => ForInStep.yield (none, ())))
    (fun i => ∀ j < n, P i j)
    (fun i _ hi => by
      have hin := forIn_range_early_dispatch 0 n (step i) (P i)
        (fun j _ hj => hstep i hi j hj)
      dsimp only at hin
      rcases hin with ⟨hnone, hall⟩ | hfalse
      · exact Or.inl ⟨by rw [hnone], fun j hj => hall j (Nat.zero_le j) hj⟩
      · exact Or.inr (by rw [hfalse]))
  dsimp only at h ⊢
  rcases h with ⟨hnone, hall⟩ | hfalse
  · exact Or.inl ⟨hnone, fun i hi => hall i (Nat.zero_le i) hi⟩
  · exact Or.inr hfalse

/-- Universal stateful early-exit loop characterization over a list. -/
lemma forIn_list_early_inv_dispatch {α σ : Type} (xs : List α) (s0 : σ)
    (step : α → σ → ForInStep (Option Bool × σ)) (Inv : List α → σ → Prop)
    (h0 : Inv [] s0)
    (hstep : ∀ pref x s, Inv pref s →
      (∃ s', step x s = ForInStep.yield (none, s') ∧ Inv (pref ++ [x]) s') ∨
      (∃ s', step x s = ForInStep.done (some false, s'))) :
    let res := forIn (m := Id) xs (none, s0) fun x st => step x st.2
    (res.1 = none ∧ Inv xs res.2) ∨ res.1 = some false := by
  suffices hgen : ∀ (ys pref : List α) (s : σ), Inv pref s →
      let res := forIn (m := Id) ys (none, s) fun x st => step x st.2
      (res.1 = none ∧ Inv (pref ++ ys) res.2) ∨ res.1 = some false by
    simpa using hgen xs [] s0 h0
  intro ys
  induction ys with
  | nil =>
    intro pref s hInv
    exact Or.inl ⟨rfl, by simpa [pure] using hInv⟩
  | cons y rest ih =>
    intro pref s hInv
    dsimp only
    simp only [List.forIn_cons, pure, bind]
    rcases hstep pref y s hInv with ⟨s', hy, hInv'⟩ | ⟨s', hd⟩
    · rw [hy]
      rcases ih (pref ++ [y]) s' hInv' with ⟨hnone, hInvFin⟩ | hfalse
      · exact Or.inl ⟨hnone, by simpa [List.append_assoc] using hInvFin⟩
      · exact Or.inr hfalse
    · rw [hd]
      exact Or.inr rfl

/-- Universal stateful early-exit loop characterization over `[lo : hi]`. -/
lemma forIn_range_early_inv_dispatch {σ : Type} (lo hi : Nat) (s0 : σ)
    (step : Nat → σ → ForInStep (Option Bool × σ)) (Inv : List Nat → σ → Prop)
    (h0 : Inv [] s0)
    (hstep : ∀ pref i s, Inv pref s →
      (∃ s', step i s = ForInStep.yield (none, s') ∧ Inv (pref ++ [i]) s') ∨
      (∃ s', step i s = ForInStep.done (some false, s'))) :
    let res := forIn (m := Id) [lo : hi] (none, s0) fun i st => step i st.2
    (res.1 = none ∧ Inv (List.range' lo (hi - lo) 1) res.2) ∨ res.1 = some false := by
  have hr : ([lo : hi] : Std.Legacy.Range).start = lo ∧
      ([lo : hi] : Std.Legacy.Range).size = hi - lo ∧
      ([lo : hi] : Std.Legacy.Range).step = 1 := by simp [Std.Legacy.Range.size]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hr.1, hr.2.1, hr.2.2]
  exact forIn_list_early_inv_dispatch (List.range' lo (hi - lo) 1) s0 step Inv h0 hstep

/-- Universal stateful early-exit loop characterization over an `Array`. -/
lemma forIn_array_early_inv_dispatch {α σ : Type} (xs : Array α) (s0 : σ)
    (step : α → σ → ForInStep (Option Bool × σ)) (Inv : List α → σ → Prop)
    (h0 : Inv [] s0)
    (hstep : ∀ pref x s, Inv pref s →
      (∃ s', step x s = ForInStep.yield (none, s') ∧ Inv (pref ++ [x]) s') ∨
      (∃ s', step x s = ForInStep.done (some false, s'))) :
    let res := forIn (m := Id) xs (none, s0) fun x st => step x st.2
    (res.1 = none ∧ Inv xs.toList res.2) ∨ res.1 = some false := by
  dsimp only
  rw [← Array.forIn_toList]
  exact forIn_list_early_inv_dispatch xs.toList s0 step Inv h0 hstep

/-! ## §1. Exact `RatQ` Semantics & Polynomial Evaluation Bridge -/

/-- Exact rational value of `q : RatQ` (`q.num / q.den` in `ℝ`). -/
noncomputable def _root_.LonelyRunner.FastGenum.RatQ.toReal (q : RatQ) : ℝ :=
  (q.num : ℝ) / (q.den : ℝ)

lemma RatQ.mkNorm_den_pos (n : Int) (d : Nat) : 0 < (RatQ.mkNorm n d).den := by
  unfold RatQ.mkNorm
  split_ifs with h1 h2
  · decide
  · decide
  · have hd : 0 < d := Nat.pos_of_ne_zero (by simpa using h1)
    exact Nat.div_pos (Nat.gcd_le_right _ hd) (Nat.gcd_pos_of_pos_right _ hd)

lemma RatQ.mkNorm_toReal (n : Int) {d : Nat} (hd : 0 < d) :
    (RatQ.mkNorm n d).toReal = (n : ℝ) / (d : ℝ) := by
  unfold RatQ.mkNorm RatQ.toReal
  have hd0 : (d == 0) = false := by simp [Nat.ne_of_gt hd]
  simp only [hd0, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hn0
  · have hn : n = 0 := by simpa using hn0
    simp [hn]
  · set g := Nat.gcd n.natAbs d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    have hgd : g ∣ d := Nat.gcd_dvd_right _ _
    have hgn_nat : g ∣ n.natAbs := Nat.gcd_dvd_left _ _
    have hgn : (g : Int) ∣ n := Int.natCast_dvd.mpr hgn_nat
    have hn_eq : (n / (g : Int) : Int) * (g : Int) = n := Int.ediv_mul_cancel hgn
    have hd_eq : (d / g) * g = d := Nat.div_mul_cancel hgd
    have hnR : ((n / (g : Int) : Int) : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
    have hdR : ((d / g : Nat) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
    rw [← hnR, ← hdR, mul_div_mul_right _ _ hgR]

lemma RatQ.zero_toReal : RatQ.zero.toReal = 0 := by simp [RatQ.zero, RatQ.toReal]
lemma RatQ.one_toReal : RatQ.one.toReal = 1 := by simp [RatQ.one, RatQ.toReal]
lemma RatQ.ofInt_toReal (n : Int) : (RatQ.ofInt n).toReal = (n : ℝ) := by
  simp [RatQ.ofInt, RatQ.toReal]
lemma RatQ.neg_toReal (x : RatQ) : x.neg.toReal = -x.toReal := by
  simp [RatQ.neg, RatQ.toReal, neg_div]
lemma RatQ.neg_den (x : RatQ) : x.neg.den = x.den := rfl
lemma RatQ.add_den_pos (x y : RatQ) : 0 < (x.add y).den := RatQ.mkNorm_den_pos _ _
lemma RatQ.sub_den_pos (x y : RatQ) : 0 < (x.sub y).den := RatQ.mkNorm_den_pos _ _
lemma RatQ.mul_den_pos (x y : RatQ) : 0 < (x.mul y).den := RatQ.mkNorm_den_pos _ _

lemma RatQ.add_toReal {x y : RatQ} (hx : 0 < x.den) (hy : 0 < y.den) :
    (x.add y).toReal = x.toReal + y.toReal := by
  unfold RatQ.add
  rw [RatQ.mkNorm_toReal _ (Nat.mul_pos hx hy)]
  unfold RatQ.toReal
  have hxR : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hx)
  have hyR : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hy)
  push_cast
  field_simp [hxR, hyR]

lemma RatQ.sub_toReal {x y : RatQ} (hx : 0 < x.den) (hy : 0 < y.den) :
    (x.sub y).toReal = x.toReal - y.toReal := by
  unfold RatQ.sub
  rw [RatQ.mkNorm_toReal _ (Nat.mul_pos hx hy)]
  unfold RatQ.toReal
  have hxR : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hx)
  have hyR : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hy)
  push_cast
  field_simp [hxR, hyR]

lemma RatQ.mul_toReal {x y : RatQ} (hx : 0 < x.den) (hy : 0 < y.den) :
    (x.mul y).toReal = x.toReal * y.toReal := by
  unfold RatQ.mul
  rw [RatQ.mkNorm_toReal _ (Nat.mul_pos hx hy)]
  unfold RatQ.toReal
  push_cast
  ring

lemma RatQ.le_toReal {x y : RatQ} (hx : 0 < x.den) (hy : 0 < y.den) (h : x.le y = true) :
    x.toReal ≤ y.toReal := by
  unfold RatQ.le at h
  have hZ : x.num * (y.den : Int) ≤ y.num * (x.den : Int) := of_decide_eq_true h
  have hR : (x.num : ℝ) * (y.den : ℝ) ≤ (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast hZ
  unfold RatQ.toReal
  have hxR : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr hx
  have hyR : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.mpr hy
  exact (div_le_div_iff₀ hxR hyR).mpr hR

lemma RatQ.lt_toReal {x y : RatQ} (hx : 0 < x.den) (hy : 0 < y.den) (h : x.lt y = true) :
    x.toReal < y.toReal := by
  unfold RatQ.lt at h
  have hZ : x.num * (y.den : Int) < y.num * (x.den : Int) := of_decide_eq_true h
  have hR : (x.num : ℝ) * (y.den : ℝ) < (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast hZ
  unfold RatQ.toReal
  have hxR : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr hx
  have hyR : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.mpr hy
  exact (div_lt_div_iff₀ hxR hyR).mpr hR

lemma RatQ.eq_toReal {x y : RatQ} (h : x.eq y = true) :
    0 < x.den ∧ 0 < y.den ∧ x.toReal = y.toReal := by
  unfold RatQ.eq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, hy⟩, hZ⟩ := h
  refine ⟨hx, hy, ?_⟩
  have hR : (x.num : ℝ) * (y.den : ℝ) = (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast hZ
  unfold RatQ.toReal
  have hxR : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hx)
  have hyR : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hy)
  exact (div_eq_div_iff hxR hyR).mpr hR

/-! ### Complex-Exponential Evaluation of Polynomial Lists on `ℝ^{dKer}` -/

/-- Dot product of an `Array Int` frequency `m` with `u : Fin dKer → ℝ`. -/
noncomputable def freqDot {dKer : Nat} (m : Array Int) (u : Fin dKer → ℝ) : ℝ :=
  ∑ d : Fin dKer, (m.getD d.1 0 : ℝ) * u d

/-- Complex exponential `exp(2π i (m · u))`. -/
noncomputable def cExp {dKer : Nat} (m : Array Int) (u : Fin dKer → ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * freqDot m u : ℝ) * Complex.I)

/-- Evaluate a list of `(freq, coeff : RatQ)` pairs as a complex trigonometric polynomial on `u`. -/
noncomputable def evalPolyList {dKer : Nat} (ps : List (Array Int × RatQ)) (u : Fin dKer → ℝ) : ℂ :=
  (ps.map fun p => (p.2.toReal : ℂ) * cExp p.1 u).sum

lemma evalPolyList_nil {dKer : Nat} (u : Fin dKer → ℝ) :
    evalPolyList ([] : List (Array Int × RatQ)) u = 0 := rfl

lemma evalPolyList_cons {dKer : Nat} (p : Array Int × RatQ) (ps : List (Array Int × RatQ))
    (u : Fin dKer → ℝ) :
    evalPolyList (p :: ps) u = (p.2.toReal : ℂ) * cExp p.1 u + evalPolyList ps u := rfl

lemma evalPolyList_append {dKer : Nat} (p q : List (Array Int × RatQ)) (u : Fin dKer → ℝ) :
    evalPolyList (p ++ q) u = evalPolyList p u + evalPolyList q u := by
  simp [evalPolyList]

lemma evalPolyList_perm {dKer : Nat} {p q : List (Array Int × RatQ)} (h : p.Perm q)
    (u : Fin dKer → ℝ) :
    evalPolyList p u = evalPolyList q u :=
  (h.map _).sum_eq

lemma freqDot_vecAdd {dKer : Nat} {a b : Array Int} (ha : a.size = dKer) (hb : b.size = dKer)
    (u : Fin dKer → ℝ) :
    freqDot (vecAddI a b) u = freqDot a u + freqDot b u := by
  unfold freqDot vecAddI
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd_a : d.1 < a.size := by omega
  have hd_b : d.1 < b.size := by omega
  have h1 : (Array.ofFn fun i : Fin a.size => a[i.1]! + b[i.1]!).getD d.1 0 = a[d.1] + b[d.1] := by
    simp [Array.getD, hd_a, getElem!_pos b d.1 hd_b]
  have h2 : a.getD d.1 0 = a[d.1] := by simp [Array.getD, hd_a]
  have h3 : b.getD d.1 0 = b[d.1] := by simp [Array.getD, hd_b]
  rw [h1, h2, h3]
  push_cast
  ring

lemma freqDot_vecSub {dKer : Nat} {a b : Array Int} (ha : a.size = dKer) (hb : b.size = dKer)
    (u : Fin dKer → ℝ) :
    freqDot (vecSubI a b) u = freqDot a u - freqDot b u := by
  unfold freqDot vecSubI
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd_a : d.1 < a.size := by omega
  have hd_b : d.1 < b.size := by omega
  have h1 : (Array.ofFn fun i : Fin a.size => a[i.1]! - b[i.1]!).getD d.1 0 = a[d.1] - b[d.1] := by
    simp [Array.getD, hd_a, getElem!_pos b d.1 hd_b]
  have h2 : a.getD d.1 0 = a[d.1] := by simp [Array.getD, hd_a]
  have h3 : b.getD d.1 0 = b[d.1] := by simp [Array.getD, hd_b]
  rw [h1, h2, h3]
  push_cast
  ring

lemma freqDot_vecNeg {dKer : Nat} {a : Array Int} (ha : a.size = dKer) (u : Fin dKer → ℝ) :
    freqDot (vecNegI a) u = -freqDot a u := by
  unfold freqDot vecNegI
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd_a : d.1 < a.size := by omega
  have h1 : (a.map (- ·)).getD d.1 0 = -a[d.1] := by
    simp [Array.getD, hd_a]
  have h2 : a.getD d.1 0 = a[d.1] := by simp [Array.getD, hd_a]
  rw [h1, h2]
  push_cast
  ring

lemma cExp_vecSub {dKer : Nat} {a b : Array Int} (ha : a.size = dKer) (hb : b.size = dKer)
    (u : Fin dKer → ℝ) :
    cExp (vecSubI a b) u = cExp a u * starRingEnd ℂ (cExp b u) := by
  unfold cExp
  rw [freqDot_vecSub ha hb, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma cExp_add_sub_eq_cos {dKer : Nat} {fr ki : Array Int} (hf : fr.size = dKer) (hk : ki.size = dKer)
    (u : Fin dKer → ℝ) :
    ((1 / 2 : ℝ) : ℂ) * cExp (vecAddI fr ki) u + ((1 / 2 : ℝ) : ℂ) * cExp (vecSubI fr ki) u =
      (Real.cos (2 * Real.pi * freqDot ki u) : ℂ) * cExp fr u := by
  unfold cExp
  rw [freqDot_vecAdd hf hk, freqDot_vecSub hf hk]
  have hcos : (Real.cos (2 * Real.pi * freqDot ki u) : ℂ) =
      (Complex.exp ((2 * Real.pi * freqDot ki u : ℝ) * Complex.I) +
       Complex.exp (-((2 * Real.pi * freqDot ki u : ℝ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  rw [hcos]
  have he1 : Complex.exp ((2 * Real.pi * (freqDot fr u + freqDot ki u) : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * freqDot ki u : ℝ) * Complex.I) *
      Complex.exp ((2 * Real.pi * freqDot fr u : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp ((2 * Real.pi * (freqDot fr u - freqDot ki u) : ℝ) * Complex.I) =
      Complex.exp (-((2 * Real.pi * freqDot ki u : ℝ) * Complex.I)) *
      Complex.exp ((2 * Real.pi * freqDot fr u : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he1, he2]
  push_cast
  ring

/-- `normalizePoly` preserves `evalPolyList` (whenever all input denominators are positive) and
produces positive denominators on all output entries. -/
lemma normalizePoly_eval_and_den {dKer : Nat} (ps : Array (Array Int × RatQ))
    (hden : ∀ p ∈ ps.toList, 0 < p.2.den)
    (u : Fin dKer → ℝ) :
    (∀ p ∈ (normalizePoly ps).toList, 0 < p.2.den) ∧
    (∀ p ∈ (normalizePoly ps).toList, ∃ q ∈ ps.toList, p.1 = q.1) ∧
    evalPolyList (normalizePoly ps).toList u = evalPolyList ps.toList u := by
  unfold normalizePoly
  set sorted := (ps.toList.mergeSort (fun a b => !vecLtI b.1 a.1)).toArray with hsorted_def
  have hperm : sorted.toList.Perm ps.toList := by
    simpa [sorted] using List.mergeSort_perm ps.toList (fun a b => !vecLtI b.1 a.1)
  have hden_sorted : ∀ p ∈ sorted.toList, 0 < p.2.den :=
    fun p hp => hden p (hperm.subset hp)
  let stepFn : Array (Array Int × RatQ) → (Array Int × RatQ) → Array (Array Int × RatQ) :=
    fun out item =>
      let (fr, c) := item
      if c.num != 0 then
        if out.size > 0 && out[out.size - 1]!.1 == fr then
          let prev := out[out.size - 1]!.2
          let sum := prev.add c
          if sum.num == 0 then out.pop
          else out.set! (out.size - 1) (fr, sum)
        else out.push (fr, c)
      else out
  suffices hstep : ∀ (xs : List (Array Int × RatQ)) (out0 : Array (Array Int × RatQ)),
      (∀ p ∈ xs, 0 < p.2.den) →
      (∀ p ∈ out0.toList, 0 < p.2.den) →
      let out := xs.foldl stepFn out0
      (∀ p ∈ out.toList, 0 < p.2.den) ∧
      (∀ p ∈ out.toList, (∃ q ∈ out0.toList, p.1 = q.1) ∨ (∃ q ∈ xs, p.1 = q.1)) ∧
      evalPolyList out.toList u = evalPolyList out0.toList u + evalPolyList xs u by
    have hrun : (Id.run do
        let mut out : Array (Array Int × RatQ) := Array.mkEmpty sorted.size
        for (fr, c) in sorted do
          if c.num != 0 then
            if out.size > 0 && out[out.size - 1]!.1 == fr then
              let prev := out[out.size - 1]!.2
              let sum := prev.add c
              if sum.num == 0 then out := out.pop
              else out := out.set! (out.size - 1) (fr, sum)
            else
              out := out.push (fr, c)
        return out) = sorted.toList.foldl stepFn (Array.mkEmpty sorted.size) := by
      rw [← forIn_array_yield_foldl sorted (Array.mkEmpty sorted.size) stepFn]
      change (forIn (m := Id) sorted (Array.mkEmpty sorted.size) _).run = _
      congr 1
      apply congrArg (forIn sorted (Array.mkEmpty sorted.size))
      funext x s; rcases x with ⟨fr, c⟩; dsimp only [stepFn]; split_ifs <;> rfl
    rw [hrun]
    have hres := hstep sorted.toList (Array.mkEmpty sorted.size) hden_sorted (by simp)
    refine ⟨hres.1, ?_, ?_⟩
    · intro p hp
      rcases hres.2.1 p hp with ⟨q, hq, _⟩ | ⟨q, hq, hEq⟩
      · simp at hq
      · exact ⟨q, hperm.subset hq, hEq⟩
    · rw [hres.2.2]
      simp [evalPolyList_nil, evalPolyList_perm hperm u]
  intro xs
  induction xs with
  | nil =>
    intro out0 _ hout0
    exact ⟨hout0, fun p hp => Or.inl ⟨p, hp, rfl⟩, by simp [evalPolyList_nil]⟩
  | cons item rest ih =>
    intro out0 hxs hout0
    rcases item with ⟨fr, c⟩
    have hc_den : 0 < c.den := hxs (fr, c) (List.mem_cons_self ..)
    have hrest_den : ∀ p ∈ rest, 0 < p.2.den := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
    simp only [List.foldl_cons]
    set out1 : Array (Array Int × RatQ) := stepFn out0 (fr, c) with hout1_def
    have hout1 : (∀ p ∈ out1.toList, 0 < p.2.den) ∧
        (∀ p ∈ out1.toList, (∃ q ∈ out0.toList, p.1 = q.1) ∨ p.1 = fr) ∧
        evalPolyList out1.toList u = evalPolyList out0.toList u + (c.toReal : ℂ) * cExp fr u := by
      dsimp only [out1, stepFn]
      by_cases hcnz : c.num != 0
      · simp only [hcnz, ↓reduceIte]
        by_cases hmerge : (out0.size > 0 && out0[out0.size - 1]!.1 == fr) = true
        · simp only [hmerge, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmerge
          obtain ⟨hpos, hfr_eq⟩ := hmerge
          have hlast_idx : out0.size - 1 < out0.size := by omega
          have hget_last : out0[out0.size - 1]! = out0[out0.size - 1] := getElem!_pos out0 _ hlast_idx
          rw [hget_last] at hfr_eq ⊢
          set last := out0[out0.size - 1]
          have hlast_mem : last ∈ out0.toList := Array.getElem_mem_toList hlast_idx
          have hprev_den : 0 < last.2.den := hout0 last hlast_mem
          have hpop_eq : out0.toList = out0.pop.toList ++ [last] := by
            have h1 : out0.pop.toList = out0.toList.dropLast := Array.toList_pop
            rw [h1]
            have hne : out0.toList ≠ [] := by intro h; simp [← Array.length_toList, h] at hpos
            have hgl : out0.toList.getLast hne = last := by
              rw [List.getLast_eq_getElem]; simp [last]
            rw [← hgl, List.dropLast_append_getLast hne]
          have hpop_mem : ∀ p ∈ out0.pop.toList, p ∈ out0.toList := fun p hp => by
            rw [hpop_eq]; exact List.mem_append_left _ hp
          have hpop_den : ∀ p ∈ out0.pop.toList, 0 < p.2.den := fun p hp => hout0 p (hpop_mem p hp)
          set sum := last.2.add c
          have hsum_den : 0 < sum.den := RatQ.add_den_pos _ _
          have hsum_real : sum.toReal = last.2.toReal + c.toReal := RatQ.add_toReal hprev_den hc_den
          by_cases hs0 : sum.num == 0
          · simp only [hs0, ↓reduceIte]
            have hsn : sum.num = 0 := by simpa using hs0
            have hsr0 : sum.toReal = 0 := by simp [RatQ.toReal, hsn]
            refine ⟨hpop_den, fun p hp => Or.inl ⟨p, hpop_mem p hp, rfl⟩, ?_⟩
            rw [hpop_eq, evalPolyList_append, evalPolyList_cons, evalPolyList_nil, add_zero, hfr_eq]
            have hzero : (last.2.toReal : ℂ) + (c.toReal : ℂ) = 0 := by
              exact_mod_cast (show last.2.toReal + c.toReal = 0 by linarith)
            calc evalPolyList out0.pop.toList u
                = evalPolyList out0.pop.toList u + ((last.2.toReal : ℂ) + (c.toReal : ℂ)) * cExp fr u := by
                  rw [hzero, zero_mul, add_zero]
              _ = (evalPolyList out0.pop.toList u + (last.2.toReal : ℂ) * cExp fr u) +
                    (c.toReal : ℂ) * cExp fr u := by ring
          · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
            have hset_eq : (out0.set! (out0.size - 1) (fr, sum)).toList = out0.pop.toList ++ [(fr, sum)] := by
              simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlast_idx, ↓reduceDIte]
              apply List.ext_getElem
              · simp; omega
              · intro i hi1 hi2
                simp only [Array.toList_set, List.getElem_set, List.getElem_append,
                  Array.length_toList, Array.toList_pop, List.length_dropLast]
                by_cases hlast_i : i = out0.size - 1
                · subst hlast_i
                  simp only [↓reduceIte, lt_self_iff_false, ↓reduceDIte, Nat.sub_self, List.getElem_singleton]
                · have hilt : i < out0.size - 1 := by simp at hi1; omega
                  simp only [Ne.symm hlast_i, ↓reduceIte, hilt, ↓reduceDIte, List.getElem_dropLast]
            refine ⟨?_, ?_, ?_⟩
            · intro p hp
              rw [hset_eq, List.mem_append, List.mem_singleton] at hp
              rcases hp with hp | rfl
              · exact hpop_den p hp
              · exact hsum_den
            · intro p hp
              rw [hset_eq, List.mem_append, List.mem_singleton] at hp
              rcases hp with hp | rfl
              · exact Or.inl ⟨p, hpop_mem p hp, rfl⟩
              · exact Or.inr rfl
            · rw [hset_eq, hpop_eq, evalPolyList_append, evalPolyList_append,
                  evalPolyList_cons, evalPolyList_nil, evalPolyList_cons, evalPolyList_nil,
                  add_zero, add_zero, hfr_eq, hsum_real]
              push_cast; ring
        · simp only [hmerge, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · intro p hp
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hout0 p hp
            · exact hc_den
          · intro p hp
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact Or.inl ⟨p, hp, rfl⟩
            · exact Or.inr rfl
          · rw [Array.toList_push, evalPolyList_append, evalPolyList_cons, evalPolyList_nil, add_zero]
      · simp only [hcnz, Bool.false_eq_true, ↓reduceIte]
        have hcn0 : c.num = 0 := by simpa using hcnz
        have hcr0 : c.toReal = 0 := by simp [RatQ.toReal, hcn0]
        refine ⟨hout0, fun p hp => Or.inl ⟨p, hp, rfl⟩, ?_⟩
        simp [hcr0]
    have hrec := ih out1 hrest_den hout1.1
    refine ⟨hrec.1, ?_, ?_⟩
    · intro p hp
      rcases hrec.2.1 p hp with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
      · rcases hout1.2.1 q hq with ⟨r, hr, hEq2⟩ | hEq2
        · exact Or.inl ⟨r, hr, hEq.trans hEq2⟩
        · exact Or.inr ⟨(fr, c), List.mem_cons_self .., hEq.trans hEq2⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hEq⟩
    · rw [hrec.2.2, hout1.2.2, evalPolyList_cons]
      ring

/-- Soundness of `polyEq`: if `polyEq p q = true` and all denominators are positive, then
`evalPolyList p u = evalPolyList q u` for all `u : Fin dKer → ℝ`. -/
lemma polyEq_eval {dKer : Nat} {p q : Array (Array Int × RatQ)}
    (hp : ∀ x ∈ p.toList, 0 < x.2.den) (hq : ∀ x ∈ q.toList, 0 < x.2.den)
    (heq : polyEq p q = true) (u : Fin dKer → ℝ) :
    evalPolyList p.toList u = evalPolyList q.toList u := by
  have ⟨_, _, hp_ev⟩ := normalizePoly_eval_and_den p hp u
  have ⟨_, _, hq_ev⟩ := normalizePoly_eval_and_den q hq u
  rw [← hp_ev, ← hq_ev]
  unfold polyEq at heq
  set pn := normalizePoly p
  set qn := normalizePoly q
  by_cases hsz : pn.size != qn.size
  · simp [hsz] at heq
  have hsz_eq : pn.size = qn.size := by simpa using hsz
  simp only [hsz, Bool.false_eq_true, ↓reduceIte] at heq
  have hall := forIn_range_none_true 0 pn.size
    (fun i => pn[i]!.1 != qn[i]!.1 || !pn[i]!.2.eq qn[i]!.2) heq
  unfold evalPolyList
  have hmap : (pn.toList.map fun x => (x.2.toReal : ℂ) * cExp x.1 u) =
      (qn.toList.map fun x => (x.2.toReal : ℂ) * cExp x.1 u) := by
    apply List.ext_getElem
    · simp [hsz_eq]
    · intro i hi1 hi2
      have hi_p : i < pn.size := by simpa using hi1
      have hi_q : i < qn.size := by omega
      have hbad := hall i (Nat.zero_le i) hi_p
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hbad
      rw [getElem!_pos pn i hi_p, getElem!_pos qn i hi_q] at hbad
      obtain ⟨hfr, hrat⟩ := hbad
      have ⟨_, _, hr_eq⟩ := RatQ.eq_toReal hrat
      simp only [List.getElem_map, Array.getElem_toList, hfr, hr_eq]
  rw [hmap]

/-! ## §2. Soundness of `expandSOSTerms`, `mulCosSubYCut`, `checkKerFullRank`, `verifyOrbitMatch` -/

/-- Complex evaluation of an integer-coefficient polynomial list on `ℝ^{dKer}`. -/
noncomputable def evalIntPolyList {dKer : Nat} (xs : List (Array Int × Int)) (u : Fin dKer → ℝ) : ℂ :=
  (xs.map fun p => (p.2 : ℂ) * cExp p.1 u).sum

lemma evalIntPolyList_nil {dKer : Nat} (u : Fin dKer → ℝ) :
    evalIntPolyList ([] : List (Array Int × Int)) u = 0 := rfl

lemma evalIntPolyList_cons {dKer : Nat} (p : Array Int × Int) (ps : List (Array Int × Int))
    (u : Fin dKer → ℝ) :
    evalIntPolyList (p :: ps) u = (p.2 : ℂ) * cExp p.1 u + evalIntPolyList ps u := rfl

lemma evalIntPolyList_append {dKer : Nat} (p q : List (Array Int × Int)) (u : Fin dKer → ℝ) :
    evalIntPolyList (p ++ q) u = evalIntPolyList p u + evalIntPolyList q u := by
  simp [evalIntPolyList]

lemma evalIntPolyList_perm {dKer : Nat} {p q : List (Array Int × Int)} (h : p.Perm q)
    (u : Fin dKer → ℝ) :
    evalIntPolyList p u = evalIntPolyList q u :=
  (h.map _).sum_eq

/-- Soundness of `expandSOSTerms`: all output entries have positive denominator and frequency
size `dKer`, and for every `u : Fin dKer → ℝ`, the polynomial evaluates to a nonnegative real. -/
lemma expandSOSTerms_eval_nonneg {dKer : Nat} (sos : Array SOSTermQ)
    (hsos : ∀ st ∈ sos.toList, 0 < st.weight.den ∧ 0 ≤ st.weight.toReal)
    (u : Fin dKer → ℝ) :
    (∀ p ∈ (expandSOSTerms dKer sos).toList, 0 < p.2.den ∧ p.1.size = dKer) ∧
    ∃ r : ℝ, 0 ≤ r ∧ evalPolyList (expandSOSTerms dKer sos).toList u = (r : ℂ) := by
  unfold expandSOSTerms
  -- Step 1: factor a single SOSTermQ's contribution into a clean helper function `stepSOS`.
  let buildTermAcc (ts : Array (Array Int × Int)) : Array (Array Int × Int) := Id.run do
    let mut termAcc : Array (Array Int × Int) := Array.mkEmpty (ts.size * ts.size)
    for i in [0 : ts.size] do
      let (mi, ci) := ts[i]!
      for j in [0 : ts.size] do
        let (mj, cj) := ts[j]!
        if mi.size == dKer && mj.size == dKer then
          let prod := ci * cj
          if prod != 0 then
            termAcc := termAcc.push (vecSubI mi mj, prod)
    return termAcc
  let groupSorted (w : RatQ) (sorted : Array (Array Int × Int)) (acc0 : Array (Array Int × RatQ)) :
      Array (Array Int × RatQ) := Id.run do
    let mut acc := acc0
    let mut curFr : Array Int := #[]
    let mut curSum : Int := 0
    let mut hasCur := false
    for (fr, v) in sorted do
      if hasCur && curFr == fr then
        curSum := curSum + v
      else
        if hasCur && curSum != 0 then
          acc := acc.push (curFr, w.mul (RatQ.ofInt curSum))
        curFr := fr
        curSum := v
        hasCur := true
    if hasCur && curSum != 0 then
      acc := acc.push (curFr, w.mul (RatQ.ofInt curSum))
    return acc
  -- Lemma 1a: `buildTermAcc ts` has all freqs of size `dKer` and evaluates to `‖Z‖^2 ≥ 0`.
  have hbuild : ∀ (ts : Array (Array Int × Int)),
      (∀ p ∈ (buildTermAcc ts).toList, p.1.size = dKer) ∧
      ∃ r : ℝ, 0 ≤ r ∧ evalIntPolyList (buildTermAcc ts).toList u = (r : ℂ) := by
    intro ts
    let innerStep (mi : Array Int) (ci : Int) (acc : Array (Array Int × Int)) (j : Nat) :
        Array (Array Int × Int) :=
      let (mj, cj) := ts[j]!
      if mi.size == dKer && mj.size == dKer then
        let prod := ci * cj
        if prod != 0 then acc.push (vecSubI mi mj, prod) else acc
      else acc
    let outerStep (acc : Array (Array Int × Int)) (i : Nat) : Array (Array Int × Int) :=
      let (mi, ci) := ts[i]!
      (List.range' 0 ts.size 1).foldl (innerStep mi ci) acc
    have hinner : ∀ (mi : Array Int) (ci : Int) (js : List Nat) (acc0 : Array (Array Int × Int)),
        (∀ p ∈ acc0.toList, p.1.size = dKer) →
        let out := js.foldl (innerStep mi ci) acc0
        (∀ p ∈ out.toList, p.1.size = dKer) ∧
        evalIntPolyList out.toList u = evalIntPolyList acc0.toList u +
          (js.map fun j =>
            if mi.size = dKer ∧ (ts[j]!).1.size = dKer then
              ((ci : ℂ) * cExp mi u) * starRingEnd ℂ (((ts[j]!).2 : ℂ) * cExp (ts[j]!).1 u)
            else 0).sum := by
      intro mi ci js
      induction js with
      | nil => intro acc0 h0; exact ⟨h0, by simp⟩
      | cons j rest ih =>
        intro acc0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        set acc1 := innerStep mi ci acc0 j with hacc1_def
        have h1 : (∀ p ∈ acc1.toList, p.1.size = dKer) ∧
            evalIntPolyList acc1.toList u = evalIntPolyList acc0.toList u +
              (if mi.size = dKer ∧ (ts[j]!).1.size = dKer then
                ((ci : ℂ) * cExp mi u) * starRingEnd ℂ (((ts[j]!).2 : ℂ) * cExp (ts[j]!).1 u)
              else 0) := by
          dsimp only [acc1, innerStep]
          generalize htsj : ts[j]! = pair
          rcases pair with ⟨mj, cj⟩
          by_cases hsz : mi.size = dKer ∧ mj.size = dKer
          · simp only [hsz.1, hsz.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
            have hterm_eq : ((ci * cj : Int) : ℂ) * cExp (vecSubI mi mj) u =
                ((ci : ℂ) * cExp mi u) * starRingEnd ℂ ((cj : ℂ) * cExp mj u) := by
              rw [cExp_vecSub hsz.1 hsz.2]
              simp only [map_mul, map_intCast]
              push_cast; ring
            by_cases hnz : ci * cj = 0
            · simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have h0C : ((ci * cj : Int) : ℂ) * cExp (vecSubI mi mj) u = 0 := by
                simp [hnz]
              rw [← hterm_eq, h0C, add_zero]
              exact ⟨h0, rfl⟩
            · have hnzb : (ci * cj != 0) = true := by simp [hnz]
              simp only [hnzb, ↓reduceIte]
              refine ⟨?_, ?_⟩
              · intro p hp
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · exact h0 p hp
                · simp [vecSubI, hsz.1]
              · rw [Array.toList_push, evalIntPolyList_append, evalIntPolyList_cons,
                    evalIntPolyList_nil, add_zero, hterm_eq]
          · have hszb : (mi.size == dKer && mj.size == dKer) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
              tauto
            simp only [hszb, Bool.false_eq_true, ↓reduceIte, hsz, add_zero]
            exact ⟨h0, trivial⟩
        have hrec := ih acc1 h1.1
        refine ⟨hrec.1, ?_⟩
        rw [hrec.2, h1.2]
        ring
    have houter : ∀ (is : List Nat) (acc0 : Array (Array Int × Int)),
        (∀ p ∈ acc0.toList, p.1.size = dKer) →
        let out := is.foldl outerStep acc0
        (∀ p ∈ out.toList, p.1.size = dKer) ∧
        evalIntPolyList out.toList u = evalIntPolyList acc0.toList u +
          ((is.map fun i =>
            if (ts[i]!).1.size = dKer then ((ts[i]!).2 : ℂ) * cExp (ts[i]!).1 u else 0).sum) *
          starRingEnd ℂ (((List.range' 0 ts.size 1).map fun j =>
            if (ts[j]!).1.size = dKer then ((ts[j]!).2 : ℂ) * cExp (ts[j]!).1 u else 0).sum) := by
      intro is
      induction is with
      | nil => intro acc0 h0; exact ⟨h0, by simp⟩
      | cons i rest ih =>
        intro acc0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := hinner (ts[i]!).1 (ts[i]!).2 (List.range' 0 ts.size 1) acc0 h0
        have h1_eq : (List.map (fun j =>
            if (ts[i]!).1.size = dKer ∧ (ts[j]!).1.size = dKer then
              (((ts[i]!).2 : ℂ) * cExp (ts[i]!).1 u) * starRingEnd ℂ (((ts[j]!).2 : ℂ) * cExp (ts[j]!).1 u)
            else 0) (List.range' 0 ts.size 1)).sum =
            (if (ts[i]!).1.size = dKer then ((ts[i]!).2 : ℂ) * cExp (ts[i]!).1 u else 0) *
            starRingEnd ℂ (((List.range' 0 ts.size 1).map fun j =>
              if (ts[j]!).1.size = dKer then ((ts[j]!).2 : ℂ) * cExp (ts[j]!).1 u else 0).sum) := by
          have hmul_sum : ∀ (a : ℂ) (xs : List ℂ), a * xs.sum = (xs.map (a * ·)).sum := by
            intro a xs; induction xs with | nil => simp | cons b bs ih => simp [mul_add, ih]
          rw [map_list_sum, hmul_sum, List.map_map, List.map_map]
          congr 1
          apply List.map_congr_left
          intro j _
          dsimp only [Function.comp]
          by_cases hi : (ts[i]!).1.size = dKer <;> by_cases hj : (ts[j]!).1.size = dKer <;> simp [hi, hj]
        have hrec := ih (outerStep acc0 i) h1.1
        refine ⟨hrec.1, ?_⟩
        rw [hrec.2, h1.2, h1_eq]
        ring
    have hrun_build : buildTermAcc ts =
        (List.range' 0 ts.size 1).foldl outerStep (Array.mkEmpty (ts.size * ts.size)) := by
      dsimp only [buildTermAcc]
      have h1 := forIn_range_yield_foldl 0 ts.size (Array.mkEmpty (ts.size * ts.size)) outerStep
      simp only [Nat.sub_zero] at h1
      rw [← h1]
      change (forIn (m := Id) [0 : ts.size] (Array.mkEmpty (ts.size * ts.size)) _).run = _
      congr 1
      apply congrArg (forIn [0 : ts.size] (Array.mkEmpty (ts.size * ts.size)))
      funext i acc
      dsimp only [outerStep]
      have h2 := forIn_range_yield_foldl 0 ts.size acc (innerStep (ts[i]!).1 (ts[i]!).2)
      simp only [Nat.sub_zero] at h2
      rw [← h2]
      change pure (ForInStep.yield (forIn (m := Id) [0 : ts.size] acc _).run) = _
      congr 2
      apply congrArg (forIn [0 : ts.size] acc)
      funext j a
      dsimp only [innerStep]
      rcases ts[i]! with ⟨mi, ci⟩
      rcases ts[j]! with ⟨mj, cj⟩
      split_ifs <;> rfl
    rw [hrun_build]
    have hres := houter (List.range' 0 ts.size 1) (Array.mkEmpty (ts.size * ts.size)) (by simp)
    refine ⟨hres.1, ?_⟩
    set Z : ℂ := ((List.range' 0 ts.size 1).map fun j =>
      if (ts[j]!).1.size = dKer then ((ts[j]!).2 : ℂ) * cExp (ts[j]!).1 u else 0).sum
    refine ⟨‖Z‖ ^ 2, sq_nonneg ‖Z‖, ?_⟩
    rw [hres.2]
    have hnil : evalIntPolyList (Array.mkEmpty (ts.size * ts.size) : Array (Array Int × Int)).toList u = 0 := by
      simp [evalIntPolyList]
    rw [hnil, zero_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- Lemma 1b: `groupSorted w sorted acc0` multiplies `evalIntPolyList sorted` by `w.toReal`.
  have hgroup : ∀ (w : RatQ) (hw : 0 < w.den) (sorted : Array (Array Int × Int))
      (hsz_s : ∀ p ∈ sorted.toList, p.1.size = dKer)
      (acc0 : Array (Array Int × RatQ))
      (hacc0 : ∀ p ∈ acc0.toList, 0 < p.2.den ∧ p.1.size = dKer),
      (∀ p ∈ (groupSorted w sorted acc0).toList, 0 < p.2.den ∧ p.1.size = dKer) ∧
      evalPolyList (groupSorted w sorted acc0).toList u =
        evalPolyList acc0.toList u + (w.toReal : ℂ) * evalIntPolyList sorted.toList u := by
    intro w hw sorted hsz_s acc0 hacc0
    let St := Array (Array Int × RatQ) × Array Int × Int × Bool
    let gStep (st : St) (item : Array Int × Int) : St :=
      let (acc, curFr, curSum, hasCur) := st
      let (fr, v) := item
      if hasCur && curFr == fr then (acc, curFr, curSum + v, hasCur)
      else
        let acc' := if hasCur && curSum != 0 then acc.push (curFr, w.mul (RatQ.ofInt curSum)) else acc
        (acc', fr, v, true)
    have hfold : ∀ (xs : List (Array Int × Int)) (st : St),
        (∀ p ∈ xs, p.1.size = dKer) →
        (∀ p ∈ st.1.toList, 0 < p.2.den ∧ p.1.size = dKer) →
        (st.2.2.2 = true → st.2.1.size = dKer) →
        let st' := xs.foldl gStep st
        (∀ p ∈ st'.1.toList, 0 < p.2.den ∧ p.1.size = dKer) ∧
        (st'.2.2.2 = true → st'.2.1.size = dKer) ∧
        evalPolyList st'.1.toList u +
          (if st'.2.2.2 then ((w.toReal * (st'.2.2.1 : ℝ) : ℝ) : ℂ) * cExp st'.2.1 u else 0) =
        evalPolyList st.1.toList u +
          (if st.2.2.2 then ((w.toReal * (st.2.2.1 : ℝ) : ℝ) : ℂ) * cExp st.2.1 u else 0) +
          (w.toReal : ℂ) * evalIntPolyList xs u := by
      intro xs
      induction xs with
      | nil =>
        intro st _ h1 h2
        exact ⟨h1, h2, by simp [evalIntPolyList_nil]⟩
      | cons item rest ih =>
        intro st hxs h1 h2
        rcases st with ⟨acc, curFr, curSum, hasCur⟩
        rcases item with ⟨fr, v⟩
        have hfr_sz : fr.size = dKer := hxs (fr, v) (List.mem_cons_self ..)
        have hrest_sz : ∀ p ∈ rest, p.1.size = dKer := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
        simp only [List.foldl_cons]
        set st1 := gStep (acc, curFr, curSum, hasCur) (fr, v) with hst1_def
        have hst1 : (∀ p ∈ st1.1.toList, 0 < p.2.den ∧ p.1.size = dKer) ∧
            (st1.2.2.2 = true → st1.2.1.size = dKer) ∧
            evalPolyList st1.1.toList u +
              (if st1.2.2.2 then ((w.toReal * (st1.2.2.1 : ℝ) : ℝ) : ℂ) * cExp st1.2.1 u else 0) =
            evalPolyList acc.toList u +
              (if hasCur then ((w.toReal * (curSum : ℝ) : ℝ) : ℂ) * cExp curFr u else 0) +
              (w.toReal : ℂ) * ((v : ℂ) * cExp fr u) := by
          dsimp only [st1, gStep]
          by_cases hsame : (hasCur && curFr == fr) = true
          · simp only [hsame, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hsame
            obtain ⟨hcur, hfeq⟩ := hsame
            refine ⟨h1, fun _ => by rw [hfeq]; exact hfr_sz, ?_⟩
            simp only [hcur, ↓reduceIte, hfeq]
            push_cast; ring
          · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
            by_cases hflush : (hasCur && curSum != 0) = true
            · simp only [hflush, ↓reduceIte]
              simp only [Bool.and_eq_true, bne_iff_ne] at hflush
              obtain ⟨hcur, _⟩ := hflush
              refine ⟨?_, fun _ => hfr_sz, ?_⟩
              · intro p hp
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · exact h1 p hp
                · exact ⟨RatQ.mul_den_pos _ _, h2 hcur⟩
              · rw [Array.toList_push, evalPolyList_append, evalPolyList_cons, evalPolyList_nil, add_zero,
                    RatQ.mul_toReal hw (by simp [RatQ.ofInt] : 0 < (RatQ.ofInt curSum).den), RatQ.ofInt_toReal]
                simp only [hcur, ↓reduceIte]
                push_cast; ring
            · simp only [hflush, Bool.false_eq_true, ↓reduceIte]
              refine ⟨h1, fun _ => hfr_sz, ?_⟩
              by_cases hcur : hasCur = true
              · have hcs0 : curSum = 0 := by simpa [hcur] using hflush
                simp only [hcur, ↓reduceIte, hcs0, Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
                push_cast; ring
              · have hcurf : hasCur = false := Bool.eq_false_iff.mpr hcur
                simp only [hcurf, Bool.false_eq_true, ↓reduceIte, add_zero]
                push_cast; ring
        have hrec := ih st1 hrest_sz hst1.1 hst1.2.1
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        calc evalPolyList (rest.foldl gStep st1).1.toList u +
                (if (rest.foldl gStep st1).2.2.2 then
                  ((w.toReal * ((rest.foldl gStep st1).2.2.1 : ℝ) : ℝ) : ℂ) *
                    cExp (rest.foldl gStep st1).2.1 u else 0)
            = evalPolyList st1.1.toList u +
                (if st1.2.2.2 then ((w.toReal * (st1.2.2.1 : ℝ) : ℝ) : ℂ) * cExp st1.2.1 u else 0) +
                (w.toReal : ℂ) * evalIntPolyList rest u := hrec.2.2
          _ = evalPolyList acc.toList u +
                (if hasCur then ((w.toReal * (curSum : ℝ) : ℝ) : ℂ) * cExp curFr u else 0) +
                (w.toReal : ℂ) * ((v : ℂ) * cExp fr u) +
                (w.toReal : ℂ) * evalIntPolyList rest u := by rw [hst1.2.2]
          _ = evalPolyList acc.toList u +
                (if hasCur then ((w.toReal * (curSum : ℝ) : ℝ) : ℂ) * cExp curFr u else 0) +
                (w.toReal : ℂ) * evalIntPolyList ((fr, v) :: rest) u := by
              rw [evalIntPolyList_cons]; ring
    have hrun_grp : groupSorted w sorted acc0 =
        let stFin := sorted.toList.foldl gStep (acc0, #[], 0, false)
        if stFin.2.2.2 && stFin.2.2.1 != 0 then
          stFin.1.push (stFin.2.1, w.mul (RatQ.ofInt stFin.2.2.1))
        else stFin.1 := by
      dsimp only [groupSorted]
      have hloop : (forIn (m := Id) sorted (acc0, (#[] : Array Int), (0 : Int), false) fun x st =>
          let (acc, curFr, curSum, hasCur) := st
          let (fr, v) := x
          if hasCur && curFr == fr then pure (ForInStep.yield (acc, curFr, curSum + v, hasCur))
          else
            let acc' := if hasCur && curSum != 0 then acc.push (curFr, w.mul (RatQ.ofInt curSum)) else acc
            pure (ForInStep.yield (acc', fr, v, true))).run =
          sorted.toList.foldl gStep (acc0, #[], 0, false) := by
        rw [← forIn_array_yield_foldl sorted (acc0, #[], 0, false) gStep]
        congr 1
        apply congrArg (forIn sorted (acc0, #[], 0, false))
        funext x st
        rcases st with ⟨acc, curFr, curSum, hasCur⟩
        rcases x with ⟨fr, v⟩
        dsimp only [gStep]
        split_ifs <;> rfl
      -- Connect `Id.run do` mut tuple to `hloop`
      have hdo : (Id.run do
          let mut acc := acc0
          let mut curFr : Array Int := #[]
          let mut curSum : Int := 0
          let mut hasCur := false
          for (fr, v) in sorted do
            if hasCur && curFr == fr then
              curSum := curSum + v
            else
              if hasCur && curSum != 0 then
                acc := acc.push (curFr, w.mul (RatQ.ofInt curSum))
              curFr := fr
              curSum := v
              hasCur := true
          return (acc, curFr, curSum, hasCur)) =
          sorted.toList.foldl gStep (acc0, #[], 0, false) := by
        rw [← hloop]
        change (forIn (m := Id) sorted (acc0, #[], 0, false) _).run = _
        congr 1
        apply congrArg (forIn sorted (acc0, #[], 0, false))
        funext x st
        rcases st with ⟨acc, curFr, curSum, hasCur⟩
        rcases x with ⟨fr, v⟩
        dsimp only
        split_ifs <;> rfl
      simp only [← hdo, Id.run, pure, bind]
    rw [hrun_grp]
    have hfin := hfold sorted.toList (acc0, #[], 0, false) hsz_s hacc0 (by simp)
    set stFin := sorted.toList.foldl gStep (acc0, #[], 0, false)
    by_cases hflush : (stFin.2.2.2 && stFin.2.2.1 != 0) = true
    · simp only [hflush, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne] at hflush
      obtain ⟨hcur, _⟩ := hflush
      refine ⟨?_, ?_⟩
      · intro p hp
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hfin.1 p hp
        · exact ⟨RatQ.mul_den_pos _ _, hfin.2.1 hcur⟩
      · rw [Array.toList_push, evalPolyList_append, evalPolyList_cons, evalPolyList_nil, add_zero,
            RatQ.mul_toReal hw (by simp [RatQ.ofInt] : 0 < (RatQ.ofInt stFin.2.2.1).den), RatQ.ofInt_toReal]
        have hEq := hfin.2.2
        simp only [hcur, ↓reduceIte, Bool.false_eq_true, add_zero] at hEq
        simpa [Complex.ofReal_mul] using hEq
    · simp only [hflush, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hfin.1, ?_⟩
      have hEq := hfin.2.2
      by_cases hcur : stFin.2.2.2 = true
      · have hcs0 : stFin.2.2.1 = 0 := by simpa [hcur] using hflush
        simp only [hcur, ↓reduceIte, hcs0, Int.cast_zero, mul_zero, Complex.ofReal_zero,
          zero_mul, add_zero, Bool.false_eq_true] at hEq
        exact hEq
      · have hcurf : stFin.2.2.2 = false := Bool.eq_false_iff.mpr hcur
        simp only [hcurf, Bool.false_eq_true, ↓reduceIte, add_zero] at hEq
        exact hEq
  -- Step 2: Outer loop over `sos` + final `normalizePoly`.
  let outerSOS (acc : Array (Array Int × RatQ)) (st : SOSTermQ) : Array (Array Int × RatQ) :=
    let w := st.weight
    if w.num != 0 then
      let termAcc := buildTermAcc st.terms
      let sorted := (termAcc.toList.mergeSort (fun a b => !vecLtI b.1 a.1)).toArray
      groupSorted w sorted acc
    else acc
  have houterSOS : ∀ (xs : List SOSTermQ) (acc0 : Array (Array Int × RatQ)),
      (∀ st ∈ xs, 0 < st.weight.den ∧ 0 ≤ st.weight.toReal) →
      (∀ p ∈ acc0.toList, 0 < p.2.den ∧ p.1.size = dKer) →
      let out := xs.foldl outerSOS acc0
      (∀ p ∈ out.toList, 0 < p.2.den ∧ p.1.size = dKer) ∧
      ∃ r : ℝ, 0 ≤ r ∧ evalPolyList out.toList u = evalPolyList acc0.toList u + (r : ℂ) := by
    intro xs
    induction xs with
    | nil => intro acc0 _ h0; exact ⟨h0, 0, le_refl 0, by simp⟩
    | cons st rest ih =>
      intro acc0 hxs h0
      have hst := hxs st (List.mem_cons_self ..)
      have hrest : ∀ s ∈ rest, 0 < s.weight.den ∧ 0 ≤ s.weight.toReal :=
        fun s hs => hxs s (List.mem_cons_of_mem _ hs)
      simp only [List.foldl_cons]
      set acc1 := outerSOS acc0 st
      have h1 : (∀ p ∈ acc1.toList, 0 < p.2.den ∧ p.1.size = dKer) ∧
          ∃ r1 : ℝ, 0 ≤ r1 ∧ evalPolyList acc1.toList u = evalPolyList acc0.toList u + (r1 : ℂ) := by
        dsimp only [acc1, outerSOS]
        by_cases hnz : st.weight.num != 0
        · simp only [hnz, ↓reduceIte]
          have ⟨hsz_ta, r0, hr0_nn, hr0_eq⟩ := hbuild st.terms
          set sorted := ((buildTermAcc st.terms).toList.mergeSort (fun a b => !vecLtI b.1 a.1)).toArray
          have hperm : sorted.toList.Perm (buildTermAcc st.terms).toList := by
            simpa [sorted] using List.mergeSort_perm (buildTermAcc st.terms).toList (fun a b => !vecLtI b.1 a.1)
          have hsz_s : ∀ p ∈ sorted.toList, p.1.size = dKer := fun p hp => hsz_ta p (hperm.subset hp)
          have ⟨hgrp_p, hgrp_ev⟩ := hgroup st.weight hst.1 sorted hsz_s acc0 h0
          refine ⟨hgrp_p, st.weight.toReal * r0, mul_nonneg hst.2 hr0_nn, ?_⟩
          rw [hgrp_ev, evalIntPolyList_perm hperm u, hr0_eq, Complex.ofReal_mul]
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          exact ⟨h0, 0, le_refl 0, by simp⟩
      obtain ⟨h1_p, r1, hr1_nn, hr1_eq⟩ := h1
      obtain ⟨h2_p, r2, hr2_nn, hr2_eq⟩ := ih acc1 hrest h1_p
      refine ⟨h2_p, r1 + r2, add_nonneg hr1_nn hr2_nn, ?_⟩
      rw [hr2_eq, hr1_eq, Complex.ofReal_add]
      ring
  have hrun_all : (Id.run do
      let mut acc : Array (Array Int × RatQ) := #[]
      for st in sos do
        let w := st.weight
        if w.num != 0 then
          let ts := st.terms
          let mut termAcc : Array (Array Int × Int) := Array.mkEmpty (ts.size * ts.size)
          for i in [0 : ts.size] do
            let (mi, ci) := ts[i]!
            for j in [0 : ts.size] do
              let (mj, cj) := ts[j]!
              if mi.size == dKer && mj.size == dKer then
                let prod := ci * cj
                if prod != 0 then
                  termAcc := termAcc.push (vecSubI mi mj, prod)
          let sorted := (termAcc.toList.mergeSort (fun a b => !vecLtI b.1 a.1)).toArray
          let mut curFr : Array Int := #[]
          let mut curSum : Int := 0
          let mut hasCur := false
          for (fr, v) in sorted do
            if hasCur && curFr == fr then
              curSum := curSum + v
            else
              if hasCur && curSum != 0 then
                acc := acc.push (curFr, w.mul (RatQ.ofInt curSum))
              curFr := fr
              curSum := v
              hasCur := true
          if hasCur && curSum != 0 then
            acc := acc.push (curFr, w.mul (RatQ.ofInt curSum))
      return normalizePoly acc) = normalizePoly (sos.toList.foldl outerSOS #[]) := by
    have hloop : (Id.run do
        let mut acc : Array (Array Int × RatQ) := #[]
        for st in sos do
          acc := outerSOS acc st
        return acc) = sos.toList.foldl outerSOS #[] :=
      forIn_array_yield_foldl sos #[] outerSOS
    rw [← hloop]
    simp only [Id.run, pure, bind]
    apply congrArg normalizePoly
    apply congrArg (forIn sos #[])
    funext st acc
    dsimp only [outerSOS, buildTermAcc, groupSorted]
    by_cases hw : (st.weight.num != 0) = true
    · simp only [hw, ↓reduceIte]
      dsimp only [Id.run, pure, bind]
      split_ifs <;> rfl
    · simp [hw]
  rw [hrun_all]
  obtain ⟨hraw_p, r, hr_nn, hr_eq⟩ := houterSOS sos.toList #[] hsos (by simp)
  have ⟨hnorm_den, hnorm_fr, hnorm_ev⟩ :=
    normalizePoly_eval_and_den (sos.toList.foldl outerSOS #[]) (fun p hp => (hraw_p p hp).1) u
  refine ⟨fun p hp => ⟨hnorm_den p hp, ?_⟩, r, hr_nn, ?_⟩
  · obtain ⟨q, hq, hEq⟩ := hnorm_fr p hp
    rw [hEq]
    exact (hraw_p q hq).2
  · rw [hnorm_ev, hr_eq]
    simp [evalPolyList_nil]

/-- Soundness of `mulCosSubYCut`: multiplies `evalPolyList poly u` by `cos(2π (ki · u)) - yCut`. -/
lemma mulCosSubYCut_eval {dKer : Nat} (ki : Array Int) (hki : ki.size = dKer)
    (yCut : RatQ) (hyCut : 0 < yCut.den)
    (poly : Array (Array Int × RatQ))
    (hpoly : ∀ p ∈ poly.toList, 0 < p.2.den ∧ p.1.size = dKer)
    (u : Fin dKer → ℝ) :
    (∀ p ∈ (mulCosSubYCut ki yCut poly).toList, 0 < p.2.den) ∧
    evalPolyList (mulCosSubYCut ki yCut poly).toList u =
      ((Real.cos (2 * Real.pi * freqDot ki u) - yCut.toReal : ℝ) : ℂ) * evalPolyList poly.toList u := by
  unfold mulCosSubYCut
  let half : RatQ := ⟨1, 2⟩
  let negY := yCut.neg
  let mStep (acc : Array (Array Int × RatQ)) (item : Array Int × RatQ) : Array (Array Int × RatQ) :=
    let (fr, c) := item
    let ch := c.mul half
    ((acc.push (vecAddI fr ki, ch)).push (vecSubI fr ki, ch)).push (fr, c.mul negY)
  have hfold : ∀ (xs : List (Array Int × RatQ)) (acc0 : Array (Array Int × RatQ)),
      (∀ p ∈ xs, 0 < p.2.den ∧ p.1.size = dKer) →
      (∀ p ∈ acc0.toList, 0 < p.2.den) →
      let out := xs.foldl mStep acc0
      (∀ p ∈ out.toList, 0 < p.2.den) ∧
      evalPolyList out.toList u = evalPolyList acc0.toList u +
        ((Real.cos (2 * Real.pi * freqDot ki u) - yCut.toReal : ℝ) : ℂ) * evalPolyList xs u := by
    intro xs
    induction xs with
    | nil => intro acc0 _ h0; exact ⟨h0, by simp [evalPolyList_nil]⟩
    | cons item rest ih =>
      intro acc0 hxs h0
      rcases item with ⟨fr, c⟩
      have hc := hxs (fr, c) (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, 0 < p.2.den ∧ p.1.size = dKer :=
        fun p hp => hxs p (List.mem_cons_of_mem _ hp)
      simp only [List.foldl_cons]
      have h1_den : ∀ p ∈ (mStep acc0 (fr, c)).toList, 0 < p.2.den := by
        intro p hp
        dsimp only [mStep] at hp
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with ((hp | rfl) | rfl) | rfl
        · exact h0 p hp
        · exact RatQ.mul_den_pos _ _
        · exact RatQ.mul_den_pos _ _
        · exact RatQ.mul_den_pos _ _
      have h1_ev : evalPolyList (mStep acc0 (fr, c)).toList u = evalPolyList acc0.toList u +
          ((Real.cos (2 * Real.pi * freqDot ki u) - yCut.toReal : ℝ) : ℂ) * ((c.toReal : ℂ) * cExp fr u) := by
        dsimp only [mStep]
        simp only [Array.toList_push, evalPolyList_append, evalPolyList_cons, evalPolyList_nil, add_zero]
        have hhalf_den : 0 < half.den := by decide
        have hhalf_r : half.toReal = 1 / 2 := by simp [half, RatQ.toReal]
        have hnegY_den : 0 < negY.den := hyCut
        have hnegY_r : negY.toReal = -yCut.toReal := RatQ.neg_toReal yCut
        rw [RatQ.mul_toReal hc.1 hhalf_den, hhalf_r, RatQ.mul_toReal hc.1 hnegY_den, hnegY_r]
        have hcos := cExp_add_sub_eq_cos hc.2 hki u
        calc evalPolyList acc0.toList u +
              ((c.toReal * (1 / 2) : ℝ) : ℂ) * cExp (vecAddI fr ki) u +
              ((c.toReal * (1 / 2) : ℝ) : ℂ) * cExp (vecSubI fr ki) u +
              ((c.toReal * -yCut.toReal : ℝ) : ℂ) * cExp fr u
            = evalPolyList acc0.toList u +
              (c.toReal : ℂ) * (((1 / 2 : ℝ) : ℂ) * cExp (vecAddI fr ki) u +
                ((1 / 2 : ℝ) : ℂ) * cExp (vecSubI fr ki) u) -
              (yCut.toReal : ℂ) * ((c.toReal : ℂ) * cExp fr u) := by push_cast; ring
          _ = evalPolyList acc0.toList u +
              (c.toReal : ℂ) * ((Real.cos (2 * Real.pi * freqDot ki u) : ℂ) * cExp fr u) -
              (yCut.toReal : ℂ) * ((c.toReal : ℂ) * cExp fr u) := by rw [hcos]
          _ = evalPolyList acc0.toList u +
              ((Real.cos (2 * Real.pi * freqDot ki u) - yCut.toReal : ℝ) : ℂ) *
                ((c.toReal : ℂ) * cExp fr u) := by push_cast; ring
      have hrec := ih (mStep acc0 (fr, c)) hrest h1_den
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, h1_ev, evalPolyList_cons]
      ring
  have hrun : (Id.run do
      let mut acc : Array (Array Int × RatQ) := Array.mkEmpty (poly.size * 3)
      for (fr, c) in poly do
        let ch := c.mul half
        acc := acc.push (vecAddI fr ki, ch)
        acc := acc.push (vecSubI fr ki, ch)
        acc := acc.push (fr, c.mul negY)
      return normalizePoly acc) =
      normalizePoly (poly.toList.foldl mStep (Array.mkEmpty (poly.size * 3))) := by
    have hloop := forIn_array_yield_foldl poly (Array.mkEmpty (poly.size * 3)) mStep
    rw [← hloop]
    congr 1
  rw [hrun]
  have hres := hfold poly.toList (Array.mkEmpty (poly.size * 3)) hpoly (by simp)
  have ⟨hnd, _, hnev⟩ := normalizePoly_eval_and_den _ hres.1 u
  refine ⟨hnd, ?_⟩
  rw [hnev, hres.2]
  simp [evalPolyList_nil]

/-! ### Linear-Algebra Bridge: `checkKerFullRank` + `verifyOrbitMatch` -/

/-- Exact integer sum of a `for k in [0 : m] do s := s + f k` loop equals `∑ k : Fin m, f k`. -/
lemma forIn_range_sum_int (m : Nat) (f : Nat → Int) :
    (Id.run do
      let mut s : Int := 0
      for k in [0 : m] do
        s := s + f k
      return s) = ∑ k : Fin m, f k.1 := by
  have hfold : (Id.run do
      let mut s : Int := 0
      for k in [0 : m] do
        s := s + f k
      return s) = (List.range' 0 m 1).foldl (fun s k => s + f k) 0 :=
    forIn_range_yield_foldl 0 m 0 (fun s k => s + f k)
  rw [hfold]
  suffices hgen : ∀ (n : Nat) (s0 : Int),
      (List.range' 0 n 1).foldl (fun s k => s + f k) s0 = s0 + ∑ k : Fin n, f k.1 by
    simpa using hgen m 0
  intro n
  induction n with
  | zero => intro s0; simp
  | succ n ih =>
    intro s0
    rw [List.range'_concat, List.foldl_append, ih s0, List.foldl_cons, List.foldl_nil,
        Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.zero_add, one_mul]
    ring

/-- Unfolded `forIn` form of `forIn_range_sum_int` (matches `do` blocks after `simp only [Id.run, pure, bind]`). -/
lemma forIn_range_sum_int_raw (m : Nat) (f : Nat → Int) :
    ((forIn (m := Id) [0 : m] (0 : Int) fun k s => ForInStep.yield (s + f k)) : Int) =
      ∑ k : Fin m, f k.1 :=
  forIn_range_sum_int m f

/-- If `checkKerFullRank a dKer ker kPivots kAInv kDet = true`, then the `dKer` rows of `ker`
have size `a` and are linearly independent over `ℚ`. -/
lemma checkKerFullRank_linearIndependent {a dKer : Nat} {ker : Array (Array Int)}
    {kPivots : Array Nat} {kAInv : Array (Array Int)} {kDet : Int}
    (hchk : checkKerFullRank a dKer ker kPivots kAInv kDet = true) :
    ker.size = dKer ∧ (∀ d < dKer, ker[d]!.size = a) ∧
    LinearIndependent ℚ (fun d : Fin dKer => (fun c : Fin a => ((ker[d.1]!)[c.1]! : ℚ))) := by
  unfold checkKerFullRank at hchk
  by_cases h0 : (ker.size != dKer || kPivots.size != dKer || kAInv.size != dKer || kDet <= 0) = true
  · simp [h0] at hchk
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff, not_le] at h0
  obtain ⟨⟨⟨hker_sz, hpiv_sz⟩, hainv_sz⟩, hkDet_pos⟩ := h0
  simp only [Id.run, pure, bind] at hchk
  -- Loop 1: row sizes
  have h1 := forIn_range_early_dispatch 0 dKer
    (fun d =>
      if (ker[d]!.size != a || kAInv[d]!.size != dKer) = true then ForInStep.done (some false, ())
      else ForInStep.yield (none, ()))
    (fun d => ker[d]!.size = a)
    (fun d _ _ => by
      by_cases hb : (ker[d]!.size != a || kAInv[d]!.size != dKer) = true
      · exact Or.inr (by simp [hb])
      · refine Or.inl ⟨by simp [hb], ?_⟩
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hb
        exact hb.1)
  dsimp only at h1
  rcases h1 with ⟨hres1, hker_row_sz⟩ | hres1
  · rw [hres1] at hchk
    -- Loop 2: pivot column bounds
    have h2 := forIn_range_early_dispatch 0 dKer
      (fun j =>
        if kPivots[j]! ≥ a then ForInStep.done (some false, ())
        else ForInStep.yield (none, ()))
      (fun j => kPivots[j]! < a)
      (fun j _ _ => by
        by_cases hb : kPivots[j]! ≥ a
        · exact Or.inr (by simp [hb])
        · exact Or.inl ⟨by simp [hb], Nat.lt_of_not_ge hb⟩)
    dsimp only at h2
    rcases h2 with ⟨hres2, hpiv_lt⟩ | hres2
    · rw [hres2] at hchk
      -- Loop 3: matrix inverse check `kAInv * ker[:, kPivots] = kDet * I`
      have h3 := forIn_range2_early_dispatch dKer dKer
        (fun i j =>
          let s : Int := forIn (m := Id) [0 : dKer] (0 : Int) fun k s =>
            ForInStep.yield (s + (kAInv[i]!)[k]! * (ker[k]!)[kPivots[j]!]!)
          if (s != if (i == j) = true then kDet else 0) = true then
            ForInStep.done (some false, ())
          else ForInStep.yield (none, ()))
        (fun i j =>
          ∑ k : Fin dKer, (kAInv[i]!)[k.1]! * (ker[k.1]!)[kPivots[j]!]! = if i = j then kDet else 0)
        (fun i _ j _ => by
          let s : Int := forIn (m := Id) [0 : dKer] (0 : Int) fun k s =>
            ForInStep.yield (s + (kAInv[i]!)[k]! * (ker[k]!)[kPivots[j]!]!)
          by_cases hb : (s != if (i == j) = true then kDet else 0) = true
          · exact Or.inr (by dsimp only; exact ite_eq_left_of_eq_true _ _ (eq_true hb))
          · refine Or.inl ⟨by dsimp only; exact ite_eq_right_of_eq_false _ _ (eq_false hb), ?_⟩
            have hs_eq : s = if (i == j) = true then kDet else 0 := by
              simpa only [bne_iff_ne, not_not] using hb
            have hs_sum : s = ∑ k : Fin dKer, (kAInv[i]!)[k.1]! * (ker[k.1]!)[kPivots[j]!]! :=
              forIn_range_sum_int_raw dKer (fun k => (kAInv[i]!)[k]! * (ker[k]!)[kPivots[j]!]!)
            rw [← hs_sum, hs_eq]
            simp [beq_iff_eq])
      dsimp only at h3
      rcases h3 with ⟨hres3, hmul⟩ | hres3
      · refine ⟨hker_sz, fun d hd => hker_row_sz d (Nat.zero_le d) hd, ?_⟩
        -- Define `dKer × dKer` matrices `A` (`kAInv / kDet`) and `B` (`ker[:, kPivots]`) over `ℚ`.
        let A : Matrix (Fin dKer) (Fin dKer) ℚ := fun i k => ((kAInv[i.1]!)[k.1]! : ℚ) / (kDet : ℚ)
        let B : Matrix (Fin dKer) (Fin dKer) ℚ := fun k j => ((ker[k.1]!)[kPivots[j.1]!]! : ℚ)
        have hkDetQ_ne : (kDet : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hkDet_pos)
        have hAB : A * B = 1 := by
          ext i j
          simp only [Matrix.one_apply, A, B]
          have hZ : (∑ k : Fin dKer, (kAInv[i.1]!)[k.1]! * (ker[k.1]!)[kPivots[j.1]!]!) =
              if i = j then kDet else 0 := by
            simpa [Fin.ext_iff] using hmul i.1 i.2 j.1 j.2
          have hQ : (∑ k : Fin dKer, ((kAInv[i.1]!)[k.1]! : ℚ) * ((ker[k.1]!)[kPivots[j.1]!]! : ℚ)) =
              if i = j then (kDet : ℚ) else 0 := by
            exact_mod_cast hZ
          calc (∑ k : Fin dKer, ((kAInv[i.1]!)[k.1]! : ℚ) / (kDet : ℚ) * ((ker[k.1]!)[kPivots[j.1]!]! : ℚ))
              = (∑ k : Fin dKer, ((kAInv[i.1]!)[k.1]! : ℚ) * ((ker[k.1]!)[kPivots[j.1]!]! : ℚ)) / (kDet : ℚ) := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = (if i = j then (kDet : ℚ) else 0) / (kDet : ℚ) := by rw [hQ]
            _ = if i = j then 1 else 0 := by split_ifs <;> simp [hkDetQ_ne]
        have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hBmul : ∀ j : Fin dKer, ∑ k : Fin dKer, g k * B k j = 0 := by
          intro j
          have hcj := congrFun hg ⟨kPivots[j.1]!, hpiv_lt j.1 (Nat.zero_le j.1) j.2⟩
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B] using hcj
        calc g i = ∑ k : Fin dKer, g k * (1 : Matrix (Fin dKer) (Fin dKer) ℚ) k i := by
              simp [Matrix.one_apply]
          _ = ∑ k : Fin dKer, g k * (B * A) k i := by rw [hBA]
          _ = ∑ k : Fin dKer, g k * ∑ j : Fin dKer, B k j * A j i := by simp [Matrix.mul_apply]
          _ = ∑ j : Fin dKer, (∑ k : Fin dKer, g k * B k j) * A j i := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ = 0 := by simp [hBmul]
      · rw [hres3] at hchk; cases hchk
    · rw [hres2] at hchk; cases hchk
  · rw [hres1] at hchk; cases hchk

/-- Clean bundled statement of `verifyOrbitMatch` soundness. -/
lemma verifyOrbitMatch_spec {rows : Array BitRow} {r a : Nat} {ker : Array (Array Int)}
    {perm : Array Nat} {signs : Array Int}
    (hvm : verifyOrbitMatch rows r a ker perm signs = true) :
    ∃ (σ : Equiv.Perm (Fin a)) (sg : Fin a → ℤ),
      (∀ c : Fin a, (σ c).1 = perm[c.1]!) ∧
      (∀ c : Fin a, sg c = signs[c.1]! ∧ (sg c = 1 ∨ sg c = -1)) ∧
      0 < ker.size ∧
      (∀ k : Fin r, ∀ d : Fin ker.size,
        ∑ c : Fin a, ((rows[k.1]!.entry c.1).toInt : ℚ) * ((sg c : ℚ) * ((ker[d.1]!)[(σ c).1]! : ℚ)) = 0) := by
  unfold verifyOrbitMatch at hvm
  by_cases h0 : (perm.size != a || signs.size != a || ker.size == 0) = true
  · simp [h0] at hvm
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hvm
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, not_ne_iff] at h0
  obtain ⟨⟨hperm_sz, hsigns_sz⟩, hker_nz⟩ := h0
  have hker_pos : 0 < ker.size := Nat.pos_of_ne_zero hker_nz
  simp only [Id.run, pure, bind] at hvm
  -- Loop 1: track `seen` invariant across `c ∈ [0 : a]`!
  let Inv1 (pref : List Nat) (seen : Array Bool) : Prop :=
    seen.size = a ∧
    (∀ c ∈ pref, perm[c]! < a ∧ (signs[c]! = 1 ∨ signs[c]! = -1)) ∧
    (∀ x < a, seen[x]! = true ↔ ∃ c ∈ pref, perm[c]! = x) ∧
    (∀ c1 ∈ pref, ∀ c2 ∈ pref, perm[c1]! = perm[c2]! → c1 = c2)
  have h1 := forIn_range_early_inv_dispatch 0 a (Array.replicate a false)
    (fun c seen =>
      if (decide (perm[c]! ≥ a) || seen[perm[c]!]!) = true then ForInStep.done (some false, seen)
      else
        if (signs[c]! != 1 && signs[c]! != -1) = true then ForInStep.done (some false, seen.set! perm[c]! true)
        else ForInStep.yield (none, seen.set! perm[c]! true))
    Inv1
    ⟨by simp, fun _ hc => (List.not_mem_nil hc).elim,
      fun x hx => by simp [getElem!_pos (Array.replicate a false) x (by simpa using hx)],
      fun _ hc => (List.not_mem_nil hc).elim⟩
    (fun pref c seen ⟨hsz, hok, hseen, hinj⟩ => by
      by_cases hb1 : (decide (perm[c]! ≥ a) || seen[perm[c]!]!) = true
      · exact Or.inr ⟨seen, by simp [hb1]⟩
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hb1
        obtain ⟨hp_lt, hnot_seen⟩ := hb1
        have hnot_mem : ∀ c' ∈ pref, perm[c']! ≠ perm[c]! := fun c' hc' hEq =>
          hnot_seen ((hseen perm[c]! hp_lt).mpr ⟨c', hc', hEq⟩)
        have hb1f : (decide (perm[c]! ≥ a) || seen[perm[c]!]!) = false := by
          simp [Nat.not_le.mpr hp_lt, Bool.eq_false_iff.mpr hnot_seen]
        by_cases hb2 : (signs[c]! != 1 && signs[c]! != -1) = true
        · exact Or.inr ⟨seen.set! perm[c]! true, by simp [hb1f, hb2]⟩
        · have hsg : signs[c]! = 1 ∨ signs[c]! = -1 := by
            simp only [Bool.and_eq_true, bne_iff_ne, not_and, not_not] at hb2
            by_cases h1s : signs[c]! = 1
            · exact Or.inl h1s
            · exact Or.inr (hb2 h1s)
          refine Or.inl ⟨seen.set! perm[c]! true, by simp [hb1f, hb2], ?_⟩
          refine ⟨by simp [hsz], ?_, ?_, ?_⟩
          · intro c' hc'
            rw [List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hc' | rfl
            · exact hok c' hc'
            · exact ⟨hp_lt, hsg⟩
          · intro x hx
            have hx_seen : x < seen.size := by omega
            have hx_s : x < (seen.setIfInBounds perm[c]! true).size := by simp [hsz, hx]
            rw [Array.set!_eq_setIfInBounds, getElem!_pos _ x hx_s, Array.getElem_setIfInBounds]
            · split_ifs with hxp
              · subst hxp
                simp only [true_iff]
                exact ⟨c, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
              · rw [← getElem!_pos seen x hx_seen, hseen x hx]
                constructor
                · rintro ⟨c', hc', hEq⟩; exact ⟨c', List.mem_append_left _ hc', hEq⟩
                · rintro ⟨c', hc', hEq⟩
                  rw [List.mem_append, List.mem_singleton] at hc'
                  rcases hc' with hc' | rfl
                  · exact ⟨c', hc', hEq⟩
                  · exact (hxp hEq).elim
            · exact hx_seen
          · intro c1 hc1 c2 hc2 hEq
            rw [List.mem_append, List.mem_singleton] at hc1 hc2
            rcases hc1 with hc1 | rfl <;> rcases hc2 with hc2 | rfl
            · exact hinj c1 hc1 c2 hc2 hEq
            · exact (hnot_mem c1 hc1 hEq).elim
            · exact (hnot_mem c2 hc2 hEq.symm).elim
            · rfl)
  dsimp only at h1
  rcases h1 with ⟨hres1, hInvFin⟩ | hres1
  · rw [hres1] at hvm
    obtain ⟨_, hok_all, _, hinj_all⟩ := hInvFin
    have hmem_a : ∀ c : Fin a, c.1 ∈ List.range' 0 (a - 0) 1 := fun c => by rw [List.mem_range'_1]; omega
    let fPerm : Fin a → Fin a := fun c => ⟨perm[c.1]!, (hok_all c.1 (hmem_a c)).1⟩
    have hfPerm_inj : Function.Injective fPerm := by
      intro c1 c2 hEq
      have hval : perm[c1.1]! = perm[c2.1]! := congrArg Fin.val hEq
      exact Fin.ext (hinj_all c1.1 (hmem_a c1) c2.1 (hmem_a c2) hval)
    let σ : Equiv.Perm (Fin a) := Equiv.ofBijective fPerm (Finite.injective_iff_bijective.mp hfPerm_inj)
    let sg : Fin a → ℤ := fun c => signs[c.1]!
    -- Loop 2: orthogonality!
    have h2 := forIn_range2_early_dispatch r ker.size
      (fun k d =>
        if (ker[d]!.size != a) = true then ForInStep.done (some false, ())
        else
          let s : Int := forIn (m := Id) [0 : a] (0 : Int) fun c sum =>
            if ((rows[k]!.entry c).toInt != 0) = true then
              ForInStep.yield (sum + (rows[k]!.entry c).toInt * signs[c]! * (ker[d]!)[perm[c]!]!)
            else ForInStep.yield sum
          if (s != 0) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ()))
      (fun k d =>
        ∑ c : Fin a, (rows[k]!.entry c.1).toInt * (signs[c.1]! * (ker[d]!)[perm[c.1]!]!) = 0)
      (fun k _ d _ => by
        by_cases hsz : (ker[d]!.size != a) = true
        · exact Or.inr (by simp [hsz])
        · let s : Int := forIn (m := Id) [0 : a] (0 : Int) fun c sum =>
            if ((rows[k]!.entry c).toInt != 0) = true then
              ForInStep.yield (sum + (rows[k]!.entry c).toInt * signs[c]! * (ker[d]!)[perm[c]!]!)
            else ForInStep.yield sum
          by_cases hne : (s != 0) = true
          · refine Or.inr ?_
            simp only [hsz, Bool.false_eq_true, ↓reduceIte]
            exact ite_eq_left_of_eq_true _ _ (eq_true hne)
          · refine Or.inl ⟨?_, ?_⟩
            · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
              exact ite_eq_right_of_eq_false _ _ (eq_false hne)
            · have hs0 : s = 0 := by simpa only [bne_iff_ne, not_not] using hne
              have hsum_eq : s =
                  ∑ c : Fin a, (rows[k]!.entry c.1).toInt * (signs[c.1]! * (ker[d]!)[perm[c.1]!]!) := by
                dsimp only [s]
                rw [← forIn_range_sum_int_raw a (fun c => (rows[k]!.entry c).toInt * (signs[c]! * (ker[d]!)[perm[c]!]!))]
                apply congrArg (forIn [0 : a] (0 : Int))
                funext c sum
                by_cases h0c : (rows[k]!.entry c).toInt = 0
                · simp [h0c]
                · have hb : ((rows[k]!.entry c).toInt != 0) = true := by simp [h0c]
                  simp only [hb, ↓reduceIte]
                  congr 1; ring
              rw [← hsum_eq]
              exact hs0)
    dsimp only at h2
    rcases h2 with ⟨_, horth⟩ | hres2
    · refine ⟨σ, sg, fun c => rfl, fun c => ⟨rfl, (hok_all c.1 (hmem_a c)).2⟩, hker_pos, ?_⟩
      intro k d
      have hkd : ∑ c : Fin a, (rows[k.1]!.entry c.1).toInt * (sg c * (ker[d.1]!)[(σ c).1]!) = 0 :=
        horth k.1 k.2 d.1 d.2
      exact_mod_cast hkd
    · rw [hres2] at hvm; cases hvm
  · rw [hres1] at hvm; cases hvm

/-- Rank-nullity orthogonality duality in `Fin a → ℚ`: if `H : Fin r → Fin a → ℚ` and
`K' : Fin dKer → Fin a → ℚ` are linearly independent with `r + dKer = a` and mutually orthogonal,
then `span K' = ker (mulVec H)` and `span H = ker (mulVec K')`. -/
lemma orthogonal_span_eq_ker {a r dKer : Nat} (hdim : r + dKer = a)
    {H : Fin r → Fin a → ℚ} {K' : Fin dKer → Fin a → ℚ}
    (hH : LinearIndependent ℚ H) (hK : LinearIndependent ℚ K')
    (horth : ∀ k : Fin r, ∀ d : Fin dKer, ∑ c : Fin a, H k c * K' d c = 0) :
    (∀ x : Fin a → ℚ, (∀ k : Fin r, ∑ c : Fin a, H k c * x c = 0) ↔
      ∃ w : Fin dKer → ℚ, ∀ c : Fin a, x c = ∑ d : Fin dKer, w d * K' d c) ∧
    (∀ y : Fin a → ℚ, (∀ d : Fin dKer, ∑ c : Fin a, y c * K' d c = 0) ↔
      y ∈ Submodule.span ℚ (Set.range H)) := by
  -- Helper: linear map `x ↦ (fun i => ∑ c, M i c * x c)` is surjective whenever rows of `M` are LI!
  have hsurj : ∀ {m : Nat} (M : Matrix (Fin m) (Fin a) ℚ), LinearIndependent ℚ (fun i => M i) →
      Function.Surjective (Matrix.mulVecLin M) := by
    intro m M hM
    let G : Matrix (Fin m) (Fin m) ℚ := M * Mᵀ
    have hG_inj : Function.Injective (Matrix.mulVecLin G) := by
      rw [injective_iff_map_eq_zero]
      intro α hα
      have hdot : α ⬝ᵥ G.mulVec α = 0 := by
        change α ⬝ᵥ (Matrix.mulVecLin G α) = 0
        rw [hα, dotProduct_zero]
      have hsq : ∑ c : Fin a, (∑ k : Fin m, α k * M k c) ^ 2 = 0 := by
        have hcalc : α ⬝ᵥ G.mulVec α = ∑ c : Fin a, (∑ k : Fin m, α k * M k c) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, G]
          calc ∑ i : Fin m, α i * ∑ j : Fin m, (∑ c : Fin a, M i c * M j c) * α j
              = ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin a, (α i * M i c) * (α j * M j c) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            _ = ∑ c : Fin a, ∑ i : Fin m, ∑ j : Fin m, (α i * M i c) * (α j * M j c) := by
                calc ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin a, (α i * M i c) * (α j * M j c)
                    = ∑ i : Fin m, ∑ c : Fin a, ∑ j : Fin m, (α i * M i c) * (α j * M j c) :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_comm
                  _ = ∑ c : Fin a, ∑ i : Fin m, ∑ j : Fin m, (α i * M i c) * (α j * M j c) :=
                      Finset.sum_comm
            _ = ∑ c : Fin a, (∑ k : Fin m, α k * M k c) ^ 2 := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        linarith
      have hzero_c : ∀ c : Fin a, ∑ k : Fin m, α k * M k c = 0 := by
        intro c
        have hle := Finset.single_le_sum (f := fun c' : Fin a => (∑ k : Fin m, α k * M k c') ^ 2)
          (fun c' _ => sq_nonneg _) (Finset.mem_univ c)
        have hsq0 : (∑ k : Fin m, α k * M k c) ^ 2 = 0 := le_antisymm (hsq ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      rw [Fintype.linearIndependent_iff] at hM
      exact funext (hM α (funext fun c => by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hzero_c c))
    have hG_bij : Function.Bijective (Matrix.mulVecLin G) :=
      (LinearMap.injective_iff_surjective.mp hG_inj) |> fun h => ⟨hG_inj, h⟩
    intro y
    obtain ⟨α, hα⟩ := hG_bij.2 y
    refine ⟨Mᵀ.mulVec α, ?_⟩
    change M.mulVec (Mᵀ.mulVec α) = y
    rw [Matrix.mulVec_mulVec]
    exact hα
  let HM : Matrix (Fin r) (Fin a) ℚ := Matrix.of H
  let KM : Matrix (Fin dKer) (Fin a) ℚ := Matrix.of K'
  -- Half 1: `span K' = ker (mulVecLin HM)`
  have hspanK_eq : Submodule.span ℚ (Set.range K') = LinearMap.ker (Matrix.mulVecLin HM) := by
    have hle : Submodule.span ℚ (Set.range K') ≤ LinearMap.ker (Matrix.mulVecLin HM) := by
      rw [Submodule.span_le]
      rintro _ ⟨d, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext k
      exact horth k d
    have hfr_range : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin HM)) = r := by
      rw [LinearMap.range_eq_top.mpr (hsurj HM hH), finrank_top, Module.finrank_fin_fun]
    have hfr_ker : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin HM)) = dKer := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin HM)
      rw [hfr_range, Module.finrank_fin_fun] at h
      omega
    have hfr_span : Module.finrank ℚ (Submodule.span ℚ (Set.range K')) = dKer := by
      rw [finrank_span_eq_card hK, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  -- Half 2: `span H = ker (mulVecLin KM)`
  have hspanH_eq : Submodule.span ℚ (Set.range H) = LinearMap.ker (Matrix.mulVecLin KM) := by
    have hle : Submodule.span ℚ (Set.range H) ≤ LinearMap.ker (Matrix.mulVecLin KM) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext d
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, KM, Matrix.of_apply, Pi.zero_apply]
      simpa [mul_comm] using horth k d
    have hfr_range : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin KM)) = dKer := by
      rw [LinearMap.range_eq_top.mpr (hsurj KM hK), finrank_top, Module.finrank_fin_fun]
    have hfr_ker : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin KM)) = r := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin KM)
      rw [hfr_range, Module.finrank_fin_fun] at h
      omega
    have hfr_span : Module.finrank ℚ (Submodule.span ℚ (Set.range H)) = r := by
      rw [finrank_span_eq_card hH, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  constructor
  · intro x
    have hx_ker : (∀ k : Fin r, ∑ c : Fin a, H k c * x c = 0) ↔ x ∈ LinearMap.ker (Matrix.mulVecLin HM) := by
      simp [LinearMap.mem_ker, funext_iff, Matrix.mulVec, dotProduct, HM]
    rw [hx_ker, ← hspanK_eq, Submodule.mem_span_range_iff_exists_fun]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, funext_iff, eq_comm]
  · intro y
    have hy_ker : (∀ d : Fin dKer, ∑ c : Fin a, y c * K' d c = 0) ↔ y ∈ LinearMap.ker (Matrix.mulVecLin KM) := by
      simp [LinearMap.mem_ker, funext_iff, Matrix.mulVec, dotProduct, KM, mul_comm]
    rw [hy_ker, hspanH_eq]

/-! ## §3. Ternary-SOS Riesz-Positivstellensatz Soundness (`checkTernaryRieszSOSCert` & `matchesAnyOrbit`) -/

/-! ### §3.1 Small Vector Helpers & Finite-Grid Fourier Orthogonality -/

lemma vecNegI_size (u : Array Int) : (vecNegI u).size = u.size := by
  simp [vecNegI]

lemma vecNegI_getElem! (u : Array Int) {d : Nat} (hd : d < u.size) :
    (vecNegI u)[d]! = -u[d]! := by
  unfold vecNegI
  have h1 : d < (u.map (- ·)).size := by simpa using hd
  rw [getElem!_pos _ d h1, Array.getElem_map, getElem!_pos _ d hd]

lemma isZeroVecI_eq_true_iff (u : Array Int) :
    isZeroVecI u = true ↔ ∀ d < u.size, u[d]! = 0 := by
  unfold isZeroVecI
  rw [Array.all_eq_true]
  constructor
  · intro h d hd
    have h1 := h d hd
    rw [getElem!_pos u d hd]
    simpa using h1
  · intro h d hd
    have h1 := h d hd
    rw [getElem!_pos u d hd] at h1
    simpa using h1

lemma kerMulVec_size (ker : Array (Array Int)) (h : Array Int) :
    (kerMulVec ker h).size = ker.size := by
  simp [kerMulVec]

lemma kerMulVec_getElem! (ker : Array (Array Int)) (h : Array Int) {d : Nat} (hd : d < ker.size) :
    (kerMulVec ker h)[d]! = ∑ c : Fin h.size, (ker[d]!)[c.1]! * h[c.1]! := by
  unfold kerMulVec
  have h1 : d < (Array.ofFn fun (d : Fin ker.size) => Id.run do
      let kd := ker[d.1]!
      let mut s : Int := 0
      for c in [0 : h.size] do
        s := s + kd[c]! * h[c]!
      return s).size := by simpa using hd
  rw [getElem!_pos _ d h1, Array.getElem_ofFn]
  exact forIn_range_sum_int h.size (fun c => (ker[d]!)[c]! * h[c]!)

private lemma int_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Exact finite-grid Fourier orthogonality: for `|m| < N`,
`∑_{k : Fin N} exp(2π i m k / N) = if m = 0 then N else 0`. -/
lemma sum_exp_grid {N : ℕ} (hN : 0 < N) (m : ℤ) (hm : m.natAbs < N) :
    (∑ k : Fin N, Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))) =
      if m = 0 then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) = ζ ^ (k : ℕ) := by
    intro k
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hm0 : m = 0
  · subst hm0
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hm0, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hdiv : (m : ℂ) / (N : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (N : ℂ))
            = 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hmulC : (m : ℂ) = (q : ℂ) * (N : ℂ) := (div_eq_iff hN_ne).mp hdiv
      have hmulZ : m = q * (N : ℤ) := by exact_mod_cast hmulC
      have hdvd : N ∣ m.natAbs := by
        refine ⟨q.natAbs, ?_⟩
        rw [hmulZ, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      have hpos_m : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
      exact not_lt_of_ge (Nat.le_of_dvd hpos_m hdvd) hm
    rw [geom_sum_eq hζ_ne]
    have hpow : ζ ^ N = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hpow, sub_self, zero_div]

private lemma one_sub_cos_eq_sum_exp (θ : ℝ) :
    ((1 - Real.cos θ : ℝ) : ℂ) =
      ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        ((-1 / 2 : ℂ) ^ a.natAbs) * Complex.exp ((a : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hcos : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast; rw [hcos]
  simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]; ring

private lemma one_add_cos_eq_sum_exp (θ : ℝ) :
    ((1 + Real.cos θ : ℝ) : ℂ) =
      ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        ((1 / 2 : ℂ) ^ a.natAbs) * Complex.exp ((a : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hcos : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast; rw [hcos]
  simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]; ring

/-- Fourier expansion of `P_0(t) = ∏_{j : Fin m} (1 - cos(2π v_j t))` (works for `m = 0` too). -/
lemma prod_one_sub_cos_eq_sum {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∏ j : Fin m, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        ((-1 / 2 : ℂ) ^ l1Weight β) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  rw [Complex.ofReal_prod]
  simp_rw [one_sub_cos_eq_sum_exp]
  rw [Finset.prod_univ_sum]
  change (∑ β ∈ ternaryBox m, _) = _
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Complex.exp_sum]
  congr 1; congr 1
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- Fourier expansion of `P_1(t) = ∑_i (1 + cos(2π v_i t)) ∏_{j ≠ i} (1 - cos(2π v_j t))`. -/
lemma sum_one_add_cos_prod_eq_sum {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∑ i : Fin m, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        (((m : ℂ) - 2 * (l1Weight β : ℂ)) * ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  have hsingle : ∀ i : Fin m,
      (((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
        ∑ β ∈ ternaryBox m,
          (if β i = 0 then (1 : ℂ) else (-1 : ℂ)) *
            ((-1 / 2 : ℂ) ^ l1Weight β) *
            Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
    intro i
    have hprod :
        ((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
          (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) =
          ∏ j : Fin m, (if j = i then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
            else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hprod, Complex.ofReal_prod]
    have hfac : ∀ j : Fin m,
        (((if j = i then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
            else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
          ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
            ((if j = i then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ a.natAbs) *
              Complex.exp ((a : ℂ) * (((2 * Real.pi * (v j : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
      intro j; split_ifs
      · exact one_add_cos_eq_sum_exp _
      · exact one_sub_cos_eq_sum_exp _
    simp_rw [hfac]
    rw [Finset.prod_univ_sum]
    change (∑ β ∈ ternaryBox m, _) = _
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have herase : (∏ j ∈ Finset.univ.erase i,
          (if j = i then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ (β j).natAbs) =
          (-1 / 2 : ℂ) ^ (∑ j ∈ Finset.univ.erase i, (β j).natAbs) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [herase]
      have hw : l1Weight β = (β i).natAbs + ∑ j ∈ Finset.univ.erase i, (β j).natAbs :=
        (Finset.add_sum_erase Finset.univ (fun j => (β j).natAbs) (Finset.mem_univ i)).symm
      rw [hw, pow_add]
      rcases (mem_ternaryBox.mp hβ) i with hi | hi | hi <;> simp [hi] <;> ring
    · congr 1
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [Complex.ofReal_sum]
  simp_rw [hsingle]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  have hcnt : (∑ i : Fin m, (if β i = 0 then (1 : ℂ) else (-1 : ℂ))) = (m : ℂ) - 2 * (l1Weight β : ℂ) := by
    have hterm : ∀ i : Fin m,
        (if β i = 0 then (1 : ℂ) else (-1 : ℂ)) = 1 - 2 * ((β i).natAbs : ℂ) := by
      intro i
      rcases (mem_ternaryBox.mp hβ) i with hi | hi | hi <;> simp [hi] <;> ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]
    unfold l1Weight
    push_cast
    rfl
  exact hcnt

/-- Taylor-6 / `yCut` cosine separation lemma: if `0 < xHi ≤ 3.141592`,
`2 * 3.141593 ≤ xHi * (n + 1)`, and `yCut ≤ 1 - xHi²/2 + xHi⁴/24 - xHi⁶/720`,
then every `x` with `distToInt x < 1 / (n + 1)` satisfies `yCut < cos(2π x)`. -/
lemma yCut_lt_cos_of_distToInt {n : ℕ} {xHi yCut x : ℝ}
    (hxHi_pos : 0 < xHi)
    (hxHi_le : xHi ≤ 3141592 / 1000000)
    (h2pi_le : 2 * 3141593 / 1000000 ≤ xHi * ((n : ℝ) + 1))
    (hyCut_le : yCut ≤ 1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720)
    (hdist : distToInt x < 1 / ((n : ℝ) + 1)) :
    yCut < Real.cos (2 * Real.pi * x) := by
  rw [cos_two_pi_eq_cos_distToInt]
  have hpi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hxHi_lt_pi : xHi < Real.pi := lt_of_le_of_lt hxHi_le hpi_gt
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2pi_lt : 2 * Real.pi / ((n : ℝ) + 1) < xHi := by
    rw [div_lt_iff₀ hn1_pos]
    linarith
  have harg_nn : 0 ≤ 2 * Real.pi * distToInt x :=
    mul_nonneg (by positivity) (distToInt_nonneg x)
  have harg_lt : 2 * Real.pi * distToInt x < xHi := by
    have h1 : 2 * Real.pi * distToInt x < 2 * Real.pi / ((n : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hdist (by positivity : (0 : ℝ) < 2 * Real.pi)
      rwa [mul_one_div] at this
    exact lt_trans h1 h2pi_lt
  have hcos_gt : Real.cos xHi < Real.cos (2 * Real.pi * distToInt x) :=
    Real.strictAntiOn_cos ⟨harg_nn, le_of_lt (lt_trans harg_lt hxHi_lt_pi)⟩
      ⟨le_of_lt hxHi_pos, le_of_lt hxHi_lt_pi⟩ harg_lt
  have htay : 1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720 ≤ Real.cos xHi :=
    taylor6_le_cos (le_of_lt hxHi_pos)
  linarith

/-! ### §3.2 Extracting All Algebraic & Sign Guarantees from `checkTernaryRieszSOSCert` -/

private lemma affine_le_zero_between {c0 c1 : ℝ} {lo mid hi : ℕ}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi)
    (h1 : c0 + c1 * (lo : ℝ) ≤ 0) (h2 : c0 + c1 * (hi : ℝ) ≤ 0) :
    c0 + c1 * (mid : ℝ) ≤ 0 := by
  have hloR : (lo : ℝ) ≤ (mid : ℝ) := Nat.cast_le.mpr hlo
  have hhiR : (mid : ℝ) ≤ (hi : ℝ) := Nat.cast_le.mpr hhi
  by_cases hEq : lo = hi
  · have hm : mid = lo := by omega
    subst hm; exact h1
  · have hpos : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := by
      have : lo < hi := by omega
      have : (lo : ℝ) < (hi : ℝ) := Nat.cast_lt.mpr this
      linarith
    have ha : 0 ≤ (hi : ℝ) - (mid : ℝ) := by linarith
    have hb : 0 ≤ (mid : ℝ) - (lo : ℝ) := by linarith
    have hcomb : ((hi : ℝ) - (mid : ℝ)) * (c0 + c1 * (lo : ℝ)) +
        ((mid : ℝ) - (lo : ℝ)) * (c0 + c1 * (hi : ℝ)) ≤ 0 := by
      nlinarith
    have hid : ((hi : ℝ) - (mid : ℝ)) * (c0 + c1 * (lo : ℝ)) +
        ((mid : ℝ) - (lo : ℝ)) * (c0 + c1 * (hi : ℝ)) =
        ((hi : ℝ) - (lo : ℝ)) * (c0 + c1 * (mid : ℝ)) := by ring
    nlinarith

private lemma affine_nonneg_between {c0 c1 : ℝ} {lo mid hi : ℕ}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi)
    (h1 : 0 ≤ c0 + c1 * (lo : ℝ)) (h2 : 0 ≤ c0 + c1 * (hi : ℝ)) :
    0 ≤ c0 + c1 * (mid : ℝ) := by
  have h := affine_le_zero_between (c0 := -c0) (c1 := -c1) hlo hhi (by linarith) (by linarith)
  linarith

/-- Specification of `scanTernaryVec`: if it returns `some (wt, _)`, every entry in `0..a-1`
lies in `{-1, 0, 1}` and `wt = ∑ c : Fin a, (h[c]!).natAbs`. -/
lemma scanTernaryVec_spec {a : Nat} {h : Array Int} {wt : Nat} {fnz : Int}
    (hs : scanTernaryVec a h = some (wt, fnz)) :
    (∀ c < a, h[c]! = -1 ∨ h[c]! = 0 ∨ h[c]! = 1) ∧ wt = ∑ c : Fin a, (h[c.1]!).natAbs := by
  unfold scanTernaryVec at hs
  suffices hgo : ∀ (c w0 : Nat) (f0 : Int),
      scanTernaryVec.go a h c w0 f0 = some (wt, fnz) →
      (∀ k, c ≤ k → k < a → h[k]! = -1 ∨ h[k]! = 0 ∨ h[k]! = 1) ∧
      wt = w0 + ((List.range' c (a - c) 1).map fun k => (h[k]!).natAbs).sum by
    obtain ⟨htern, hsum⟩ := hgo 0 0 0 hs
    refine ⟨fun c hc => htern c (Nat.zero_le c) hc, ?_⟩
    rw [hsum, Nat.zero_add, Nat.sub_zero]
    have hr : ∀ m : Nat, ((List.range' 0 m 1).map fun k => (h[k]!).natAbs).sum =
        ∑ k : Fin m, (h[k.1]!).natAbs := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range'_concat, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
        simp [Fin.val_castSucc, Fin.val_last]
    exact hr a
  intro c w0 f0
  induction hfuel : a - c generalizing c w0 f0 with
  | zero =>
    intro hg
    unfold scanTernaryVec.go at hg
    have hge : c ≥ a := by omega
    simp only [hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
    exact ⟨fun k h1 h2 => by omega, by simp [hg.1]⟩
  | succ k ih =>
    intro hg
    unfold scanTernaryVec.go at hg
    have hlt : c < a := by omega
    simp only [Nat.not_le.mpr hlt, ↓reduceIte] at hg
    by_cases hbad : (h[c]! != -1 && h[c]! != 0 && h[c]! != 1) = true
    · simp only [hbad, ↓reduceIte] at hg; cases hg
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hg
    have htc : h[c]! = -1 ∨ h[c]! = 0 ∨ h[c]! = 1 := by
      simp only [Bool.and_eq_true, bne_iff_ne, not_and, not_not] at hbad
      by_cases h1 : h[c]! = -1
      · exact Or.inl h1
      · by_cases h2 : h[c]! = 0
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hbad ⟨h1, h2⟩))
    by_cases hnz : (h[c]! != 0) = true
    · simp only [hnz, ↓reduceIte] at hg
      have hna1 : (h[c]!).natAbs = 1 := by
        simp only [bne_iff_ne] at hnz
        rcases htc with h1 | h2 | h3
        · simp [h1]
        · exact (hnz h2).elim
        · simp [h3]
      obtain ⟨hrest, hsum⟩ := ih (c + 1) (w0 + 1) (if (f0 == 0) = true then h[c]! else f0) (by omega) hg
      refine ⟨fun j hj1 hj2 => if hjc : j = c then hjc ▸ htc else hrest j (by omega) hj2, ?_⟩
      rw [List.range'_succ, List.map_cons, List.sum_cons, hna1, hsum]
      omega
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hg
      have h0 : h[c]! = 0 := by simpa only [bne_iff_ne, not_not] using hnz
      obtain ⟨hrest, hsum⟩ := ih (c + 1) w0 f0 (by omega) hg
      refine ⟨fun j hj1 hj2 => if hjc : j = c then hjc ▸ htc else hrest j (by omega) hj2, ?_⟩
      rw [List.range'_succ, List.map_cons, List.sum_cons, h0]
      simpa using hsum

lemma allSOSWeightsOk_spec {sos : Array SOSTermQ} (h : allSOSWeightsOk sos = true) :
    ∀ st ∈ sos.toList, 0 < st.weight.den ∧ 0 ≤ st.weight.toReal := by
  unfold allSOSWeightsOk at h
  rw [Array.all_eq_true] at h
  intro st hst
  rw [Array.mem_toList_iff] at hst
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hst
  have hi_ok := h i hi
  simp only [Bool.and_eq_true, bne_iff_ne] at hi_ok
  have hd : 0 < sos[i].weight.den := Nat.pos_of_ne_zero hi_ok.1
  have hnn := RatQ.le_toReal (by decide) hd hi_ok.2
  exact ⟨hd, by simpa [RatQ.zero_toReal] using hnn⟩

lemma checkStrip_spec {dKer : Nat} {ker : Array (Array Int)} {yCut : RatQ}
    {dProj : Array (Array Int × RatQ)} {i : Nat} {strip : Array SOSTermQ × Array SOSTermQ}
    (hyCut_den : 0 < yCut.den)
    (hd_den : ∀ p ∈ dProj.toList, 0 < p.2.den)
    (hcs : checkStrip dKer ker yCut dProj i strip = true) (u : Fin dKer → ℝ) :
    ∃ rs rp : ℝ, 0 ≤ rs ∧ 0 ≤ rp ∧
      evalPolyList dProj.toList u =
        ((rs + (Real.cos (2 * Real.pi * ∑ d : Fin dKer, ((ker[d.1]!)[i]! : ℝ) * u d) -
          yCut.toReal) * rp : ℝ) : ℂ) := by
  rcases strip with ⟨sTerms, pTerms⟩
  unfold checkStrip at hcs
  by_cases hw : (!allSOSWeightsOk sTerms || !allSOSWeightsOk pTerms) = true
  · simp only [hw, ↓reduceIte] at hcs; cases hcs
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at hcs
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hw
  have hsS := allSOSWeightsOk_spec hw.1
  have hsP := allSOSWeightsOk_spec hw.2
  let ki : Array Int := Array.ofFn fun (d : Fin dKer) => (ker[d.1]!)[i]!
  let sPoly := expandSOSTerms dKer sTerms
  let pPoly := expandSOSTerms dKer pTerms
  obtain ⟨hs_den, rs, hrs_nn, hrs_eq⟩ := expandSOSTerms_eval_nonneg sTerms hsS u
  obtain ⟨hp_den, rp, hrp_nn, hrp_eq⟩ := expandSOSTerms_eval_nonneg pTerms hsP u
  have hki_sz : ki.size = dKer := by simp [ki]
  have hmul := mulCosSubYCut_eval ki hki_sz yCut hyCut_den pPoly hp_den u
  have hrhs_den : ∀ p ∈ (sPoly ++ mulCosSubYCut ki yCut pPoly).toList, 0 < p.2.den := by
    intro p hp
    rw [Array.toList_append, List.mem_append] at hp
    exact hp.elim (fun h => (hs_den p h).1) (hmul.1 p)
  have hpe := polyEq_eval hd_den hrhs_den hcs u
  refine ⟨rs, rp, hrs_nn, hrp_nn, ?_⟩
  rw [hpe, Array.toList_append, evalPolyList_append, hrs_eq, hmul.2, hrp_eq]
  have hfd : freqDot ki u = ∑ d : Fin dKer, ((ker[d.1]!)[i]! : ℝ) * u d := by
    unfold freqDot
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [ki]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp [d.2]
  rw [hfd]
  push_cast; ring

/-- Full specification extracted from `checkTernaryRieszSOSCert n r a cert = true`. -/
lemma checkTernaryRieszSOSCert_spec {n r a : Nat} {cert : TernaryRieszSOSCert}
    (hcert : checkTernaryRieszSOSCert n r a cert = true) :
    2 ≤ n ∧ r < a ∧ a ≤ n ∧
    checkKerFullRank a (a - r) cert.ker cert.kPivots cert.kAInv cert.kDet = true ∧
    0 < cert.xHi.toReal ∧ cert.xHi.toReal ≤ 3141592 / 1000000 ∧
    2 * 3141593 / 1000000 ≤ cert.xHi.toReal * ((n : ℝ) + 1) ∧
    cert.yCut.toReal < 1 ∧
    cert.yCut.toReal ≤ 1 - cert.xHi.toReal ^ 2 / 2 + cert.xHi.toReal ^ 4 / 24 - cert.xHi.toReal ^ 6 / 720 ∧
    cert.tVal.toReal * (1 - cert.yCut.toReal) = 1 + cert.yCut.toReal ∧
    ((cert.fgTern.toList.map fun (h, fh, gh) =>
      if isZeroVecI (kerMulVec cert.ker h) = true then
        (if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (1 : ℝ) else 2) *
          (gh.toReal + (((n - a : ℕ) : ℝ) - cert.tVal.toReal) * fh.toReal)
      else (0 : ℝ)).sum : ℝ) < 0 ∧
    (∀ entry ∈ cert.fgTern.toList,
      let (h, fh, gh) := entry
      let wt := ∑ c : Fin a, (h[c.1]!).natAbs
      let inSpan := isZeroVecI (kerMulVec cert.ker h)
      h.size = a ∧ (∀ c < a, h[c]! = -1 ∨ h[c]! = 0 ∨ h[c]! = 1) ∧
      (wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ n - a → wo % 2 = 0 →
        gh.toReal + (((n - a : ℕ) : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal ≤ 0) ∧
      (wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ n - a → wo % 2 = 1 →
        0 ≤ gh.toReal + (((n - a : ℕ) : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal)) ∧
    (∀ u : Fin (a - r) → ℝ,
      let Fval : ℂ := (cert.fgTern.toList.map fun (h, fh, _) =>
        let kh := kerMulVec cert.ker h
        if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (fh.toReal : ℂ) * cExp kh u
        else (fh.toReal : ℂ) * cExp kh u + (fh.toReal : ℂ) * cExp (vecNegI kh) u).sum
      let Gval : ℂ := (cert.fgTern.toList.map fun (h, _, gh) =>
        let kh := kerMulVec cert.ker h
        if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (gh.toReal : ℂ) * cExp kh u
        else (gh.toReal : ℂ) * cExp kh u + (gh.toReal : ℂ) * cExp (vecNegI kh) u).sum
      (∃ rf : ℝ, 0 ≤ rf ∧ Fval = (rf : ℂ)) ∧
      (∃ rg : ℝ, 0 ≤ rg ∧ Gval = (rg : ℂ)) ∧
      (∀ i : Fin a, ∃ rs rp : ℝ, 0 ≤ rs ∧ 0 ≤ rp ∧
        Gval - (cert.tVal.toReal : ℂ) * Fval =
          ((rs + (Real.cos (2 * Real.pi * ∑ d : Fin (a - r), ((cert.ker[d.1]!)[i.1]! : ℝ) * u d) -
            cert.yCut.toReal) * rp : ℝ) : ℂ))) := by
  unfold checkTernaryRieszSOSCert at hcert
  by_cases hguard1 : (decide (n < 2) || decide (r ≥ a) || decide (a > n)) = true
  · simp only [hguard1, ↓reduceIte] at hcert; cases hcert
  simp only [hguard1, Bool.false_eq_true, ↓reduceIte] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hguard1
  obtain ⟨⟨hn2, hra⟩, han⟩ := hguard1
  set dKer := a - r
  by_cases hker : (!checkKerFullRank a dKer cert.ker cert.kPivots cert.kAInv cert.kDet) = true
  · simp only [hker, ↓reduceIte] at hcert; cases hcert
  simp only [hker, Bool.false_eq_true, ↓reduceIte] at hcert
  have hker_ok : checkKerFullRank a dKer cert.ker cert.kPivots cert.kAInv cert.kDet = true := by
    simpa using hker
  by_cases hden : (cert.xHi.den == 0 || cert.yCut.den == 0 || cert.tVal.den == 0) = true
  · simp only [hden, ↓reduceIte] at hcert; cases hcert
  simp only [hden, Bool.false_eq_true, ↓reduceIte] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hden
  have hxHi_den : 0 < cert.xHi.den := Nat.pos_of_ne_zero hden.1.1
  have hyCut_den : 0 < cert.yCut.den := Nat.pos_of_ne_zero hden.1.2
  have htVal_den : 0 < cert.tVal.den := Nat.pos_of_ne_zero hden.2
  by_cases hxRng : (!RatQ.zero.lt cert.xHi || !cert.xHi.le ⟨3141592, 1000000⟩) = true
  · simp only [hxRng, ↓reduceIte] at hcert; cases hcert
  simp only [hxRng, Bool.false_eq_true, ↓reduceIte] at hcert
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hxRng
  have hxHi_pos : 0 < cert.xHi.toReal := by
    have h := RatQ.lt_toReal (by decide) hxHi_den hxRng.1
    simpa [RatQ.zero_toReal] using h
  have hxHi_le : cert.xHi.toReal ≤ 3141592 / 1000000 := by
    have h := RatQ.le_toReal hxHi_den (by decide : 0 < (⟨3141592, 1000000⟩ : RatQ).den) hxRng.2
    simpa [RatQ.toReal] using h
  by_cases h2pi : (!(RatQ.mkNorm (2 * 3141593) 1000000).le (cert.xHi.mul (RatQ.ofInt ((n + 1 : Nat) : Int)))) = true
  · simp only [h2pi, ↓reduceIte] at hcert; cases hcert
  simp only [h2pi, Bool.false_eq_true, ↓reduceIte] at hcert
  have h2pi_ok : (RatQ.mkNorm (2 * 3141593) 1000000).le (cert.xHi.mul (RatQ.ofInt ((n + 1 : Nat) : Int))) = true := by
    simpa using h2pi
  have h2pi_le : 2 * 3141593 / 1000000 ≤ cert.xHi.toReal * ((n : ℝ) + 1) := by
    have h := RatQ.le_toReal (RatQ.mkNorm_den_pos _ _) (RatQ.mul_den_pos _ _) h2pi_ok
    rw [RatQ.mkNorm_toReal _ (by decide), RatQ.mul_toReal hxHi_den (by simp [RatQ.ofInt]), RatQ.ofInt_toReal] at h
    push_cast at h ⊢
    linarith
  set x2 := cert.xHi.mul cert.xHi
  set x4 := x2.mul x2
  set x6 := x4.mul x2
  set tay := RatQ.one.sub (x2.mul ⟨1, 2⟩) |>.add (x4.mul ⟨1, 24⟩) |>.sub (x6.mul ⟨1, 720⟩)
  have htay_den : 0 < tay.den := RatQ.sub_den_pos _ _
  have htay_val : tay.toReal =
      1 - cert.xHi.toReal ^ 2 / 2 + cert.xHi.toReal ^ 4 / 24 - cert.xHi.toReal ^ 6 / 720 := by
    have hx2_d : 0 < x2.den := RatQ.mul_den_pos _ _
    have hx4_d : 0 < x4.den := RatQ.mul_den_pos _ _
    have hx6_d : 0 < x6.den := RatQ.mul_den_pos _ _
    have hx2_v : x2.toReal = cert.xHi.toReal ^ 2 := by
      dsimp only [x2]; rw [RatQ.mul_toReal hxHi_den hxHi_den]; ring
    have hx4_v : x4.toReal = cert.xHi.toReal ^ 4 := by
      dsimp only [x4]; rw [RatQ.mul_toReal hx2_d hx2_d, hx2_v]; ring
    have hx6_v : x6.toReal = cert.xHi.toReal ^ 6 := by
      dsimp only [x6]; rw [RatQ.mul_toReal hx4_d hx2_d, hx4_v, hx2_v]; ring
    dsimp only [tay]
    rw [RatQ.sub_toReal (RatQ.add_den_pos _ _) (RatQ.mul_den_pos _ _),
        RatQ.add_toReal (RatQ.sub_den_pos _ _) (RatQ.mul_den_pos _ _),
        RatQ.sub_toReal (by decide) (RatQ.mul_den_pos _ _),
        RatQ.mul_toReal hx2_d (by decide), RatQ.mul_toReal hx4_d (by decide),
        RatQ.mul_toReal hx6_d (by decide),
        RatQ.one_toReal, hx2_v, hx4_v, hx6_v]
    simp only [RatQ.toReal]; norm_num; ring
  by_cases hyCutB : (!cert.yCut.lt RatQ.one || !cert.yCut.le tay) = true
  · simp only [hyCutB, ↓reduceIte] at hcert; cases hcert
  simp only [hyCutB, Bool.false_eq_true, ↓reduceIte] at hcert
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hyCutB
  have hyCut_lt1 : cert.yCut.toReal < 1 := by
    have h := RatQ.lt_toReal hyCut_den (by decide) hyCutB.1
    simpa [RatQ.one_toReal] using h
  have hyCut_le : cert.yCut.toReal ≤
      1 - cert.xHi.toReal ^ 2 / 2 + cert.xHi.toReal ^ 4 / 24 - cert.xHi.toReal ^ 6 / 720 := by
    have h := RatQ.le_toReal hyCut_den htay_den hyCutB.2
    linarith [htay_val]
  by_cases htEq : (!(cert.tVal.mul (RatQ.one.sub cert.yCut)).eq (RatQ.one.add cert.yCut)) = true
  · simp only [htEq, ↓reduceIte] at hcert; cases hcert
  simp only [htEq, Bool.false_eq_true, ↓reduceIte] at hcert
  have htEq_ok : (cert.tVal.mul (RatQ.one.sub cert.yCut)).eq (RatQ.one.add cert.yCut) = true := by
    simpa using htEq
  have htVal_eq : cert.tVal.toReal * (1 - cert.yCut.toReal) = 1 + cert.yCut.toReal := by
    have h := (RatQ.eq_toReal htEq_ok).2.2
    rw [RatQ.mul_toReal htVal_den (RatQ.sub_den_pos _ _),
        RatQ.sub_toReal (by decide) hyCut_den,
        RatQ.add_toReal (by decide) hyCut_den, RatQ.one_toReal] at h
    exact h
  -- Analyze the `Array.foldl` over `cert.fgTern`!
  set mOut : Nat := n - a
  set maxEvenOut : Nat := if mOut % 2 == 0 then mOut else mOut - 1
  set maxOddOut : Nat := if mOut % 2 == 1 then mOut else mOut - 1
  set mOutSubT : RatQ := (RatQ.ofInt (mOut : Int)).sub cert.tVal
  have hmOutSubT_den : 0 < mOutSubT.den := RatQ.sub_den_pos _ _
  have hmOutSubT_val : mOutSubT.toReal = (mOut : ℝ) - cert.tVal.toReal := by
    dsimp only [mOutSubT]
    rw [RatQ.sub_toReal (by simp [RatQ.ofInt]) htVal_den, RatQ.ofInt_toReal]
    norm_cast
  let FGInv (pref : List (Array Int × RatQ × RatQ)) (st : FGTernAcc) : Prop :=
    let (fProj, gProj, dProj, mainObj, _) := st
    0 < mainObj.den ∧
    (∀ p ∈ fProj.toList, 0 < p.2.den) ∧
    (∀ p ∈ gProj.toList, 0 < p.2.den) ∧
    (∀ p ∈ dProj.toList, 0 < p.2.den) ∧
    mainObj.toReal = (pref.map fun (h, fh, gh) =>
      if isZeroVecI (kerMulVec cert.ker h) = true then
        (if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (1 : ℝ) else 2) *
          (gh.toReal + (((mOut : ℕ) : ℝ) - cert.tVal.toReal) * fh.toReal)
      else (0 : ℝ)).sum ∧
    (∀ entry ∈ pref,
      let (h, fh, gh) := entry
      let wt := ∑ c : Fin a, (h[c.1]!).natAbs
      let inSpan := isZeroVecI (kerMulVec cert.ker h)
      h.size = a ∧ (∀ c < a, h[c]! = -1 ∨ h[c]! = 0 ∨ h[c]! = 1) ∧
      (wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
        gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal ≤ 0) ∧
      (wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
        0 ≤ gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal)) ∧
    (∀ u : Fin dKer → ℝ,
      evalPolyList fProj.toList u = (pref.map fun (h, fh, _) =>
        let kh := kerMulVec cert.ker h
        if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (fh.toReal : ℂ) * cExp kh u
        else (fh.toReal : ℂ) * cExp kh u + (fh.toReal : ℂ) * cExp (vecNegI kh) u).sum ∧
      evalPolyList gProj.toList u = (pref.map fun (h, _, gh) =>
        let kh := kerMulVec cert.ker h
        if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (gh.toReal : ℂ) * cExp kh u
        else (gh.toReal : ℂ) * cExp kh u + (gh.toReal : ℂ) * cExp (vecNegI kh) u).sum ∧
      evalPolyList dProj.toList u =
        evalPolyList gProj.toList u - (cert.tVal.toReal : ℂ) * evalPolyList fProj.toList u)
  -- Step preservation for `fgTernStep`!
  have hstep : ∀ (pref : List (Array Int × RatQ × RatQ)) (st st' : FGTernAcc) (item : Array Int × RatQ × RatQ),
      FGInv pref st →
      fgTernStep a mOut maxEvenOut maxOddOut cert.ker cert.tVal mOutSubT st item = some st' →
      FGInv (pref ++ [item]) st' := by
    intro pref ⟨fProj, gProj, dProj, mainObj, prevH⟩ st' ⟨h, fh, gh⟩
      ⟨hmo_d, hf_d, hg_d, hd_d, hmo_eq, hpref_ok, heval_ok⟩ hst
    unfold fgTernStep at hst
    by_cases hsz : (h.size != a || fh.den == 0 || gh.den == 0) = true
    · simp only [hsz, ↓reduceIte] at hst; cases hst
    simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hst
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, not_ne_iff] at hsz
    obtain ⟨⟨hh_sz, hfh_nz⟩, hgh_nz⟩ := hsz
    have hfh_d : 0 < fh.den := Nat.pos_of_ne_zero hfh_nz
    have hgh_d : 0 < gh.den := Nat.pos_of_ne_zero hgh_nz
    have hst_ord :
        (match scanTernaryVec a h with
        | none => none
        | some (wt, firstNz) =>
          if (decide (wt > 0) && firstNz != 1) = true then none
          else
            let kh := kerMulVec cert.ker h
            let inSpan := isZeroVecI kh
            let mult : RatQ := if (wt == 0) = true then RatQ.one else RatQ.ofInt 2
            let mainObj' := if inSpan = true then mainObj.add (mult.mul (gh.add (mOutSubT.mul fh))) else mainObj
            let endOk : Bool :=
              if (wt % 2 == 0) = true then
                let wMin := if (wt == 0 || inSpan) = true then 2 else 0
                (decide (wMin > mOut) || (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * wMin : Int))).mul fh)).le RatQ.zero) &&
                (decide (maxEvenOut > mOut) || (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * maxEvenOut : Int))).mul fh)).le RatQ.zero)
              else if mOut ≥ 1 then
                (decide (1 > mOut) || RatQ.zero.le (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * 1 : Int))).mul fh))) &&
                (decide (maxOddOut > mOut) || RatQ.zero.le (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * maxOddOut : Int))).mul fh)))
              else true
            if (!endOk) = true then none
            else
              let dh := gh.sub (cert.tVal.mul fh)
              if (wt == 0) = true then
                some (fProj.push (kh, fh), gProj.push (kh, gh), dProj.push (kh, dh), mainObj', some h)
              else
                let negKh := vecNegI kh
                some (fProj.push (kh, fh) |>.push (negKh, fh),
                      gProj.push (kh, gh) |>.push (negKh, gh),
                      dProj.push (kh, dh) |>.push (negKh, dh), mainObj', some h)) = some st' := by
      cases prevH with
      | none => exact hst
      | some ph =>
        by_cases hlt : (!vecLtI ph h) = true
        · simp only [hlt, ↓reduceIte] at hst; cases hst
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hst; exact hst
    clear hst
    have hst := hst_ord
    cases hsc : scanTernaryVec a h with
    | none => rw [hsc] at hst; cases hst
    | some wf =>
      rcases wf with ⟨wt, fnz⟩
      rw [hsc] at hst
      obtain ⟨htern_a, hwt_eq⟩ := scanTernaryVec_spec hsc
      by_cases hfnz : (decide (wt > 0) && fnz != 1) = true
      · simp only [hfnz, ↓reduceIte] at hst; cases hst
      simp only [hfnz, Bool.false_eq_true, ↓reduceIte] at hst
      set kh := kerMulVec cert.ker h
      set inSpan := isZeroVecI kh
      set mult : RatQ := if (wt == 0) = true then RatQ.one else RatQ.ofInt 2
      set mainObj' := if inSpan = true then mainObj.add (mult.mul (gh.add (mOutSubT.mul fh))) else mainObj
      set endOk : Bool :=
        if (wt % 2 == 0) = true then
          let wMin := if (wt == 0 || inSpan) = true then 2 else 0
          (decide (wMin > mOut) || (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * wMin : Int))).mul fh)).le RatQ.zero) &&
          (decide (maxEvenOut > mOut) || (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * maxEvenOut : Int))).mul fh)).le RatQ.zero)
        else if mOut ≥ 1 then
          (decide (1 > mOut) || RatQ.zero.le (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * 1 : Int))).mul fh))) &&
          (decide (maxOddOut > mOut) || RatQ.zero.le (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * maxOddOut : Int))).mul fh)))
        else true
      by_cases hend : (!endOk) = true
      · simp only [hend, ↓reduceIte] at hst; cases hst
      simp only [hend, Bool.false_eq_true, ↓reduceIte] at hst
      have hend_ok : endOk = true := by simpa using hend
      have hcoeff_val : ∀ wo : ℕ,
          (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * wo : Int))).mul fh)).toReal =
            gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal := by
        intro wo
        rw [RatQ.add_toReal hgh_d (RatQ.mul_den_pos _ _),
            RatQ.mul_toReal (RatQ.sub_den_pos _ _) hfh_d,
            RatQ.sub_toReal hmOutSubT_den (by simp [RatQ.ofInt]),
            hmOutSubT_val, RatQ.ofInt_toReal]
        push_cast; ring
      have hEven_ok : wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo →
          wo ≤ mOut → wo % 2 = 0 →
          gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal ≤ 0 := by
        intro hpar0 wo hwo_lo hwo_hi hwo_par
        have hp : (wt % 2 == 0) = true := by simp [hpar0]
        dsimp only [endOk] at hend_ok
        simp only [hp, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hend_ok
        set wMin := if wt = 0 ∨ inSpan = true then 2 else 0
        have hlo_le : wMin ≤ wo := hwo_lo
        have hhi_le : wo ≤ maxEvenOut := by
          dsimp only [maxEvenOut]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
        have hmax_le : maxEvenOut ≤ mOut := by
          dsimp only [maxEvenOut]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
        have h1 : gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wMin : ℝ)) * fh.toReal ≤ 0 := by
          rcases hend_ok.1 with hgt | hle
          · have hgt' : wMin > mOut := by
              dsimp only [wMin]; simpa [Bool.or_eq_true, beq_iff_eq] using hgt
            omega
          · have hr := RatQ.le_toReal (RatQ.add_den_pos _ _) (by decide) hle
            have hv := hcoeff_val wMin
            have hle' : (gh.add ((mOutSubT.sub (RatQ.ofInt (2 * (wMin : Int)))).mul fh)).toReal ≤ RatQ.zero.toReal := by
              dsimp only [wMin]; simpa [Bool.or_eq_true, beq_iff_eq] using hr
            rw [hv, RatQ.zero_toReal] at hle'; exact hle'
        have h2 : gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (maxEvenOut : ℝ)) * fh.toReal ≤ 0 := by
          rcases hend_ok.2 with hgt | hle
          · omega
          · have hr := RatQ.le_toReal (RatQ.add_den_pos _ _) (by decide) hle
            rw [hcoeff_val maxEvenOut, RatQ.zero_toReal] at hr; exact hr
        have := affine_le_zero_between (c0 := gh.toReal + ((mOut : ℝ) - cert.tVal.toReal) * fh.toReal)
          (c1 := -2 * fh.toReal) hlo_le hhi_le (by linarith) (by linarith)
        linarith
      have hOdd_ok : wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
          0 ≤ gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal := by
        intro hpar1 wo hwo_lo hwo_hi hwo_par
        have hp : (wt % 2 == 0) = false := by simp [hpar1]
        have hm1 : mOut ≥ 1 := by omega
        dsimp only [endOk] at hend_ok
        simp only [hp, Bool.false_eq_true, ↓reduceIte, hm1, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hend_ok
        have hhi_le : wo ≤ maxOddOut := by
          dsimp only [maxOddOut]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
        have hmax_le : maxOddOut ≤ mOut := by
          dsimp only [maxOddOut]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
        have h1 : 0 ≤ gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2) * fh.toReal := by
          rcases hend_ok.1 with hgt | hle
          · omega
          · have hr := RatQ.le_toReal (by decide) (RatQ.add_den_pos _ _) hle
            have hv : (gh.add ((mOutSubT.sub (RatQ.ofInt 2)).mul fh)).toReal =
                gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2) * fh.toReal := by
              simpa using hcoeff_val 1
            rw [show (2 * 1 : Int) = 2 by rfl] at hr
            rw [hv, RatQ.zero_toReal] at hr
            exact hr
        have h2 : 0 ≤ gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (maxOddOut : ℝ)) * fh.toReal := by
          rcases hend_ok.2 with hgt | hle
          · omega
          · have hr := RatQ.le_toReal (by decide) (RatQ.add_den_pos _ _) hle
            rw [hcoeff_val maxOddOut, RatQ.zero_toReal] at hr; exact hr
        have := affine_nonneg_between (c0 := gh.toReal + ((mOut : ℝ) - cert.tVal.toReal) * fh.toReal)
          (c1 := -2 * fh.toReal) hwo_lo hhi_le (by push_cast; linarith) (by linarith)
        linarith
      have hmult_den : 0 < mult.den := by
        dsimp only [mult]; split_ifs <;> simp [RatQ.one, RatQ.ofInt]
      have hmult_val : mult.toReal = if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then 1 else 2 := by
        dsimp only [mult]; rw [← hwt_eq]
        by_cases hw0 : wt = 0
        · simp [hw0, RatQ.one_toReal]
        · simp [hw0, RatQ.ofInt_toReal]
      have hmo'_den : 0 < mainObj'.den := by
        dsimp only [mainObj']; split_ifs
        · exact RatQ.add_den_pos _ _
        · exact hmo_d
      have hmo'_val : mainObj'.toReal =
          ((pref ++ [(h, fh, gh)]).map fun (h, fh, gh) =>
            if isZeroVecI (kerMulVec cert.ker h) = true then
              (if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (1 : ℝ) else 2) *
                (gh.toReal + (((mOut : ℕ) : ℝ) - cert.tVal.toReal) * fh.toReal)
            else (0 : ℝ)).sum := by
        rw [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, ← hmo_eq]
        dsimp only [mainObj']
        by_cases his : inSpan = true
        · have his' : isZeroVecI (kerMulVec cert.ker h) = true := his
          simp only [his, his', ↓reduceIte]
          rw [RatQ.add_toReal hmo_d (RatQ.mul_den_pos _ _),
              RatQ.mul_toReal hmult_den (RatQ.add_den_pos _ _),
              RatQ.add_toReal hgh_d (RatQ.mul_den_pos _ _),
              RatQ.mul_toReal hmOutSubT_den hfh_d, hmOutSubT_val, hmult_val]
        · have his' : ¬ isZeroVecI (kerMulVec cert.ker h) = true := his
          simp [his, his']
      have hentry_all : ∀ entry ∈ pref ++ [(h, fh, gh)],
          let (h, fh, gh) := entry
          let wt := ∑ c : Fin a, (h[c.1]!).natAbs
          let inSpan := isZeroVecI (kerMulVec cert.ker h)
          h.size = a ∧ (∀ c < a, h[c]! = -1 ∨ h[c]! = 0 ∨ h[c]! = 1) ∧
          (wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
            gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal ≤ 0) ∧
          (wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
            0 ≤ gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal) := by
        intro entry hent
        rw [List.mem_append, List.mem_singleton] at hent
        rcases hent with hent | rfl
        · exact hpref_ok entry hent
        · dsimp only
          rw [← hwt_eq]
          exact ⟨hh_sz, htern_a, hEven_ok, hOdd_ok⟩
      set dh := gh.sub (cert.tVal.mul fh)
      have hdh_d : 0 < dh.den := RatQ.sub_den_pos _ _
      have hdh_v : dh.toReal = gh.toReal - cert.tVal.toReal * fh.toReal := by
        dsimp only [dh]
        rw [RatQ.sub_toReal hgh_d (RatQ.mul_den_pos _ _), RatQ.mul_toReal htVal_den hfh_d]
      by_cases hw0 : (wt == 0) = true
      · simp only [hw0, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        have hw0' : (∑ c : Fin a, (h[c.1]!).natAbs) = 0 := by rw [← hwt_eq]; simpa using hw0
        refine ⟨hmo'_den, ?_, ?_, ?_, hmo'_val, hentry_all, ?_⟩
        · intro p hp; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          exact hp.elim (hf_d p) (fun h => h ▸ hfh_d)
        · intro p hp; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          exact hp.elim (hg_d p) (fun h => h ▸ hgh_d)
        · intro p hp; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          exact hp.elim (hd_d p) (fun h => h ▸ hdh_d)
        · intro u
          obtain ⟨hef, heg, hed⟩ := heval_ok u
          refine ⟨?_, ?_, ?_⟩
          · rw [Array.toList_push, evalPolyList_append, evalPolyList_cons, evalPolyList_nil, add_zero,
                hef, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw0', ↓reduceIte]; rfl
          · rw [Array.toList_push, evalPolyList_append, evalPolyList_cons, evalPolyList_nil, add_zero,
                heg, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw0', ↓reduceIte]; rfl
          · rw [Array.toList_push, Array.toList_push, Array.toList_push,
                evalPolyList_append, evalPolyList_append, evalPolyList_append,
                evalPolyList_cons, evalPolyList_cons, evalPolyList_cons, evalPolyList_nil,
                add_zero, add_zero, add_zero, hed, hdh_v]
            push_cast; ring
      · simp only [hw0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        have hwnz' : (∑ c : Fin a, (h[c.1]!).natAbs) ≠ 0 := by rw [← hwt_eq]; simpa using hw0
        refine ⟨hmo'_den, ?_, ?_, ?_, hmo'_val, hentry_all, ?_⟩
        · intro p hp
          rw [Array.toList_push, Array.toList_push, List.mem_append, List.mem_append,
              List.mem_singleton, List.mem_singleton] at hp
          rcases hp with (hp | rfl) | rfl
          · exact hf_d p hp
          · exact hfh_d
          · exact hfh_d
        · intro p hp
          rw [Array.toList_push, Array.toList_push, List.mem_append, List.mem_append,
              List.mem_singleton, List.mem_singleton] at hp
          rcases hp with (hp | rfl) | rfl
          · exact hg_d p hp
          · exact hgh_d
          · exact hgh_d
        · intro p hp
          rw [Array.toList_push, Array.toList_push, List.mem_append, List.mem_append,
              List.mem_singleton, List.mem_singleton] at hp
          rcases hp with (hp | rfl) | rfl
          · exact hd_d p hp
          · exact hdh_d
          · exact hdh_d
        · intro u
          obtain ⟨hef, heg, hed⟩ := heval_ok u
          refine ⟨?_, ?_, ?_⟩
          · rw [Array.toList_push, Array.toList_push, evalPolyList_append, evalPolyList_append,
                evalPolyList_cons, evalPolyList_cons, evalPolyList_nil, add_zero, add_zero,
                hef, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hwnz',
              ↓reduceIte, add_assoc]; rfl
          · rw [Array.toList_push, Array.toList_push, evalPolyList_append, evalPolyList_append,
                evalPolyList_cons, evalPolyList_cons, evalPolyList_nil, add_zero, add_zero,
                heg, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hwnz',
              ↓reduceIte, add_assoc]; rfl
          · rw [Array.toList_push, Array.toList_push, Array.toList_push,
                Array.toList_push, Array.toList_push, Array.toList_push,
                evalPolyList_append, evalPolyList_append, evalPolyList_append,
                evalPolyList_append, evalPolyList_append, evalPolyList_append,
                evalPolyList_cons, evalPolyList_cons, evalPolyList_cons,
                evalPolyList_cons, evalPolyList_cons, evalPolyList_cons,
                evalPolyList_nil, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero,
                hed, hdh_v]
            push_cast; ring
  -- Fold `hstep` over `cert.fgTern.toList`!
  have hfold_opt : ∀ (xs pref : List (Array Int × RatQ × RatQ)) (st : FGTernAcc) (stFin : FGTernAcc),
      FGInv pref st →
      xs.foldl (fun acc item => acc.bind fun s => fgTernStep a mOut maxEvenOut maxOddOut cert.ker cert.tVal mOutSubT s item)
        (some st) = some stFin →
      FGInv (pref ++ xs) stFin := by
    intro xs
    induction xs with
    | nil =>
      intro pref st stFin hInv hEq
      simp only [List.foldl_nil, Option.some.injEq] at hEq
      subst hEq; simpa using hInv
    | cons x rest ih =>
      intro pref st stFin hInv hEq
      simp only [List.foldl_cons, Option.bind_some] at hEq
      cases hx : fgTernStep a mOut maxEvenOut maxOddOut cert.ker cert.tVal mOutSubT st x with
      | none =>
        rw [hx] at hEq
        have hnone : ∀ (ys : List (Array Int × RatQ × RatQ)),
            ys.foldl (fun acc item => acc.bind fun s => fgTernStep a mOut maxEvenOut maxOddOut cert.ker cert.tVal mOutSubT s item) none = none := by
          intro ys; induction ys with | nil => rfl | cons _ _ ihy => exact ihy
        rw [hnone] at hEq; cases hEq
      | some st1 =>
        rw [hx] at hEq
        have hInv1 := hstep pref st st1 x hInv hx
        simpa [List.append_assoc] using ih (pref ++ [x]) st1 stFin hInv1 hEq
  -- Extract `some (fProj, gProj, dProj, mainObj, _)` from `hcert`!
  let initAcc : FGTernAcc := (#[], #[], #[], RatQ.zero, none)
  cases hfg : cert.fgTern.foldl
      (fun acc item => acc.bind fun st => fgTernStep a mOut maxEvenOut maxOddOut cert.ker cert.tVal mOutSubT st item)
      (some initAcc) with
  | none => rw [hfg] at hcert; cases hcert
  | some stFin =>
    rw [hfg] at hcert
    rcases stFin with ⟨fProj, gProj, dProj, mainObj, prevH⟩
    rw [← Array.foldl_toList] at hfg
    have hFGInvFin : FGInv cert.fgTern.toList (fProj, gProj, dProj, mainObj, prevH) := by
      simpa using hfold_opt cert.fgTern.toList [] initAcc (fProj, gProj, dProj, mainObj, prevH)
        ⟨by decide, by simp, by simp, by simp, by simp [RatQ.zero_toReal], by simp,
          fun u => by simp [evalPolyList_nil]⟩ hfg
    obtain ⟨hmo_d, hf_d, hg_d, hd_d, hmo_eq, hfg_all, heval_all⟩ := hFGInvFin
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert
    obtain ⟨⟨⟨⟨⟨⟨hmo_lt, hsF_ok⟩, hpeF_ok⟩, hsG_ok⟩, hpeG_ok⟩, hst_sz⟩, hstrips_ok⟩ := hcert
    have hmo_lt0 : mainObj.toReal < 0 := by
      have h := RatQ.lt_toReal hmo_d (by decide) hmo_lt
      simpa [RatQ.zero_toReal] using h
    have hsF := allSOSWeightsOk_spec hsF_ok
    have hsG := allSOSWeightsOk_spec hsG_ok
    refine ⟨hn2, hra, han, hker_ok, hxHi_pos, hxHi_le, h2pi_le, hyCut_lt1, hyCut_le, htVal_eq,
      by rw [← hmo_eq]; exact hmo_lt0, hfg_all, ?_⟩
    intro u
    obtain ⟨hef, heg, hed⟩ := heval_all u
    obtain ⟨hsF_den, rf, hrf_nn, hrf_eq⟩ := expandSOSTerms_eval_nonneg cert.sosF hsF u
    obtain ⟨hsG_den, rg, hrg_nn, hrg_eq⟩ := expandSOSTerms_eval_nonneg cert.sosG hsG u
    have hF_ev := polyEq_eval hf_d (fun p hp => (hsF_den p hp).1) hpeF_ok u
    have hG_ev := polyEq_eval hg_d (fun p hp => (hsG_den p hp).1) hpeG_ok u
    refine ⟨⟨rf, hrf_nn, by rw [← hef, hF_ev, hrf_eq]⟩,
            ⟨rg, hrg_nn, by rw [← heg, hG_ev, hrg_eq]⟩,
            fun i => ?_⟩
    obtain ⟨rs, rp, hrs_nn, hrp_nn, hstrip_i⟩ :=
      checkStrip_spec hyCut_den hd_d (hstrips_ok i.1 i.2) u
    exact ⟨rs, rp, hrs_nn, hrp_nn, by rw [← hef, ← heg, ← hed, hstrip_i]⟩

/-! ### §3.3 Main Soundness Theorem: Verified Ternary-SOS Cert Refutes `¬ HasLR v` -/

/-- **Core Soundness Theorem for `checkTernaryRieszSOSCert`:**
Any verified `TernaryRieszSOSCert` for `(n, r, a)` refutes `¬ HasLR v` for ALL positive
`v : Fin n → ℕ` whose odd-ternary relation basis `H : Fin r → Fin a → ℚ` on active subset
`S : Fin a ↪ Fin n` (with signs `sg : Fin a → {±1}`) is orthogonal to `cert.ker` and spans
all odd-weight ternary relations of `v` (with all odd relations supported on `S`). -/
theorem not_hasLR_of_checkTernaryRieszSOSCert {n r a : Nat} {cert : TernaryRieszSOSCert}
    (hcert : checkTernaryRieszSOSCert n r a cert = true)
    {v : Fin n → ℕ} (_hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (H : Fin r → Fin a → ℚ) (hH_li : LinearIndependent ℚ H)
    (horth_ker : ∀ k : Fin r, ∀ d : Fin (a - r),
      ∑ c : Fin a, H k c * ((cert.ker[d.1]!)[c.1]! : ℚ) = 0)
    (horth_v : ∀ k : Fin r, ∑ c : Fin a, H k c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) = 0)
    (hodd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
      (fun c : Fin a => ((sg c * z (S c) : ℤ) : ℚ)) ∈ Submodule.span ℚ (Set.range H)) :
    False := by
  obtain ⟨hn2, hra, han, hker_ok, hxHi_pos, hxHi_le, h2pi_le, hyCut_lt1, hyCut_le, htVal_eq,
    hmain_lt0, hfg_all, heval_all⟩ := checkTernaryRieszSOSCert_spec hcert
  set dKer := a - r
  have hdim : r + dKer = a := by omega
  obtain ⟨hker_sz, hker_row_sz, hker_li⟩ := checkKerFullRank_linearIndependent hker_ok
  let K' : Fin dKer → Fin a → ℚ := fun d c => ((cert.ker[d.1]!)[c.1]! : ℚ)
  -- Orthogonal duality: `vActive = sg * (v ∘ S)` lies in `span K'`, and `span H = ker K'`!
  obtain ⟨hspanK, hspanH⟩ := orthogonal_span_eq_ker hdim hH_li hker_li horth_ker
  obtain ⟨u0, hu0⟩ := (hspanK (fun c => ((sg c * (v (S c) : ℤ) : ℤ) : ℚ))).mp horth_v
  -- Define `u(t) : Fin dKer → ℝ := fun d => (u0 d : ℝ) * t`
  let uOf (t : ℝ) : Fin dKer → ℝ := fun d => (u0 d : ℝ) * t
  have hu_dot_c : ∀ (t : ℝ) (c : Fin a),
      ∑ d : Fin dKer, ((cert.ker[d.1]!)[c.1]! : ℝ) * uOf t d = (sg c : ℝ) * (v (S c) : ℝ) * t := by
    intro t c
    have hQ : (∑ d : Fin dKer, u0 d * ((cert.ker[d.1]!)[c.1]! : ℚ)) = ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) :=
      (hu0 c).symm
    have hR : (∑ d : Fin dKer, (u0 d : ℝ) * ((cert.ker[d.1]!)[c.1]! : ℝ)) = (sg c : ℝ) * (v (S c) : ℝ) := by
      have hcast : ((∑ d : Fin dKer, u0 d * ((cert.ker[d.1]!)[c.1]! : ℚ) : ℚ) : ℝ) =
          (((sg c * (v (S c) : ℤ) : ℤ) : ℚ) : ℝ) := congrArg (fun q : ℚ => (q : ℝ)) hQ
      simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using hcast
    calc ∑ d : Fin dKer, ((cert.ker[d.1]!)[c.1]! : ℝ) * uOf t d
        = (∑ d : Fin dKer, (u0 d : ℝ) * ((cert.ker[d.1]!)[c.1]! : ℝ)) * t := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by dsimp only [uOf]; ring
      _ = (sg c : ℝ) * (v (S c) : ℝ) * t := by rw [hR]
  have hcos_active : ∀ (t : ℝ) (c : Fin a),
      Real.cos (2 * Real.pi * ∑ d : Fin dKer, ((cert.ker[d.1]!)[c.1]! : ℝ) * uOf t d) =
        Real.cos (2 * Real.pi * (v (S c) : ℝ) * t) := by
    intro t c
    rw [hu_dot_c t c]
    rcases hsg c with h1 | hm1
    · simp [h1]; ring_nf
    · simp only [hm1, Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [show 2 * Real.pi * (-(v (S c) : ℝ) * t) = -(2 * Real.pi * (v (S c) : ℝ) * t) by ring, Real.cos_neg]
  -- Parameterize the `mOut = n - a` outer runners via `eOut : Fin mOut ≃ {j : Fin n // j ∉ Set.range S}`!
  let mOut : ℕ := n - a
  have hcard_out : Fintype.card {j : Fin n // j ∉ Set.range S} = mOut := by
    have hfin : Fintype.card {j : Fin n // j ∉ Set.range S} =
        ((Finset.univ : Finset (Fin n)).filter (fun j => j ∉ Set.range S)).card :=
      Fintype.card_subtype _
    rw [hfin]
    have hcomp : ((Finset.univ : Finset (Fin n)).filter (fun j => j ∉ Set.range S)) =
        Finset.univ \ (Finset.univ.image S) := by
      ext j; simp [Set.mem_range]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ S.injective, Finset.card_univ, Fintype.card_fin]
  let eOut : Fin mOut ≃ {j : Fin n // j ∉ Set.range S} := (Fintype.equivFinOfCardEq hcard_out).symm
  let vOut : Fin mOut → ℕ := fun k => v (eOut k).1
  let P0 (t : ℝ) : ℝ := ∏ j : Fin mOut, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t))
  let P1 (t : ℝ) : ℝ := ∑ i : Fin mOut, (1 + Real.cos (2 * Real.pi * (vOut i : ℝ) * t)) *
      ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t))
  let Fval (t : ℝ) : ℂ := (cert.fgTern.toList.map fun (h, fh, _) =>
    let kh := kerMulVec cert.ker h
    if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (fh.toReal : ℂ) * cExp kh (uOf t)
    else (fh.toReal : ℂ) * cExp kh (uOf t) + (fh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)).sum
  let Gval (t : ℝ) : ℂ := (cert.fgTern.toList.map fun (h, _, gh) =>
    let kh := kerMulVec cert.ker h
    if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (gh.toReal : ℂ) * cExp kh (uOf t)
    else (gh.toReal : ℂ) * cExp kh (uOf t) + (gh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)).sum
  let Phi (t : ℝ) : ℂ :=
    Gval t * (P0 t : ℂ) + Fval t * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ)
  -- STEP 1: Pointwise nonnegativity: `∀ t, ∃ r ≥ 0, Phi t = r`!
  have hPhi_nonneg : ∀ t : ℝ, ∃ r : ℝ, 0 ≤ r ∧ Phi t = (r : ℂ) := by
    intro t
    obtain ⟨⟨rf, hrf_nn, hrf_eq⟩, ⟨rg, hrg_nn, hrg_eq⟩, hstrips⟩ := heval_all (uOf t)
    have hc_nn : ∀ j : Fin mOut, 0 ≤ 1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t) := fun j => by
      linarith [Real.cos_le_one (2 * Real.pi * (vOut j : ℝ) * t)]
    have hp_nn : ∀ j : Fin mOut, 0 ≤ 1 + Real.cos (2 * Real.pi * (vOut j : ℝ) * t) := fun j => by
      linarith [Real.neg_one_le_cos (2 * Real.pi * (vOut j : ℝ) * t)]
    have hP0_nn : 0 ≤ P0 t := Finset.prod_nonneg fun j _ => hc_nn j
    have hP1_nn : 0 ≤ P1 t := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j)
    have hPhi_R : Phi t = ((rg * P0 t + rf * (P1 t - cert.tVal.toReal * P0 t) : ℝ) : ℂ) := by
      dsimp only [Phi, Fval, Gval]
      rw [hrf_eq, hrg_eq]
      push_cast; rfl
    refine ⟨rg * P0 t + rf * (P1 t - cert.tVal.toReal * P0 t), ?_, hPhi_R⟩
    -- Since `¬ HasLR v`, there exists `j0 : Fin n` with `distToInt ((v j0 : ℝ) * t) < 1 / (n + 1)`!
    have hce_t : ∃ j0 : Fin n, distToInt ((v j0 : ℝ) * t) < 1 / ((n : ℝ) + 1) := by
      by_contra hall; push Not at hall
      apply hce
      exact exists_pos_time_of_exists (v := fun j => (v j : ℝ)) (by positivity) ⟨t, hall⟩
    obtain ⟨j0, hj0⟩ := hce_t
    have hcos_gt : cert.yCut.toReal < Real.cos (2 * Real.pi * (v j0 : ℝ) * t) := by
      have := yCut_lt_cos_of_distToInt hxHi_pos hxHi_le h2pi_le hyCut_le hj0
      simpa [mul_assoc] using this
    by_cases hmem : j0 ∈ Set.range S
    · -- Case 2: `j0 = S i` is an ACTIVE runner! Use strip `i`!
      obtain ⟨i, rfl⟩ := hmem
      obtain ⟨rs, rp, hrs_nn, hrp_nn, hstrip_i⟩ := hstrips i
      rw [hrf_eq, hrg_eq, hcos_active t i] at hstrip_i
      have hd_eq : rg - cert.tVal.toReal * rf =
          rs + (Real.cos (2 * Real.pi * (v (S i) : ℝ) * t) - cert.yCut.toReal) * rp := by
        have hre := congrArg Complex.re hstrip_i
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hre
        exact hre
      have hd_nn : 0 ≤ rg - cert.tVal.toReal * rf := by
        rw [hd_eq]; nlinarith
      have hrearr : rg * P0 t + rf * (P1 t - cert.tVal.toReal * P0 t) =
          (rg - cert.tVal.toReal * rf) * P0 t + rf * P1 t := by ring
      rw [hrearr]
      nlinarith
    · -- Case 1: `j0 ∉ Set.range S` is an OUTER runner! Use `P1(t) - T * P0(t) ≥ 0`!
      let k0 : Fin mOut := eOut.symm ⟨j0, hmem⟩
      have hk0_v : vOut k0 = v j0 := by dsimp only [vOut, k0]; simp
      have hfac_pos : 0 < (1 + Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) -
          cert.tVal.toReal * (1 - Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) := by
        rw [hk0_v]
        have h1my : 0 < 1 - cert.yCut.toReal := by linarith
        have hmul : (1 - cert.yCut.toReal) *
            ((1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
              cert.tVal.toReal * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t))) =
            2 * (Real.cos (2 * Real.pi * (v j0 : ℝ) * t) - cert.yCut.toReal) := by
          calc (1 - cert.yCut.toReal) *
                ((1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                  cert.tVal.toReal * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)))
              = (1 - cert.yCut.toReal) * (1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                  (cert.tVal.toReal * (1 - cert.yCut.toReal)) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) := by ring
            _ = (1 - cert.yCut.toReal) * (1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                  (1 + cert.yCut.toReal) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) := by rw [htVal_eq]
            _ = 2 * (Real.cos (2 * Real.pi * (v j0 : ℝ) * t) - cert.yCut.toReal) := by ring
        nlinarith
      have hP0_split : P0 t = (1 - Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) *
          ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)).symm
      have hP1_ge : (1 + Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) *
          ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) ≤ P1 t :=
        Finset.single_le_sum
          (fun i _ => mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j))
          (Finset.mem_univ k0)
      have hPdiff_nn : 0 ≤ P1 t - cert.tVal.toReal * P0 t := by
        rw [hP0_split]
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) :=
          Finset.prod_nonneg fun j _ => hc_nn j
        nlinarith
      nlinarith
  -- STEP 2: Average `Phi(k / N)` over the exact finite grid `k : Fin N` (`N = (∑ v_j) + 1`)!
  let N : ℕ := (∑ j : Fin n, v j) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hgrid_re_nn : 0 ≤ (∑ k : Fin N, Phi (((k : ℕ) : ℝ) / (N : ℝ))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    obtain ⟨r, hr_nn, hr_eq⟩ := hPhi_nonneg (((k : ℕ) : ℝ) / (N : ℝ))
    rw [hr_eq, Complex.ofReal_re]
    exact hr_nn
  -- Expand `Phi(t)` per entry `(h, fh, gh)` in `cert.fgTern.toList` and sum over `k : Fin N`!
  -- First compute `freqDot (kerMulVec cert.ker h) (uOf t)` = `(∑ c, h[c] * sg c * v (S c)) * t`!
  have hfreq_h : ∀ (h : Array Int) (hh_sz : h.size = a) (t : ℝ),
      freqDot (kerMulVec cert.ker h) (uOf t) =
        (((∑ c : Fin a, h[c.1]! * (sg c * (v (S c) : ℤ)) : ℤ) : ℝ)) * t := by
    intro h hh_sz t
    unfold freqDot
    have hker_d : ∀ d : Fin dKer, (kerMulVec cert.ker h)[d.1]! =
        ∑ c : Fin a, (cert.ker[d.1]!)[c.1]! * h[c.1]! := by
      intro d
      rw [kerMulVec_getElem! cert.ker h (by omega)]
      subst hh_sz; rfl
    calc ∑ d : Fin dKer, (((kerMulVec cert.ker h)[d.1]! : ℤ) : ℝ) * uOf t d
        = ∑ d : Fin dKer, (∑ c : Fin a, ((cert.ker[d.1]!)[c.1]! : ℝ) * (h[c.1]! : ℝ)) * uOf t d := by
          refine Finset.sum_congr rfl fun d _ => by rw [hker_d d]; push_cast; rfl
      _ = ∑ d : Fin dKer, ∑ c : Fin a, (h[c.1]! : ℝ) * (((cert.ker[d.1]!)[c.1]! : ℝ) * uOf t d) := by
          refine Finset.sum_congr rfl fun d _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin a, (h[c.1]! : ℝ) * (∑ d : Fin dKer, ((cert.ker[d.1]!)[c.1]! : ℝ) * uOf t d) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum ..).symm
      _ = ∑ c : Fin a, (h[c.1]! : ℝ) * ((sg c : ℝ) * (v (S c) : ℝ) * t) := by
          refine Finset.sum_congr rfl fun c _ => by rw [hu_dot_c t c]
      _ = (((∑ c : Fin a, h[c.1]! * (sg c * (v (S c) : ℤ)) : ℤ) : ℝ)) * t := by
          push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
  have hfreq_neg : ∀ (h : Array Int) (hh_sz : h.size = a) (t : ℝ),
      freqDot (vecNegI (kerMulVec cert.ker h)) (uOf t) = -freqDot (kerMulVec cert.ker h) (uOf t) := by
    intro h _ t
    exact freqDot_vecNeg (by rw [kerMulVec_size]; exact hker_sz) (uOf t)
  -- Helper: evaluate the grid average of a SINGLE `(h, ε, fh, gh)` term multiplied by `P0`, `P1 - T P0`!
  have hterm_grid : ∀ (h : Array Int) (fh gh : RatQ) (ε : ℤ),
      h.size = a → (∀ c < a, h[c]! = -1 ∨ h[c]! = 0 ∨ h[c]! = 1) → (ε = 1 ∨ ε = -1) →
      let wt := ∑ c : Fin a, (h[c.1]!).natAbs
      let inSpan := isZeroVecI (kerMulVec cert.ker h)
      (wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
        gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal ≤ 0) →
      (wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
        0 ≤ gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal) →
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * ∑ c : Fin a, h[c.1]! * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * t * Complex.I))
        ((gh.toReal : ℂ) * expH) * (P0 t : ℂ) +
        ((fh.toReal : ℂ) * expH) * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ)).re ≤
      (N : ℝ) * (if inSpan = true then gh.toReal + ((mOut : ℝ) - cert.tVal.toReal) * fh.toReal else 0) := by
    intro h fh gh ε hh_sz htern hε wt inSpan hEven hOdd
    let dotH : ℤ := ∑ c : Fin a, h[c.1]! * (sg c * (v (S c) : ℤ))
    -- Expand pointwise using `prod_one_sub_cos_eq_sum` and `sum_one_add_cos_prod_eq_sum`!
    have hpt : ∀ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I))
        ((gh.toReal : ℂ) * expH) * (P0 t : ℂ) +
        ((fh.toReal : ℂ) * expH) * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ) =
        ∑ β ∈ ternaryBox mOut,
          (((gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (l1Weight β : ℝ)) * fh.toReal : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
      intro k
      dsimp only
      set t := ((k : ℕ) : ℝ) / (N : ℝ)
      have hsub : ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ) = (P1 t : ℂ) - (cert.tVal.toReal : ℂ) * (P0 t : ℂ) := by
        push_cast; rfl
      rw [hsub]
      dsimp only [P0, P1]
      rw [prod_one_sub_cos_eq_sum vOut t, sum_one_add_cos_prod_eq_sum vOut t]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hexp_mul :
          Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) *
            Complex.exp (((∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) =
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp only [t]
        push_cast; ring
      rw [← hexp_mul]
      push_cast; ring
    rw [Finset.sum_congr rfl fun k _ => hpt k]
    rw [Finset.sum_comm]
    -- Evaluate each `β ∈ ternaryBox mOut` via `sum_exp_grid`!
    -- Build the combined `n`-runner ternary vector `zOf β : Fin n → ℤ` to check `|m| < N` and parity!
    let zOf (β : Fin mOut → ℤ) : Fin n → ℤ := fun j =>
      if hmem : j ∈ Set.range S then
        let c : Fin a := Classical.choose hmem
        ε * h[c.1]! * sg c
      else
        β (eOut.symm ⟨j, hmem⟩)
    have hz_active : ∀ (β : Fin mOut → ℤ) (c : Fin a), zOf β (S c) = ε * h[c.1]! * sg c := by
      intro β c
      have hmem : S c ∈ Set.range S := ⟨c, rfl⟩
      dsimp only [zOf]
      simp only [hmem, ↓reduceDIte]
      have hch : Classical.choose hmem = c := S.injective (Classical.choose_spec hmem)
      rw [hch]
    have hz_out : ∀ (β : Fin mOut → ℤ) (k : Fin mOut), zOf β (eOut k).1 = β k := by
      intro β k
      dsimp only [zOf]
      simp only [(eOut k).2, ↓reduceDIte]
      have : eOut.symm ⟨(eOut k).1, (eOut k).2⟩ = k := by simp
      rw [this]
    have hz_dot : ∀ β : Fin mOut → ℤ,
        ∑ j : Fin n, zOf β j * (v j : ℤ) = ε * dotH + ∑ k : Fin mOut, β k * (vOut k : ℤ) := by
      intro β
      let Sset : Finset (Fin n) := Finset.univ.image S
      rw [← Finset.sum_add_sum_compl Sset]
      have hS_sum : ∑ j ∈ Sset, zOf β j * (v j : ℤ) = ε * dotH := by
        dsimp only [Sset]
        rw [Finset.sum_image (fun x _ y _ hxy => S.injective hxy)]
        dsimp only [dotH]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [hz_active β c]; ring
      have hO_sum : ∑ j ∈ Ssetᶜ, zOf β j * (v j : ℤ) = ∑ k : Fin mOut, β k * (vOut k : ℤ) := by
        refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Ssetᶜ) =>
            eOut.symm ⟨j, by simpa [Sset, Set.mem_range] using hj⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j1 hj1 j2 hj2 hEq => by
            have := congrArg (fun k => (eOut k).1) hEq
            simpa using this)
          (fun k _ => ⟨(eOut k).1, by simpa [Sset, Set.mem_range] using (eOut k).2, by simp⟩)
          (fun j hj => by
            have hnot : j ∉ Set.range S := by simpa [Sset, Set.mem_range] using hj
            have hv_eq : vOut (eOut.symm ⟨j, hnot⟩) = v j := by dsimp only [vOut]; simp
            have hz_eq : zOf β j = β (eOut.symm ⟨j, hnot⟩) := by dsimp only [zOf]; simp only [hnot, ↓reduceDIte]
            rw [hv_eq, hz_eq])
      rw [hS_sum, hO_sum]
    have hz_wt : ∀ β : Fin mOut → ℤ, l1Weight (zOf β) = wt + l1Weight β := by
      intro β
      unfold l1Weight
      let Sset : Finset (Fin n) := Finset.univ.image S
      rw [← Finset.sum_add_sum_compl Sset]
      have hS_wt : ∑ j ∈ Sset, (zOf β j).natAbs = wt := by
        dsimp only [Sset, wt]
        rw [Finset.sum_image (fun x _ y _ hxy => S.injective hxy)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hz_active β c]
        rcases hε with rfl | rfl <;> rcases hsg c with h | h <;> simp [h]
      have hO_wt : ∑ j ∈ Ssetᶜ, (zOf β j).natAbs = ∑ k : Fin mOut, (β k).natAbs := by
        refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Ssetᶜ) =>
            eOut.symm ⟨j, by simpa [Sset, Set.mem_range] using hj⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j1 hj1 j2 hj2 hEq => by
            have := congrArg (fun k => (eOut k).1) hEq; simpa using this)
          (fun k _ => ⟨(eOut k).1, by simpa [Sset, Set.mem_range] using (eOut k).2, by simp⟩)
          (fun j hj => by
            have hnot : j ∉ Set.range S := by simpa [Sset, Set.mem_range] using hj
            dsimp only [zOf]; simp only [hnot, ↓reduceDIte])
      rw [hS_wt, hO_wt]
    have hz_box : ∀ β ∈ ternaryBox mOut, zOf β ∈ ternaryBox n := by
      intro β hβ
      rw [mem_ternaryBox] at hβ ⊢
      intro j
      by_cases hmem : j ∈ Set.range S
      · obtain ⟨c, rfl⟩ := hmem
        rw [hz_active β c]
        rcases hε with rfl | rfl <;> rcases hsg c with hs | hs <;>
          rcases htern c.1 c.2 with h0 | h0 | h0 <;> simp [hs, h0]
      · dsimp only [zOf]; simp only [hmem, ↓reduceDIte]; exact hβ _
    -- Apply `sum_exp_grid` to every `β ∈ ternaryBox mOut`!
    have hinner : ∀ β ∈ ternaryBox mOut,
        (∑ k : Fin N,
          ((((gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (l1Weight β : ℝ)) * fh.toReal : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
            Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)))).re =
        if ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
          (N : ℝ) * ((gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (l1Weight β : ℝ)) * fh.toReal) *
            ((-1 / 2 : ℝ) ^ l1Weight β))
        else 0 := by
      intro β hβ
      rw [← Finset.mul_sum]
      have hm_lt : (ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ)).natAbs < N := by
        rw [← hz_dot β]
        have hle : (∑ j : Fin n, zOf β j * (v j : ℤ)).natAbs ≤ ∑ j : Fin n, v j := by
          calc (∑ j : Fin n, zOf β j * (v j : ℤ)).natAbs
              ≤ ∑ j : Fin n, (zOf β j * (v j : ℤ)).natAbs := int_natAbs_sum_le _ _
            _ = ∑ j : Fin n, (zOf β j).natAbs * v j := by
                refine Finset.sum_congr rfl fun j _ => by rw [Int.natAbs_mul, Int.natAbs_natCast]
            _ ≤ ∑ j : Fin n, v j := by
                refine Finset.sum_le_sum fun j _ => ?_
                rcases (mem_ternaryBox.mp (hz_box β hβ)) j with h1 | h1 | h1 <;> simp [h1]
        omega
      rw [sum_exp_grid hN_pos _ hm_lt]
      split_ifs
      · have hcast : (((gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (l1Weight β : ℝ)) * fh.toReal : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) * (N : ℂ) =
            (((N : ℝ) * ((gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (l1Weight β : ℝ)) * fh.toReal) *
              ((-1 / 2 : ℝ) ^ l1Weight β)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.ofReal_re]
      · simp
    rw [Complex.re_sum]
    rw [Finset.sum_congr rfl hinner]
    -- Split `β = 0` vs `β ≠ 0`!
    have h0_mem : (0 : Fin mOut → ℤ) ∈ ternaryBox mOut := by
      rw [mem_ternaryBox]; intro _; exact Or.inr (Or.inl rfl)
    rw [← Finset.add_sum_erase _ _ h0_mem]
    -- First bound every `β ≠ 0` term to be `≤ 0`!
    have hrest_le0 : ∑ β ∈ (ternaryBox mOut).erase 0,
        (if ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
          (N : ℝ) * ((gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (l1Weight β : ℝ)) * fh.toReal) *
            ((-1 / 2 : ℝ) ^ l1Weight β))
        else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun β hβ_er => ?_
      have hβ_ne0 : β ≠ 0 := (Finset.mem_erase.mp hβ_er).1
      have hβ : β ∈ ternaryBox mOut := (Finset.mem_erase.mp hβ_er).2
      split_ifs with hrel
      · have hz_rel : zOf β ∈ ternaryRels v := by
          rw [mem_ternaryRels]
          exact ⟨mem_ternaryBox.mp (hz_box β hβ), by rw [hz_dot β]; exact hrel⟩
        have hwo_pos : 0 < l1Weight β :=
          Nat.pos_of_ne_zero (fun h0 => hβ_ne0 (l1Weight_eq_zero_iff.mp h0))
        have hwo_le : l1Weight β ≤ mOut := l1Weight_le_n hβ
        -- `l1Weight (zOf β) = wt + l1Weight β` CANNOT be odd, because `β ≠ 0` would violate `hodd`!
        have hsum_even : (wt + l1Weight β) % 2 = 0 := by
          by_contra hodd_sum
          have hodd_z : Odd (l1Weight (zOf β)) := by rw [hz_wt β]; exact Nat.odd_iff.mpr (by omega)
          have hsupp := (hodd (zOf β) hz_rel hodd_z).1
          apply hβ_ne0
          funext k
          have := hsupp (eOut k).1 (eOut k).2
          rwa [hz_out β k] at this
        by_cases hwt_par : wt % 2 = 0
        · -- `wt` even -> `l1Weight β` even and `≥ 2`!
          have hwo_even : l1Weight β % 2 = 0 := by omega
          have hwo_ge2 : (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ l1Weight β := by split_ifs <;> omega
          have hcoeff_le0 := hEven hwt_par (l1Weight β) hwo_ge2 hwo_le hwo_even
          have hpow_pos : 0 ≤ (-1 / 2 : ℝ) ^ l1Weight β := by
            have hev : Even (l1Weight β) := Nat.even_iff.mpr hwo_even
            rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, hev.neg_one_pow, one_mul]
            positivity
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR)
            (mul_nonpos_of_nonpos_of_nonneg hcoeff_le0 hpow_pos)
        · -- `wt` odd -> `l1Weight β` odd and `≥ 1`!
          have hwt_odd : wt % 2 = 1 := by omega
          have hwo_odd : l1Weight β % 2 = 1 := by omega
          have hcoeff_ge0 := hOdd hwt_odd (l1Weight β) (by omega) hwo_le hwo_odd
          have hpow_neg : (-1 / 2 : ℝ) ^ l1Weight β ≤ 0 := by
            have hod : Odd (l1Weight β) := Nat.odd_iff.mpr hwo_odd
            rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, hod.neg_one_pow]
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l1Weight β := by positivity
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR)
            (mul_nonpos_of_nonneg_of_nonpos hcoeff_ge0 hpow_neg)
      · exact le_rfl
    -- Now handle `β = 0`!
    have h0_term :
        (if ε * dotH + ∑ j : Fin mOut, (0 : Fin mOut → ℤ) j * (vOut j : ℤ) = 0 then
          (N : ℝ) * ((gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (l1Weight (0 : Fin mOut → ℤ) : ℝ)) * fh.toReal) *
            ((-1 / 2 : ℝ) ^ l1Weight (0 : Fin mOut → ℤ)))
        else 0) ≤
        (N : ℝ) * (if inSpan = true then gh.toReal + ((mOut : ℝ) - cert.tVal.toReal) * fh.toReal else 0) := by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, l1Weight_zero,
        Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one]
      by_cases his : inSpan = true
      · -- `inSpan = true` -> `ker * h = 0` -> `dotH = 0`!
        have hdot0 : dotH = 0 := by
          have hkh0 : ∀ d : Fin dKer, (kerMulVec cert.ker h)[d.1]! = 0 :=
            fun d => (isZeroVecI_eq_true_iff _).mp his d.1 (by rw [kerMulVec_size]; omega)
          have hQ : (dotH : ℚ) = 0 := by
            have h1 : (dotH : ℚ) = ∑ c : Fin a, (h[c.1]! : ℚ) * ∑ d : Fin dKer, u0 d * K' d c := by
              dsimp only [dotH]; push_cast
              refine Finset.sum_congr rfl fun c _ => ?_
              have hc := hu0 c
              push_cast at hc
              rw [← hc]
            rw [h1]
            calc ∑ c : Fin a, (h[c.1]! : ℚ) * ∑ d : Fin dKer, u0 d * K' d c
                = ∑ d : Fin dKer, u0 d * ∑ c : Fin a, K' d c * (h[c.1]! : ℚ) := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun d _ =>
                    Finset.sum_congr rfl fun c _ => by ring
              _ = ∑ d : Fin dKer, u0 d * 0 := by
                  refine Finset.sum_congr rfl fun d _ => by
                    have hd0 := hkh0 d
                    rw [kerMulVec_getElem! cert.ker h (by omega)] at hd0
                    have hdQ : (∑ c : Fin a, K' d c * (h[c.1]! : ℚ)) = 0 := by
                      have : (∑ c : Fin h.size, (cert.ker[d.1]!)[c.1]! * h[c.1]!) = 0 := hd0
                      dsimp only [K']
                      subst hh_sz; exact_mod_cast this
                    rw [hdQ]
              _ = 0 := by simp
          exact_mod_cast hQ
        simp [his, hdot0]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false his), mul_zero]
        by_cases hrel0 : ε * dotH = 0
        · simp only [hrel0, ↓reduceIte]
          -- If `wt` were odd, `zOf 0` would be an odd relation on `S`, forcing `inSpan = true`! Contradiction!
          have hwt_even : wt % 2 = 0 := by
            by_contra hwt_odd
            have hz0_rel : zOf 0 ∈ ternaryRels v := by
              rw [mem_ternaryRels]
              refine ⟨mem_ternaryBox.mp (hz_box 0 h0_mem), ?_⟩
              rw [hz_dot 0]; simp [hrel0]
            have hz0_odd : Odd (l1Weight (zOf 0)) := by
              rw [hz_wt 0, l1Weight_zero, add_zero]; exact Nat.odd_iff.mpr (by omega)
            have hmemH := (hodd (zOf 0) hz0_rel hz0_odd).2
            have hvec_eq : (fun c : Fin a => ((sg c * zOf 0 (S c) : ℤ) : ℚ)) =
                (ε : ℚ) • (fun c : Fin a => (h[c.1]! : ℚ)) := by
              funext c
              rw [hz_active 0 c, Pi.smul_apply, smul_eq_mul]
              rcases hsg c with hs | hs <;> simp [hs]
            rw [hvec_eq] at hmemH
            have hε_ne : (ε : ℚ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
            have hh_memH : (fun c : Fin a => (h[c.1]! : ℚ)) ∈ Submodule.span ℚ (Set.range H) := by
              have := Submodule.smul_mem _ (ε : ℚ)⁻¹ hmemH
              simpa [smul_smul, inv_mul_cancel₀ hε_ne] using this
            have hker0 := (hspanH (fun c : Fin a => (h[c.1]! : ℚ))).mpr hh_memH
            apply his
            rw [isZeroVecI_eq_true_iff]
            intro d hd
            rw [kerMulVec_size] at hd
            rw [kerMulVec_getElem! cert.ker h hd]
            have hQ := hker0 ⟨d, by omega⟩
            have hZ : (∑ c : Fin a, (cert.ker[d]!)[c.1]! * h[c.1]!) = 0 := by
              have hQ' : (∑ c : Fin a, ((cert.ker[d]!)[c.1]! : ℚ) * (h[c.1]! : ℚ)) = 0 := by
                simpa [K', mul_comm] using hQ
              exact_mod_cast hQ'
            subst hh_sz; exact hZ
          have hwt_nz : wt ≠ 0 := by
            intro hw0
            apply his
            rw [isZeroVecI_eq_true_iff]
            intro d hd
            rw [kerMulVec_size] at hd
            rw [kerMulVec_getElem! cert.ker h hd]
            have hall0 : ∀ c < h.size, h[c]! = 0 := fun c hc =>
              Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hw0) ⟨c, by omega⟩ (Finset.mem_univ _))
            exact Finset.sum_eq_zero fun c _ => by rw [hall0 c.1 c.2, mul_zero]
          have h0_le0 := hEven hwt_even 0 (by simp [hwt_nz, his]) (Nat.zero_le _) rfl
          simp only [Nat.cast_zero, mul_zero, sub_zero] at h0_le0
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) h0_le0
        · simp [hrel0]
    linarith
  -- STEP 3: Sum `hterm_grid` over `cert.fgTern.toList` and compare with `hgrid_re_nn` and `hmain_lt0`!
  have hsum_phi_le :
      (∑ k : Fin N, Phi (((k : ℕ) : ℝ) / (N : ℝ))).re ≤
      (N : ℝ) * (cert.fgTern.toList.map fun (h, fh, gh) =>
        if isZeroVecI (kerMulVec cert.ker h) = true then
          (if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (1 : ℝ) else 2) *
            (gh.toReal + (((mOut : ℕ) : ℝ) - cert.tVal.toReal) * fh.toReal)
        else 0).sum := by
    -- Express `∑_k Phi(t_k)` as a `List.sum` over `cert.fgTern.toList`!
    have hlist_dist : ∀ (xs : List (Array Int × RatQ × RatQ)),
        (∀ entry ∈ xs,
          let (h, fh, gh) := entry
          let wt := ∑ c : Fin a, (h[c.1]!).natAbs
          let inSpan := isZeroVecI (kerMulVec cert.ker h)
          h.size = a ∧ (∀ c < a, h[c]! = -1 ∨ h[c]! = 0 ∨ h[c]! = 1) ∧
          (wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
            gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal ≤ 0) ∧
          (wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
            0 ≤ gh.toReal + ((mOut : ℝ) - cert.tVal.toReal - 2 * (wo : ℝ)) * fh.toReal)) →
        (∑ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          let Ft : ℂ := (xs.map fun (h, fh, _) =>
            let kh := kerMulVec cert.ker h
            if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (fh.toReal : ℂ) * cExp kh (uOf t)
            else (fh.toReal : ℂ) * cExp kh (uOf t) + (fh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)).sum
          let Gt : ℂ := (xs.map fun (h, _, gh) =>
            let kh := kerMulVec cert.ker h
            if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (gh.toReal : ℂ) * cExp kh (uOf t)
            else (gh.toReal : ℂ) * cExp kh (uOf t) + (gh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)).sum
          Gt * (P0 t : ℂ) + Ft * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ)).re ≤
        (N : ℝ) * (xs.map fun (h, fh, gh) =>
          if isZeroVecI (kerMulVec cert.ker h) = true then
            (if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (1 : ℝ) else 2) *
              (gh.toReal + (((mOut : ℕ) : ℝ) - cert.tVal.toReal) * fh.toReal)
          else 0).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons item rest ih =>
        intro hall
        rcases item with ⟨h, fh, gh⟩
        obtain ⟨hh_sz, htern, hEven, hOdd⟩ := hall (h, fh, gh) (List.mem_cons_self ..)
        have hih := ih (fun e he => hall e (List.mem_cons_of_mem _ he))
        simp only [List.map_cons, List.sum_cons, add_mul]
        have hsplit_sum : ∀ (f1 f2 : Fin N → ℂ),
            (∑ k : Fin N, (f1 k + f2 k)).re = (∑ k : Fin N, f1 k).re + (∑ k : Fin N, f2 k).re := by
          intro f1 f2; rw [Finset.sum_add_distrib, Complex.add_re]
        have hrearr_k : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            let kh := kerMulVec cert.ker h
            let g0 : ℂ := if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (gh.toReal : ℂ) * cExp kh (uOf t)
              else (gh.toReal : ℂ) * cExp kh (uOf t) + (gh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)
            let f0 : ℂ := if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (fh.toReal : ℂ) * cExp kh (uOf t)
              else (fh.toReal : ℂ) * cExp kh (uOf t) + (fh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)
            let Grest : ℂ := (rest.map fun (h, _, gh) =>
              let kh := kerMulVec cert.ker h
              if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (gh.toReal : ℂ) * cExp kh (uOf t)
              else (gh.toReal : ℂ) * cExp kh (uOf t) + (gh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)).sum
            let Frest : ℂ := (rest.map fun (h, fh, _) =>
              let kh := kerMulVec cert.ker h
              if (∑ c : Fin a, (h[c.1]!).natAbs) = 0 then (fh.toReal : ℂ) * cExp kh (uOf t)
              else (fh.toReal : ℂ) * cExp kh (uOf t) + (fh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)).sum
            g0 * (P0 t : ℂ) + Grest * (P0 t : ℂ) +
              (f0 * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ) + Frest * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ)) =
            (g0 * (P0 t : ℂ) + f0 * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ)) +
              (Grest * (P0 t : ℂ) + Frest * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ)) := fun _ => by ring
        simp_rw [hrearr_k]
        rw [hsplit_sum, mul_add]
        have hcExp_pos : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            cExp (kerMulVec cert.ker h) (uOf t) =
              Complex.exp ((((1 : ℤ) * ∑ c : Fin a, h[c.1]! * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
                (2 * Real.pi * t * Complex.I)) := by
          intro k; dsimp only; unfold cExp; rw [hfreq_h h hh_sz]; congr 1; push_cast; ring
        have hcExp_neg : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            cExp (vecNegI (kerMulVec cert.ker h)) (uOf t) =
              Complex.exp ((((-1 : ℤ) * ∑ c : Fin a, h[c.1]! * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
                (2 * Real.pi * t * Complex.I)) := by
          intro k; dsimp only; unfold cExp; rw [hfreq_neg h hh_sz, hfreq_h h hh_sz]; congr 1; push_cast; ring
        have hpos_le := hterm_grid h fh gh 1 hh_sz htern (Or.inl rfl) hEven hOdd
        have hneg_le := hterm_grid h fh gh (-1) hh_sz htern (Or.inr rfl) hEven hOdd
        by_cases hw0 : (∑ c : Fin a, (h[c.1]!).natAbs) = 0
        · simp only [hw0, ↓reduceIte, one_mul]
          simp_rw [hcExp_pos]
          linarith
        · simp only [hw0, ↓reduceIte]
          have hsplit2 : ∀ k : Fin N,
              let t := ((k : ℕ) : ℝ) / (N : ℝ)
              let kh := kerMulVec cert.ker h
              ((gh.toReal : ℂ) * cExp kh (uOf t) + (gh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)) * (P0 t : ℂ) +
              ((fh.toReal : ℂ) * cExp kh (uOf t) + (fh.toReal : ℂ) * cExp (vecNegI kh) (uOf t)) *
                ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ) =
              ((gh.toReal : ℂ) * cExp kh (uOf t) * (P0 t : ℂ) +
                (fh.toReal : ℂ) * cExp kh (uOf t) * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ)) +
              ((gh.toReal : ℂ) * cExp (vecNegI kh) (uOf t) * (P0 t : ℂ) +
                (fh.toReal : ℂ) * cExp (vecNegI kh) (uOf t) * ((P1 t - cert.tVal.toReal * P0 t : ℝ) : ℂ)) :=
            fun _ => by ring
          simp_rw [hsplit2]
          rw [hsplit_sum]
          simp_rw [hcExp_pos, hcExp_neg]
          split_ifs at hpos_le hneg_le ⊢ <;> linarith
    exact hlist_dist cert.fgTern.toList hfg_all
  dsimp only [mOut] at hsum_phi_le
  dsimp only at hmain_lt0
  nlinarith

/-- Soundness of `checkEncodedSOSCert`: decodes and delegates to `not_hasLR_of_checkTernaryRieszSOSCert`. -/
theorem not_hasLR_of_checkEncodedSOSCert {n r a : Nat} {ker : Array (Array Int)} {raw : String}
    (hcert : checkEncodedSOSCert n r a ker raw = true)
    {v : Fin n → ℕ} (hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (H : Fin r → Fin a → ℚ) (hH_li : LinearIndependent ℚ H)
    (horth_ker : ∀ k : Fin r, ∀ d : Fin (a - r),
      ∑ c : Fin a, H k c * ((ker[d.1]!)[c.1]! : ℚ) = 0)
    (horth_v : ∀ k : Fin r, ∑ c : Fin a, H k c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) = 0)
    (hodd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
      (fun c : Fin a => ((sg c * z (S c) : ℤ) : ℚ)) ∈ Submodule.span ℚ (Set.range H)) :
    False := by
  unfold checkEncodedSOSCert at hcert
  cases hdec : decodeSOSCert raw with
  | none => rw [hdec] at hcert; cases hcert
  | some cert =>
    rw [hdec] at hcert
    simp only [Bool.and_eq_true, beq_iff_eq] at hcert
    obtain ⟨hker_eq, hchk⟩ := hcert
    subst hker_eq
    exact not_hasLR_of_checkTernaryRieszSOSCert hchk hv_pos hce S sg hsg H hH_li horth_ker horth_v hodd

/-- Combined soundness of `verifyOrbitMatch` + `checkEncodedSOSCert` for a leaf `rows : Array BitRow`! -/
theorem not_hasLR_of_verifyOrbitMatch_and_cert {n r a : Nat}
    {rows : Array BitRow} {ker : Array (Array Int)} {perm : Array Nat} {signs : Array Int} {raw : String}
    (hvm : verifyOrbitMatch rows r a ker perm signs = true)
    (hcert : checkEncodedSOSCert n r a ker raw = true)
    {v : Fin n → ℕ} (hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    (S0 : Fin a ↪ Fin n)
    (hrows_li : LinearIndependent ℚ (fun k : Fin r => fun c : Fin a => ((rows[k.1]!.entry c.1).toInt : ℚ)))
    (hrows_v : ∀ k : Fin r, ∑ c : Fin a, ((rows[k.1]!.entry c.1).toInt : ℚ) * (v (S0 c) : ℚ) = 0)
    (hodd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S0 → z j = 0) ∧
      (fun c : Fin a => (z (S0 c) : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k : Fin r => fun c : Fin a => ((rows[k.1]!.entry c.1).toInt : ℚ)))) :
    False := by
  obtain ⟨σ, sg, hσ, hsg_spec, _, horth_ker⟩ := verifyOrbitMatch_spec hvm
  -- Extract `ker.size = a - r` from `checkEncodedSOSCert`!
  have hker_sz : ker.size = a - r := by
    unfold checkEncodedSOSCert at hcert
    cases hdec : decodeSOSCert raw with
    | none => rw [hdec] at hcert; cases hcert
    | some cert =>
      rw [hdec] at hcert
      simp only [Bool.and_eq_true, beq_iff_eq] at hcert
      have hspec := checkTernaryRieszSOSCert_spec hcert.2
      rw [← hcert.1]
      exact (checkKerFullRank_linearIndependent hspec.2.2.2.1).1
  let S : Fin a ↪ Fin n := σ.symm.toEmbedding.trans S0
  let sg' : Fin a → ℤ := fun c' => sg (σ.symm c')
  let H : Fin r → Fin a → ℚ := fun k c' =>
    ((rows[k.1]!.entry (σ.symm c').1).toInt : ℚ) * (sg' c' : ℚ)
  have hsg' : ∀ c', sg' c' = 1 ∨ sg' c' = -1 := fun c' => (hsg_spec (σ.symm c')).2
  have hsg'_sq : ∀ c', (sg' c' : ℚ) * (sg' c' : ℚ) = 1 := fun c' => by
    rcases hsg' c' with h | h <;> simp [h]
  have hH_li : LinearIndependent ℚ H := by
    rw [Fintype.linearIndependent_iff] at hrows_li ⊢
    intro α hα
    apply hrows_li α
    funext c
    have hc' := congrFun hα (σ c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, H, sg', Equiv.symm_apply_apply] at hc' ⊢
    have hmul : (∑ k : Fin r, α k * ((rows[k.1]!.entry c.1).toInt : ℚ)) * (sg c : ℚ) = 0 := by
      rw [Finset.sum_mul]
      simpa [mul_assoc] using hc'
    have hsg_ne : (sg c : ℚ) ≠ 0 := by rcases (hsg_spec c).2 with h | h <;> norm_num [h]
    exact (mul_eq_zero.mp hmul).resolve_right hsg_ne
  have hH_orth_ker : ∀ k : Fin r, ∀ d : Fin (a - r),
      ∑ c' : Fin a, H k c' * ((ker[d.1]!)[c'.1]! : ℚ) = 0 := by
    intro k d
    have h := horth_ker k ⟨d.1, by omega⟩
    rw [← Equiv.sum_comp σ (fun c' => H k c' * ((ker[d.1]!)[c'.1]! : ℚ))]
    simp only [H, sg', Equiv.symm_apply_apply]
    simpa [mul_assoc] using h
  have hH_orth_v : ∀ k : Fin r, ∑ c' : Fin a, H k c' * ((sg' c' * (v (S c') : ℤ) : ℤ) : ℚ) = 0 := by
    intro k
    have h := hrows_v k
    rw [← Equiv.sum_comp σ (fun c' => H k c' * ((sg' c' * (v (S c') : ℤ) : ℤ) : ℚ))]
    calc ∑ c : Fin a, H k (σ c) * ((sg' (σ c) * (v (S (σ c)) : ℤ) : ℤ) : ℚ)
        = ∑ c : Fin a, ((rows[k.1]!.entry c.1).toInt : ℚ) * ((sg c : ℚ) * (sg c : ℚ)) * (v (S0 c) : ℚ) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [H, sg', S, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
          push_cast; ring
      _ = ∑ c : Fin a, ((rows[k.1]!.entry c.1).toInt : ℚ) * (v (S0 c) : ℚ) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hsq : (sg c : ℚ) * (sg c : ℚ) = 1 := by rcases (hsg_spec c).2 with h | h <;> simp [h]
          rw [hsq, mul_one]
      _ = 0 := h
  have hH_odd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
      (fun c' : Fin a => ((sg' c' * z (S c') : ℤ) : ℚ)) ∈ Submodule.span ℚ (Set.range H) := by
    intro z hz hodd_z
    obtain ⟨hsupp0, hspan0⟩ := hodd z hz hodd_z
    refine ⟨fun j hj => hsupp0 j (fun ⟨c, hc⟩ => hj ⟨σ c, by simp [S, hc]⟩), ?_⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hspan0 ⊢
    obtain ⟨α, hα⟩ := hspan0
    refine ⟨α, ?_⟩
    funext c'
    have hc := congrFun hα (σ.symm c')
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, H, S, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding] at hc ⊢
    push_cast
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact not_hasLR_of_checkEncodedSOSCert hcert hv_pos hce S sg' hsg' H hH_li hH_orth_ker hH_orth_v hH_odd

lemma findAndVerifyOrbitMatch_spec {rows : Array BitRow} {r a : Nat} {ker : Array (Array Int)}
    (h : findAndVerifyOrbitMatch rows r a ker = true) :
    ∃ perm signs, verifyOrbitMatch rows r a ker perm signs = true := by
  unfold findAndVerifyOrbitMatch at h
  cases hw : findOrbitMatchWitness rows r a ker with
  | none => rw [hw] at h; cases h
  | some p =>
    rcases p with ⟨perm, signs⟩
    rw [hw] at h
    exact ⟨perm, signs, h⟩

lemma matchesAnyOrbit_spec {rows : Array BitRow} {r a : Nat} {certs : Array OrbitMatchKey}
    (h : matchesAnyOrbit rows r a certs = true) :
    ∃ i < certs.size, findAndVerifyOrbitMatch rows r a certs[i]!.ker = true := by
  unfold matchesAnyOrbit at h
  suffices hgo : ∀ i : Nat, matchesAnyOrbit.go rows r a certs i = true →
      ∃ j, i ≤ j ∧ j < certs.size ∧ findAndVerifyOrbitMatch rows r a certs[j]!.ker = true by
    obtain ⟨j, _, hj, hfv⟩ := hgo 0 h
    exact ⟨j, hj, hfv⟩
  intro i
  induction hfuel : certs.size - i generalizing i with
  | zero =>
    intro hg
    unfold matchesAnyOrbit.go at hg
    have hge : i ≥ certs.size := by omega
    simp [hge] at hg
  | succ k ih =>
    intro hg
    unfold matchesAnyOrbit.go at hg
    have hlt : i < certs.size := by omega
    simp only [Nat.not_le.mpr hlt, ↓reduceIte] at hg
    by_cases hfv : findAndVerifyOrbitMatch rows r a certs[i]!.ker = true
    · exact ⟨i, le_rfl, hlt, hfv⟩
    · simp only [hfv, Bool.false_eq_true, ↓reduceIte] at hg
      obtain ⟨j, hij, hj, hok⟩ := ih (i + 1) (by omega) hg
      exact ⟨j, by omega, hj, hok⟩

/-- **Top-Level Orbit-Table Soundness Theorem for `FastGenumSound`:**
If `checkEncodedSOSCerts n r a entries = true` and `matchesAnyOrbit rows r a (entries.map Prod.fst) = true`,
then NO positive counterexample `v` (`¬ HasLR v`) can realize `rows` as its odd-ternary relation basis! -/
theorem not_hasLR_of_matchesAnyOrbit {n r a : Nat}
    {entries : Array (OrbitMatchKey × String)} {rows : Array BitRow}
    (hcerts : checkEncodedSOSCerts n r a entries = true)
    (hmatch : matchesAnyOrbit rows r a (entries.map Prod.fst) = true)
    {v : Fin n → ℕ} (hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    (S0 : Fin a ↪ Fin n)
    (hrows_li : LinearIndependent ℚ (fun k : Fin r => fun c : Fin a => ((rows[k.1]!.entry c.1).toInt : ℚ)))
    (hrows_v : ∀ k : Fin r, ∑ c : Fin a, ((rows[k.1]!.entry c.1).toInt : ℚ) * (v (S0 c) : ℚ) = 0)
    (hodd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S0 → z j = 0) ∧
      (fun c : Fin a => (z (S0 c) : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k : Fin r => fun c : Fin a => ((rows[k.1]!.entry c.1).toInt : ℚ)))) :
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
    have h := hcerts i hi_ent
    rw [getElem!_pos entries i hi_ent]
    exact h
  exact not_hasLR_of_verifyOrbitMatch_and_cert hvm hcert_i hv_pos hce S0 hrows_li hrows_v hodd

end LonelyRunner.FastGenumSOS
