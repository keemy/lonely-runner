import LonelyRunner.Sieve.CompositeTightK20
import LonelyRunner.Sieve.CompositeTightK21
import LonelyRunner.Sieve.CompositeTightQ0

/-!
# Dyadic Tight-Lift Doubling (`Q → 2Q`)

Pure-kernel binary decision-tree verifier for upgrading a tight lift modulo an even
modulus `Q` to a tight lift modulo `2 * Q` (or exhibiting a lonely time directly).

Given a tight lift `v` modulo `Q` relative to a base tuple `base : Fin n → ℕ`, undoing
signs, permutation, and unit scaling yields `x : Fin n → ℤ` with
`x i ≡ base i + Q * b_i (mod 2 * Q)` for bits `b_i ∈ {0, 1}`.
A binary decision tree (`Tree n`) branches on these lift bits:
- `.split i l r` fixes bit `b_i ∈ {0, 1}`;
- `.time t` verifies that grid time `t / (2 * Q)` is lonely for every completion;
- `.diag j` verifies that the remaining completion matches `(1 + Q * j) * base i (mod 2 * Q)`,
  which lifts the unit-orbit witness from `mod Q` to `mod 2 * Q` via Hensel lifting
  `B = b * (2 - b * c)` when `2 ∣ Q`.
-/

namespace LonelyRunner.DyadicDoubling
open CompositeTight

/-- Binary decision tree over parity lift bits `b : Fin n → {0, 1}` for upgrading
a tight lift from modulus `q` to `2 * q`.
- `.split i l r` branches on bit `i` (`0` goes to `l`, `1` goes to `r`).
- `.time t` rules out every completion of the branch via grid time `t / (2 * q)`.
- `.diag j` certifies that the leaf matches the unit multiple `(1 + q * j) * base (mod 2 * q)`. -/
inductive Tree (n : ℕ) where
  | split (i : Fin n) (l r : Tree n)
  | time (t : ℕ)
  | diag (j : ℕ)

variable {n : ℕ}

/-- Update partial assignment `a` at coordinate `i` to bit `b`.
Value `2` encodes an unassigned coordinate. -/
def put (a : Fin n → ℕ) (i : Fin n) (b : ℕ) : Fin n → ℕ :=
  fun j => if j.val == i.val then b else a j

/-- Decidable check that grid time `t / (2 * q)` places speed `x` at distance at least
`1 / (n + 1)` from the nearest integer. -/
def passes (n q t x : ℕ) : Bool :=
  decide (2 * q ≤ (n + 1) * distToIntNat (t * x) (2 * q))

/-- Executable boolean checker for a parity decision tree `Tree n` at modulus `q`
and base tuple `base`, starting from partial assignment `a` (`2` = unfixed). -/
def check (q : ℕ) (base : Fin n → ℕ) (a : Fin n → ℕ) : Tree n → Bool
  | .split i l r => check q base (put a i 0) l && check q base (put a i 1) r
  | .time t => allFin n fun i =>
      (a i == 1 || passes n q t (base i)) && (a i == 0 || passes n q t (base i + q))
  | .diag j => allFin n fun i =>
      (a i < 2) && ((base i + q * a i) % (2 * q) == ((1 + q * j) * base i) % (2 * q))

/-- Existence of a lonely grid time of the form `t / (2 * q)` for integer vector `x`. -/
def Grid (n q : ℕ) (x : Fin n → ℤ) : Prop :=
  ∃ t : ℕ, ∀ i, 1 / ((n : ℝ) + 1) ≤ distToInt (((t : ℤ) * x i : ℤ) / (↑(2 * q : ℕ) : ℝ))

/-- Consistency of an integer vector `x` with partial bit assignment `a` modulo `2 * q`. -/
def Matches (q : ℕ) (base a : Fin n → ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ i, ∃ b : ℕ, b < 2 ∧ (a i = 2 ∨ a i = b) ∧
    x i ≡ (↑(base i + q * b) : ℤ) [ZMOD (↑(2 * q : ℕ) : ℤ)]

/-- Soundness of `check`: if `x` matches partial assignment `a` and `check q base a tr = true`,
then either `x` has a lonely grid time modulo `2 * q`, or `x` is congruent to
`(1 + q * j) * base` modulo `2 * q` for some `j : ℕ`. -/
theorem sound {q : ℕ} (hq : 0 < q) (base : Fin n → ℕ) (x : Fin n → ℤ)
    (tr : Tree n) (a : Fin n → ℕ) (m : Matches q base a x)
    (ok : check q base a tr = true) :
    Grid n q x ∨ ∃ j : ℕ, ∀ i, x i ≡ (↑(1 + q * j : ℕ) : ℤ) * (base i : ℤ)
        [ZMOD (↑(2 * q : ℕ) : ℤ)] := by
  induction tr generalizing a with
  | split i l r il ir =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨b, hb, _, he⟩ := m i
    have mm : Matches q base (put a i b) x := by
      intro u
      by_cases h : u = i
      · subst u
        exact ⟨b, hb, Or.inr (by simp [put]), he⟩
      · have h' : u.val ≠ i.val := fun e => h (Fin.ext e)
        simpa [put, h'] using m u
    interval_cases b
    · exact il _ mm ok.1
    · exact ir _ mm ok.2
  | diag j =>
    right
    refine ⟨j, fun i => ?_⟩
    obtain ⟨b, hb, ha, he⟩ := m i
    rw [check, allFin_eq_true] at ok
    have hi := ok i
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    have : a i = b := by omega
    subst b
    have h : (base i + q * a i) ≡ (1 + q * j) * base i [MOD 2 * q] := hi.2
    have hh := Int.natCast_modEq_iff.mpr h
    rw [Nat.cast_mul (1 + q * j)] at hh
    exact he.trans hh
  | time t =>
    left
    refine ⟨t, fun i => ?_⟩
    obtain ⟨b, hb, ha, he⟩ := m i
    rw [check, allFin_eq_true] at ok
    have hi := ok i
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, passes, decide_eq_true_eq] at hi
    have hp : 2 * q ≤ (n + 1) * distToIntNat (t * (base i + q * b)) (2 * q) := by
      interval_cases b
      · simpa using hi.1.resolve_left (by omega)
      · simpa using hi.2.resolve_left (by omega)
    have hpos : 0 < 2 * q := by omega
    have htest := (le_distToInt_nat_div_iff n t (base i + q * b) (2 * q) hpos).mpr hp
    have hcon := badAt_congr (K := n) (w := fun _ => x i)
      (w' := fun _ => (↑(base i + q * b) : ℤ)) hpos (fun _ => he) (↑t) i
    by_contra h
    have hbad := hcon.mp (lt_of_not_ge h)
    unfold BadAt at hbad
    push_cast at hbad htest
    exact not_lt_of_ge htest hbad

/-- General tight-lift doubling theorem: for any positive even `q`, a verified decision tree
for `base` upgrades `IsTightLiftBase n q base v` to `HasLR v ∨ IsTightLiftBase n (2 * q) base v`. -/
theorem upgrade {q : ℕ} (hq : 0 < q) (he : 2 ∣ q) {base : Fin n → ℕ}
    (tr : Tree n) (ok : check q base (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (ht : IsTightLiftBase n q base (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLiftBase n (2 * q) base (fun i => (v i : ℤ)) := by
  obtain ⟨b, c, ε, σ, hbc, hε, hv⟩ := ht
  let x : Fin n → ℤ := fun i => ε (σ.symm i) * (c * (v (σ.symm i) : ℤ))
  have hx (i) : x (σ i) = ε i * (c * (v i : ℤ)) := by simp [x]
  have sq (i) (z : ℤ) : ε i * (ε i * z) = z := by
    rcases hε i with h | h <;> rw [h] <;> ring
  have m : Matches q base (fun _ => 2) x := by
    intro i
    obtain ⟨u, rfl⟩ := σ.surjective i
    have hc := ((hv u).mul_left c).mul_left (ε u)
    rw [show ε u * (c * (b * (ε u * (base (σ u) : ℤ)))) =
        b * c * (ε u * (ε u * (base (σ u) : ℤ))) by ring, sq] at hc
    have h := hc.trans (hbc.mul_right (base (σ u) : ℤ))
    rw [one_mul, ← hx] at h
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h.symm
    refine ⟨(z % 2).toNat, by omega, Or.inl rfl, Int.modEq_iff_dvd.mpr ⟨-(z / 2), ?_⟩⟩
    push_cast
    rw [show x (σ u) = (base (σ u) : ℤ) + q * z by linarith,
      show (↑(z % 2).toNat : ℤ) = z - 2 * (z / 2) by omega]
    ring
  rcases sound hq base x tr _ m ok with ⟨t, h⟩ | ⟨j, h⟩
  · left
    refine exists_pos_time_of_exists (one_div_pos.mpr (by positivity))
      ⟨(t : ℝ) * c / (↑(2 * q : ℕ) : ℝ), fun i => ?_⟩
    have hi := h (σ i)
    rw [hx] at hi
    rcases hε i with h1 | h1
    · rw [h1] at hi
      push_cast at hi ⊢
      convert hi using 2
      ring
    · rw [h1] at hi
      push_cast at hi ⊢
      rw [← distToInt_neg]
      convert hi using 2
      ring
  · right
    let M : ℤ := (↑(2 * q : ℕ) : ℤ)
    have hs : M ∣ (q : ℤ) ^ 2 := by
      obtain ⟨a, ha⟩ := he
      refine ⟨a, ?_⟩
      simp only [M, ha, Nat.cast_mul, Nat.cast_ofNat]
      ring
    let B := b * (2 - b * c)
    have iB : B * c ≡ 1 [ZMOD M] := by
      obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hbc
      apply Int.modEq_iff_dvd.mpr
      rw [show 1 - B * c = (1 - b * c) ^ 2 by unfold B; ring, hz, mul_pow]
      exact dvd_mul_of_dvd_left hs _
    let J := (↑(1 + q * j : ℕ) : ℤ)
    have iJ : J * (2 - J) ≡ 1 [ZMOD M] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show 1 - J * (2 - J) = (q : ℤ) ^ 2 * j ^ 2 by unfold J; push_cast; ring]
      exact dvd_mul_of_dvd_left hs _
    refine ⟨B * J, c * (2 - J), ε, σ, ?_, hε, fun i => ?_⟩
    · rw [show B * J * (c * (2 - J)) = (B * c) * (J * (2 - J)) by ring]
      simpa only [one_mul] using iB.mul iJ
    · have h1 := ((h (σ i)).mul_left (ε i)).mul_left B
      rw [hx, sq, ← mul_assoc] at h1
      have h2 := iB.symm.mul_right (v i : ℤ)
      rw [one_mul] at h2
      refine (h2.trans h1).trans ?_
      unfold Int.ModEq J
      congr 1
      ring

/-- Specialization of `upgrade` to the standard tight-lift base `stdBase n = (1, 2, ..., n)`. -/
theorem standard {q : ℕ} (hq : 0 < q) (he : 2 ∣ q)
    (tr : Tree n) (ok : check q (stdBase n) (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (ht : IsTightLift n q (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLift n (2 * q) (fun i => (v i : ℤ)) := by
  simp only [IsTightLift] at ht ⊢
  have hh : IsTightLiftBase n q (stdBase n) (fun i => (v i : ℤ)) := by
    simpa only [IsTightLiftBase, stdBase, Nat.cast_add, Nat.cast_one] using ht
  simpa only [IsTightLiftBase, stdBase, Nat.cast_add, Nat.cast_one] using upgrade hq he tr ok hh

end LonelyRunner.DyadicDoubling
